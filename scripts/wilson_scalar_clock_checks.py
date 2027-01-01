"""Scalar threshold, harmonics and mass inversion diagnostics."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import pi, factorial
from scipy.special import kv
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_scalar_clock_checks.json"


def harmonics(cnt):
    u = np.linspace(0.,8.,16001)
    ch, sh = np.cosh(u), np.sinh(u)
    P = 1+8*sh**2+8*sh**4
    Q = 2*P**2-1
    assert np.max(abs(P/np.cosh(4*u)-1)) < 5e-14
    assert np.max(abs(Q/np.cosh(8*u)-1)) < 5e-14
    cnt["line identities"] += 2*len(u)
    for r in (.7,1.4,2.3,3.7):
        for theta in (0, .12, .39, .52, .71, pi/4):
            kernel = np.exp(-r*np.cos(theta)*ch)*np.cos(r*np.sin(theta)*sh)
            for j in (0,4,8):
                val = np.trapz(np.cosh(j*u)*kernel,u)
                truth = kv(j,r)*np.cos(j*theta)
                assert abs(val-truth)<4e-10*max(abs(truth),1.)
                cnt["angular transforms"] += 1
    for r in np.geomspace(.02,.5,20):
        assert kv(0,r)-kv(4,r)<0
        assert kv(0,r)+kv(8,r)>0
        cnt["order four sign obstruction"] += 1


def free_lattice(cnt):
    rng = np.random.default_rng(290451)
    p = rng.normal(size=(5000,3))
    m = .85
    E = np.sqrt(m*m+np.sum(p*p,axis=1))
    H = (E**4+np.sum(p**4,axis=1))**2
    prev = 1.
    for D in (32,64,128,256,512):
        links = np.sin(.5*p/D)**2
        freq = (m/(2*D))**2+links.sum(axis=1)
        eta = 2*np.arcsinh(np.sqrt(freq))
        G = (D**4*16*(freq**2+(links**2).sum(axis=1)))**2
        ratio = G*E/(H*D*np.sinh(eta))
        curr = np.max(abs(ratio-1))
        assert curr < .27*prev
        prev = curr
        cnt["lattice derivative multiplier"] += len(p)
    for r in (.1,.5,1.,2.):
        e = m*m+r*r
        assert (e*e+r**4)**2 > (e*e+r**4/3)**2
        cnt["anisotropy at fixed energy"] += 1


def abel(cnt):
    masses = np.array([0.,.35,.88,1.46,3.])
    weights = np.array([.2,.5,1.5,1.3,.1])
    for x in np.linspace(.05,11.,63):
        points = masses[masses*masses<x]
        def f(t):
            return 2*weights@np.sqrt(np.maximum(0.,x-t*t-masses*masses))
        val = 2/pi*quad(f,0,np.sqrt(x),points=np.sqrt(x-points*points),
                       epsabs=1e-11,epsrel=5e-12,limit=300)[0]
        answer = weights@np.maximum(0.,x-masses*masses)
        assert abs(val-answer)<5e-10*max(1.,answer)
        cnt["Abel inversion with atoms"] += 1
    zeta = 3/(512*pi**5)
    assert abs(zeta/6-1/(1024*pi**5))<1e-19
    assert abs(4*pi*zeta*8/105*factorial(7)-9/pi**4)<1e-14
    cnt["ultraviolet constants"] += 2


def radial(cnt):
    def k(z):
        return np.where(z==0.,1.,np.where(z==0.,1.,z)*kv(1,np.where(z==0.,1.,z)))
    rng = np.random.default_rng(189103)
    for j in range(70):
        m = np.r_[0.,rng.uniform(.1,2.5,29)]
        w = rng.uniform(.1,1.,len(m))
        r = rng.uniform(.5,1.5)
        R = r+rng.uniform(.1,4.)
        M = rng.uniform(.1,2.5)
        A = w@k(R*m)/(w@k(r*m))
        q = k(R*M)/k(r*M)
        share = (w*(m<M))@k(r*m)/(w@k(r*m))
        assert q*share-1e-12 <= A <= q+(1-q)*share+1e-12
        ratios = k(R*np.sort(m))/k(r*np.sort(m))
        assert np.all(np.diff(ratios)<0)
        cnt["finite radial mixtures"] += 1


def scales(cnt):
    n = np.arange(4.,90000.)
    for N in (900.,6000.,24000.):
        for exponent in (2.,3.,4.,8.,8.7):
            W = n**(9-exponent)/(1+(n/N)**8)
            D = n[np.argmax(W)]
            exact = N*((9-exponent)/(exponent-1))**(1/8)
            assert abs(D-exact)<=1.00001
            t,k = n/D,(D/N)**8
            assert np.min((t**(-9)+k/t)/(1+k)*t**exponent)>1-1e-10
            cnt["scale envelope power maxima"] += 1
    for e in (80.,300.,1000.):
        N = 50*e
        W = n*np.exp(-n/e)/(1+(n/N)**8)
        D = n[np.argmax(W)]
        assert abs(D/e-1)<.01 and D/N<.03
        cnt["target scale undershoot"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    harmonics(cnt)
    free_lattice(cnt)
    abel(cnt)
    radial(cnt)
    scales(cnt)
    s=json.dumps({"counts":cnt, "scope":"Free-field and model checks only, with no claim on the Wilson mass threshold."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

