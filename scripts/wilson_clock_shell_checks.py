"""Strip and momentum diagnostics on finite meshes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import pi

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_clock_shell_checks.json"


def strip(cnt):
    # A compact C^1 density suffices for the boundary-value checks.
    def rho(x):
        return 15/16*np.maximum(1-x*x,0.)**2
    def K(z):
        return -z/np.tanh(2*z)
    # Obtain the edge values independently by extrapolating the interior.
    u = np.linspace(-1.,1.,32769)
    u = (u[1:]+u[:-1])/2
    du = 2/len(u)
    f = rho(u)
    assert abs(f.sum()*du-1) < 3e-14
    for s in (-2.,-1.4,-.875,-.5,0.,.375,.75,1.4,2.):
        z = s-u
        exact = (f*K(z)).sum()*du+pi*pi/4*rho(s)
        # Subtract the singular kernel around the evaluation point.
        if abs(s)<1:
            base = ((f-rho(s))/np.tanh(2*z)).sum()*du
            base += rho(s)/2*np.log(abs(np.sinh(2*(s+1))/np.sinh(2*(s-1))))
        else:
            base = (f/np.tanh(2*z)).sum()*du
        target = exact-1j*pi/2*base
        levels = [np.sum(f*K(z+1j*(pi/2-h)))*du for h in (.004,.002,.001)]
        val = (levels[0]-6*levels[1]+8*levels[2])/3
        assert abs(val-target) < 1e-6, (s,val,target)
        if abs(s)>1:
            assert abs(target.imag)>pi/2
        cnt["strip Poisson term and principal value"] += 1

    rng = np.random.default_rng(965817)
    for eta in (.04,.16,.28,.45):
        d = eta**2/5
        margin = 1-np.cos(pi*d/2)**(-(2-eta)/d)*np.cos(pi*eta/2)
        assert margin > 0
        for _ in range(5):
            logx = rng.uniform(-50,50,2500)
            phase = rng.uniform(-pi/2,pi/2,len(logx))
            scales = np.exp(logx)
            t = scales*np.exp(1j*phase)
            logv = np.log(t)-np.log1p(t**d)/d
            logr = logx-np.log1p(scales**d)/d
            v = np.exp(logv-logr)
            cd = np.cos(pi*d/2)
            assert np.min(abs(v))>1-1e-11
            assert np.max(abs(v))<cd**(-1/d)+1e-11
            assert np.max(abs(np.angle(v))-abs(phase))<1e-11
            cnt["complex cap"] += len(v)


def moving(cnt):
    # Independently compute the worst free energy comparison in a shrinking band.
    for A,B in ((.4,1.), (1.5,1.6),(2.5,3.2)):
        for lam in (.52,.8,.95):
            critical = B/2*np.sqrt(lam**(-2)-1)
            for mul in (.98,1.02):
                mass = critical*mul
                for D in (5000,10000,20000):
                    P = np.linspace(A/2,B/2,401)[1:-1]
                    E = 2*np.arcsinh(np.sqrt(np.sinh(mass/(2*D))**2+np.sin(P/(2*D))**2))
                    y = 2*np.sin(P/D)
                    x = -np.expm1(-2*E)
                    assert (D*y>A).all() and (D*y<B).all()
                    assert bool((y>lam*x).any()) == (mul<1)
                    cnt["free threshold tests"] += 1


def cone(cnt):
    rng = np.random.default_rng(290126)
    E = np.exp(rng.uniform(-5.,5.,3000))
    p = E*rng.uniform(-1,1,len(E))
    z = E-1j*p
    for A in (.25,1.,4.,32.):
        h = np.arccos(z/A)
        lhs = np.real(z*z)
        rhs = A*A/2*(1+np.cos(2*h.real)*np.cosh(2*h.imag))
        assert np.max(abs(lhs-rhs)/(1+abs(z)**2))<2e-12
        assert np.array_equal(h.real<=pi/4,lhs>=A*A/2)
        cnt["inverse cosine lower edge"] += len(E)
    for alpha in (1.2,1.6,1.8,1.92):
        d = (2-alpha)**2/6
        m = 1-np.cos(pi*d/2)**(-alpha/d)*abs(np.cos(pi*alpha/2))
        assert m>0
        for M in (1.,1e100):
            # Work in logarithms even when the caps are individually tiny.
            arg = p*1j
            s = alpha*(np.log(E)-np.log1p((E/M)**d)/d)
            t = alpha*(np.log(arg)-np.log1p((arg/M)**d)/d)
            sign = 1+np.real(np.exp(t-s))
            assert np.min(sign)>=m-1e-11
            cnt["fractional mass bound"] += len(E)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    strip(cnt)
    moving(cnt)
    cone(cnt)
    s=json.dumps({"counts":cnt, "scope":"Sampled strip checks, moving free thresholds, cone branches and capped powers only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

