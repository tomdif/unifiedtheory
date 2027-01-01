"""Finite diagnostics for the two changes of time direction and cone tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_clock_cone_checks.json"


def lattice_green(cnt):
    # Independent time and diagonal Fourier formulas for a massive lattice field.
    ntheta = 8192
    ang = np.pi*(2*(np.arange(ntheta)+0.5)/ntheta-1)
    for mass in (0.05, 0.2, 0.7, 1.4):
        e = np.arccosh(2+mass**2/2-np.cos(ang))
        q = np.exp(-e)
        ca = np.cos(ang/2)
        d = 2*np.arccosh((1+mass**2/4)/ca)
        v = np.exp(-d)
        wa = 1/(2*np.sinh(e))
        wd = 1/(4*ca*np.sinh(d/2))
        assert abs(wa.mean()-wd.mean()) < 3e-12
        z = q*np.exp(1j*ang)
        w = v*np.exp(1j*ang)
        for ell, m, n in product((0, 2, 6), range(6), range(6)):
            # In the first row ell*t is (ell/2) in each diagonal direction.
            left = np.mean(wa*q**ell*z**m*z.conj()**n)
            right = np.mean(wd*v**(ell//2+m)*np.exp(1j*(ell//2+n)*ang))
            assert abs(left-right) < 4e-12
            left = np.mean(wd*v**ell*w**m*w.conj()**n)
            right = np.mean(wa*q**(ell+2*m)*np.exp(1j*(ell+2*n)*ang))
            assert abs(left-right) < 4e-12
            cnt["free field mixed moment equalities"] += 2
        # Omitting the square of the spatial phase in row two must fail.
        wrong = np.mean(wa*q**2*np.exp(3j*ang))
        right = np.mean(wd*v**2*w.conj())
        assert abs(wrong-right) > 1e-7
        cnt["incorrect shift rejected"] += 1
        y = np.sinh(e/2)**2
        Y = np.sinh(d/2)**2
        u = np.sin(ang/2)**2
        m0 = mass**2/4
        M0 = (1+m0)**2-1
        assert np.max(abs(y-m0-u)) < 1e-14
        assert np.max(abs((1+Y)*(1-u)-(1+M0))) < 5e-8
        assert np.min(Y-u-2*m0) > 0
        cnt["free field dispersions"] += 2*ntheta


def slit(cnt):
    nodes, weights = np.polynomial.legendre.leggauss(192)
    t = (nodes+1)/2
    for r in (0.08, 0.21, 0.57, 0.87):
        def primitive(z):
            a = r+(z-r)*t*t
            return np.sqrt(z-r+0j)*np.sum(weights/(np.sqrt(a+0j)*np.sqrt(1-r*a)))
        N = primitive(1.).real
        c = (1+r)/(2*np.sqrt(r))
        for angle in (0, .21, .45, .7, .95, 1.2, 1.6):
            # The cut-plane involution should send h to 1-h.
            values = []
            for scale in (1/1.09, 1, 1.09):
                y = c*scale*np.exp(1j*angle)
                u = 2*y-1
                v = np.sqrt(u*u-1+0j)
                z = min((u+v, u-v), key=abs)
                values.append(primitive(z).real/N)
            if angle or c>1.09:
                assert abs(values[1]-.5) < 5e-12
                assert abs(values[0]+values[2]-1) < 5e-11
                assert values[0] > .5 > values[2]
                cnt["slit involution and half level"] += 1
            a = np.exp(1j*angle)
            assert abs(primitive(a).real/N-1) < 4e-12
            cnt["slit boundary"] += 1


def iterations(cnt):
    rng = np.random.default_rng(130242)
    u = rng.random((4800,3))**5
    m0 = rng.random(len(u))**4
    answers = []
    for order in permutations(range(3)):
        y = m0
        for j in order:
            y = u[:,j]+np.sqrt(1+2*y)-1
        answers.append(y)
    y = m0
    for v in np.sort(u).T:
        y = v+np.sqrt(1+2*y)-1
    h = m0+u.sum(1)
    assert np.max(abs(np.max(answers,axis=0)-y)) < 1e-14
    assert np.min(y-h+1.5*h*h) > -1e-14
    assert np.min(y-np.max(u,axis=1)) > -1e-14
    cnt["optimal coordinate orders and errors"] += len(u)


def filters(cnt):
    # Sample well and high-energy exceptions independently on logarithmic meshes.
    t = np.geomspace(1e-7, 1e7, 401)
    s = np.r_[0., t/16].reshape(-1,1)
    A = 4*t/(1+t)**2
    B = 4*s/(1+s*s)
    feasible = s<=t/16
    assert (A*B)[feasible].max() < 2/3
    assert (A**.25+B**.25)[feasible | (t>=64)].max() < 1.99
    cnt["narrow well"] += int((feasible | (t>=64)).sum())
    angles = np.linspace(0,np.pi/4,2049)
    for m in (4,8,16,32,64):
        angles = angles[np.cos(m*angles)>=-1e-13]
        assert abs(angles[-1]-np.pi/(2*m))<1e-13
        cnt["angle steps"] += 1
    for delta in (.06,.18,.37,.49):
        cosd = np.cos(delta*np.pi/2)
        for m in (4,8,16,32,64):
            cs = np.geomspace(1e-6,1e6,2048)
            v = cs*np.exp(1j*delta*np.pi/2)
            u = v/(1+v)
            assert np.max(abs(u)-cs/(cs+cosd)) < 3e-15
            low = cs<=delta/512
            high = np.real(u**(m/delta))<0
            assert np.all(np.real(u[low]**(m/delta))>=-1e-14)
            assert abs(u[high]).max() < 1/(1+delta/512)
            cnt["filter sizes"] += len(cs)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    lattice_green(cnt)
    slit(cnt)
    iterations(cnt)
    filters(cnt)
    s=json.dumps({"counts":cnt, "scope":"Free fields, elliptic integral quadratures and finite mesh tests only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

