"""Numerical controls for the mass-localized clock identity and rapidity kernel."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import pi

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_clock_mass_checks.json"


def rapidity(cnt):
    u = np.linspace(-35.,35.,14001)
    du = 70/(len(u)-1)
    w = 2*du/(pi*np.cosh(2*u))
    assert abs(w.sum()-1) < 2e-14
    for mu,r in ((.23,-1.2),(.77,0.),(1.4,.78),(.5,1.95),(0.,1.),(0.,-1.)):
        if mu>0:
            a,b = mu*np.cosh(r), mu*np.sinh(r)
            X,Y = np.sqrt(2)*mu*np.cosh(r+u),np.sqrt(2)*mu*np.sinh(r+u)
        else:
            a,b = 1.,r
            X = np.sqrt(2)*np.exp(u)
            Y = r*X
        V = a+1j*b
        assert abs(w@X-2*a) < 1e-12
        assert abs(w@Y-2*b) < 1e-12
        for t in list(np.linspace(-4,4,17)) + [b]:
            if mu>0:
                density = 2/(pi*np.cosh(2*(np.arcsinh(t/(np.sqrt(2)*mu))-r)))
                density /= np.sqrt(t*t+2*mu*mu)
            elif t*r>0:
                density = 2/(pi*np.cosh(2*np.log(abs(t)/(np.sqrt(2)*a))))/abs(t)
            else:
                density = 0.
            assert abs(2*a/(pi*(a*a+(t-b)**2))-w@(X/(pi*(t*t+X*X)))-density)<2e-11
            cnt["massive and null rapidity densities"] += 1
        for pole in (.1,.32,1.,2.5,8.,20.):
            f = lambda v: 1/(v+pole)
            assert abs(2*f(V)-w@(f(X)+f(1j*Y))) < 2e-11
            cnt["analytic Poisson identities"] += 1
        # Dropping the shift in a non-rest frame changes the first moment.
        if mu>0 and r!=0:
            assert abs(w@(np.sqrt(2)*mu*np.sinh(u))-2*b)>1e-3
            cnt["missing rapidity shift rejected"] += 1


def mass_windows(cnt):
    # Rapidity integrals for noncoincident free correlations at three masses.
    # Insert the same spectral multiplier using the two different formulas.
    r = np.linspace(-6.,6.,24001)
    dr = 12/(len(r)-1)
    for mu in (.5,1.15,2.4):
        V = mu*(np.cosh(r)-1j*np.sinh(r))
        X,Y = np.sqrt(2)*mu*np.cosh(r),np.sqrt(2)*mu*np.sinh(r)
        left = 2*np.real(V*V)
        right = X*X-Y*Y
        assert np.max(abs(left-2*mu*mu)) < 1e-9
        assert np.max(abs(right-2*mu*mu)) < 1e-9
        for ell in (1.5,2.4,3.):
            wa = np.exp(-ell*V.real)
            wd = np.exp(-ell*(X-1j*Y)/2)
            for j,k in ((0,0),(0,1),(2,1),(3,3),(4,2)):
                lhs = wa*V**j*V.conj()**k
                rhs = wd*X**j*(-1j*Y)**k
                for n in range(5):
                    l = np.sum(lhs*(left/(2*mu*mu))**n)*dr
                    h = np.sum(rhs*(right/(2*mu*mu))**n)*dr
                    assert abs(l-h) < 2e-10*max(1,abs(l)), (mu,ell,j,k,n,l,h)
                    cnt["mixed polynomial moments"] += 1
                for cut in (.7,1.5,2.9):
                    l = np.sum(lhs*(left<=2*cut*cut))*dr
                    h = np.sum(rhs*(right<=2*cut*cut))*dr
                    assert abs(l-h) < 2e-10*max(1,abs(l))
                    cnt["mass cutoffs"] += 1
            bad = np.sum(wd*X*1j*Y)*dr
            good = np.sum(wa*abs(V)**2)*dr
            assert abs(bad-good) > 1e-5
            cnt["incorrect conjugation rejected"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rapidity(cnt)
    mass_windows(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite quadratures of the explicit comparison law and free-field spectral identities."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

