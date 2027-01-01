"""Numerical checks of the Mellin identity, strip bounds, and conditional line inversion."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import pi, factorial

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_mellin_clock_checks.json"


def transforms(cnt):
    # One positive spectral line, independently compared with the tilted contour.
    u = np.linspace(-9.,9.,18001)
    du = 18/(len(u)-1)
    theta = pi/4
    for alpha in (.12,.45,1.25,3.1):
        E = alpha*np.cosh(u)
        p = alpha*np.sinh(u)
        X = np.sqrt(2)*E
        Y = np.sqrt(2)*p
        r = np.log(alpha)+u
        q = np.log(alpha)-u
        assert np.max(abs(np.exp(1j*theta+q)-(1+1j)*(X-Y)/2)) < 2e-11
        for ell in (1.3,2.8,5.2):
            # An off-center local difference with a zero in the energy variable.
            E2 = (X-1j*Y)/2
            mu = du*np.exp(-ell*E)*(E-1.1)**2
            sigma = du*np.exp(-ell*E2)*(E2-1.1)**2
            for freq in (0., .5, 1.25, 2.5, 4., 6., 9.):
                left = np.sum(mu*np.exp(1j*freq*r))
                right = np.sum(sigma*np.exp(1j*freq*q))*np.exp(-theta*freq)
                assert abs(left-right)<2e-12
                assert abs(left) <= np.exp(-theta*freq)*np.sum(abs(sigma))+2e-12
                cnt["Mellin identities"] += 1
            for target in (-1.25,-.25,.15,.6,1.55):
                t = alpha*np.cosh(target-np.log(alpha))
                h = np.exp(-ell*t)*(t-1.1)**2
                z = theta+1j*(target-q)
                check = np.real(np.sum(sigma/z))/pi
                assert abs(check-h)<2e-12
                for j in range(4):
                    value = np.real(np.sum(sigma*(-1j)**j*factorial(j)/z**(j+1)))/pi
                    assert abs(value) <= factorial(j)*np.sum(abs(sigma))/(pi*theta**(j+1))+1e-12
                    cnt["conditional derivative bounds"] += 1
                cnt["density inversions"] += 1
            if alpha < 1.1:
                target = np.log(alpha)+np.arccosh(1.1/alpha)
                assert abs(np.real(np.sum(sigma/(theta+1j*(target-q)))))<1e-12
                assert np.sum(mu[E<1.1]) > 0
                cnt["isolated zero controls"] += 1


def directional(cnt):
    rng = np.random.default_rng(24174)
    n = 10000
    alpha = np.exp(rng.uniform(-12, 3, n))
    u = rng.uniform(-24.,24.,n)
    E = alpha*np.cosh(u)
    t = alpha*np.sinh(u)
    # Work with log L0 given by the rapidity, not subtracting E-|t|.
    r0 = np.log(alpha)+u
    z = E/14*np.exp(1j*rng.uniform(0,2*pi,n))
    pts, wt = np.polynomial.legendre.leggauss(20)
    shift = sum(b/2*z/(E*np.sqrt(1+(2*t*z*a+(z*a)**2)/E**2))
                for a,b in zip((1+pts)/2,wt))
    assert np.max(abs(shift.imag)) < 1/8
    assert np.max(abs((alpha*np.sinh(r0+shift-np.log(alpha))-(t+z))/E)) < 2e-13
    cnt["analytic line charts"] += n


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    transforms(cnt)
    directional(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite tests of conditional transforms and analytic coordinate charts."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

