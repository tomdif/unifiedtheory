#!/usr/bin/env python3
"""Finite checks for WILSON_POSTERIOR_SCORE.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import exp, fsum, pi, sqrt, tanh
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_posterior_score.json"


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def posterior():
    """Two spins with density proportional to exp(beta*x*y + field*(x+y))."""
    mesh = [(i/12, exp(-(i/12)**2/2)/(12*sqrt(2*pi))) for i in range(-120, 121)]
    count = 0
    for beta, field in product((0.2, 0.75), (0.0, 0.35)):
        law = [(x, y, exp(beta*x*y + field*(x+y))) for x, y in product((-1, 1), repeat=2)]
        total = fsum(w for x, y, w in law)
        law = [(x, y, w/total) for x, y, w in law]
        mu = fsum(x*w for x, y, w in law)
        sd = sqrt(1-mu**2)
        lam = fsum((x-mu)*(y-mu)*w/sd**2 for x, y, w in law)

        def terms(t):
            a, b = sqrt(beta)*exp(t/2), sqrt(beta)*exp(-t/2)
            f = h = direct = cross = 0.0
            for x, y, w in law:
                for noise, wn in mesh:
                    g = a*x+b*y+noise
                    u, v = tanh(field+a*g), tanh(field+b*g)
                    du, dv = a*(1-u*u)/sd, b*(1-v*v)/sd
                    weight = wn*w
                    f += weight*((u-mu)/sd)**2
                    h += weight*du**2
                    cross += weight*du*dv
                    direct += weight*beta*(x-u)*(y-v)*(x-mu)*(y-mu)/sd**2
            return f, h, direct, cross

        step = 1e-5
        for i in range(-6, 7):
            t = i/5
            f, h, direct, cross = terms(t)
            slope = (terms(t+step)[0]-terms(t-step)[0])/(2*step)
            check(abs(h-slope) < 1e-7, "posterior derivative")
            check(abs(direct-cross) < 1e-8, "interaction pairing")
            check(lam**2-1e-9 <= f <= 1+1e-9, "posterior range")
            count += 1
        check(abs(terms(0)[0]-lam) < 1e-9, "middle")
        check(abs(terms(20)[0]-1) < 1e-8, "right limit")
        check(abs(terms(-20)[0]-lam**2) < 1e-8, "left limit")
    return dict(models=4, quadrature_points=len(mesh), parameter_checks=count)


def filt(x, r):
    """Return A(x) using second-kind Chebyshev recurrence."""
    v, u = Q(0), Q(1)
    for _ in range(1, r):
        v, u = u, 2*x*u-v
    check((1-x*x)*u*u + (x*u-v)**2 == 1, "trig identity")
    a = x*u/r
    check(0 <= 1-a*a <= Q(2, 3)*(r*r+2)*(1-x), "physical window")
    check(x*(1-x*x)*u*u <= 1, "sandwich")
    return a


def matrices():
    """Use 2 beta T = 1, B = sqrt(I-P^2) times a reflection times sqrt(I-P^2)."""
    count = 0
    idx = range(4)
    for (a, b, c, m), r, vector in product(
            ((3, 4, 5, 14), (4, 3, 5, 32), (12, 5, 13, 88), (24, 7, 25, 160)),
            (1, 2, 3, 6, 13), ((0, 1, 2, 3), (0, 3, -2, 1), (0, 1, 0, 0))):
        lam = (Q(1), Q(a, c), Q(a, c), Q(3, 5))
        s = (Q(0), Q(b, c), Q(b, c), Q(4, 5))
        check(all(x*x+y*y == 1 for x, y in zip(lam, s)), "unit circle")
        z, zz = (sum(x**t for x in lam) for t in (m, 2*m))
        q = 1-1/z
        check(z-1 <= Q(1, 201), "small trace")
        norm = sum(v*v for v in vector)
        h = [[int(i == j)-Q(2*vector[i]*vector[j], norm) for j in idx] for i in idx]
        check(all(sum(h[i][j]*h[j][l] for j in idx) == int(i == l)
                  for i, l in product(idx, repeat=2)), "reflection")
        weights = [y*filt(x, r) for x, y in zip(lam, s)]
        jmat = [[weights[i]*h[i][j]*weights[j] for j in idx] for i in idx]
        mu, nu = (sum(x**(t-1)*jmat[i][i] for i, x in enumerate(lam))/zt
                  for t, zt in ((m, z), (2*m, zz)))
        eq = full = Q(0)
        for i, j in product(idx, repeat=2):
            term = (lam[i]*lam[j])**(m//2-1)*jmat[i][j]**2/z
            full += term
            if lam[i] == lam[j]:
                eq += term
        check(0 <= eq-mu**2 <= full-mu**2 <= full <= q/r**4, "reflected norm")
        check(abs(mu-nu) <= (q-(1-1/zz))/r**2, "signed response")
        count += 1
    return dict(cases=count, repeated_levels=count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    grid = list(product(range(41), range(1, 33)))
    for i, r in grid:
        filt(Q(i, 40), r)
    record = dict(posterior=posterior(), rational_filter_checks=len(grid),
                  rational_matrices=matrices(),
                  scope="Numerical two-spin controls and exact finite matrix tests. No Wilson samples.")
    raw = json.dumps(record, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
