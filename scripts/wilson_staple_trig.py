#!/usr/bin/env python3
"""Rational checks for the SU(2) rotation and the 33/20 sweep bound."""

import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_staple_trig.json"

C = Q(53, 162)
U = Q(1, 12) + Q(1, 640)
V = Q(11, 100) + Q(1, 320)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def scale(a, x):
    return tuple(a*b for b in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def multiply(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return (a*p-b*q-c*r-d*s, a*q+b*p+c*s-d*r,
            a*r+c*p+d*q-b*s, a*s+d*p+b*r-c*q)


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def check_geometry():
    # Rational points on S^3. The norm expansion and the triple product
    # hold for arbitrary rotation angles, tested independently of R/3.
    axes = [tuple(Q(i == j) for i in range(4)) for j in range(4)]
    trials = 0
    for axis in range(4):
        e0, n, side, last = axes[axis:] + axes[:axis]
        links = [add(scale(Q(3, 5), a), scale(Q(4, 5), b))
                 for a, b in [(e0, side), (n, last), (e0, last)]]
        for half, height in [(Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))]:
            D = 2*half
            for s, root in [(Q(1, 2), Q(1, 2)), (Q(9, 25), Q(12, 25))]:
                assert root**2 == s*(1-s)
                R = D*root
                for sign, l in [(1, s*D), (-1, (1-s)*D)]:
                    e = scale(sign, e0)
                    p = add(scale(half, e), scale(height, side))
                    q = add(p, scale(-l, e), scale(R, n))
                    unit = multiply(n, conj(e))
                    assert unit[0] == 0 and dot(unit, unit) == 1
                    assert multiply(unit, e) == n
                    assert dot(p, p) == dot(q, q) == 1
                    jp, jq = multiply(unit, p), multiply(unit, q)
                    assert dot(q, jp) == R*D/2 and dot(e, jq) == -R
                    for t in (Q(1, 100), Q(1, 21), Q(2, 9)):
                        co, si = circle(t)
                        h = 3*si
                        r = h-4*si**3
                        alpha = 1-(4*co**3-3*co)
                        turn = add(scale(co, axes[0]), scale(si, unit))
                        turn3 = multiply(multiply(turn, turn), turn)
                        assert turn3 == add(scale(1-alpha, axes[0]), scale(r, unit))
                        old = new = axes[0]
                        for link in links:
                            rotated = multiply(multiply(conj(old), turn), multiply(old, link))
                            old = multiply(old, link)
                            new = multiply(new, rotated)
                        assert new == multiply(turn3, old)
                        vector = add(scale(l, e), scale(alpha, q), scale(r, jq), scale(-h, jp))
                        norm2 = (l*l*(1-2*alpha) + l*(D*alpha-2*R*r+h*r*D)
                                 + alpha*alpha + (r-h)**2 - h*alpha*R*D)
                        assert dot(vector, vector) == norm2
                        # Verify the sign of the skew terms in the loss.
                        assert dot(vector, old) == (l*dot(e, old)+alpha*dot(q, old)
                                                   - r*dot(q, multiply(unit, old))
                                                   + h*dot(p, multiply(unit, old)))
                        trials += 1
    return trials


def bernstein(poly):
    # Substitute D=2x, w=y/4. Convert x^i y^j on [0,1]^2 to the
    # nonnegative Bernstein basis of bidegree (3,1), which sums to 1.
    return [
        [sum(value*2**i*Q(1, 4)**j*Q(comb(k, i), comb(3, i))*Q(comb(l, j), comb(1, j))
             for (i, j), value in poly.items() if i <= k and j <= l)
         for l in range(2)]
        for k in range(4)
    ]


def check_bound():
    # Bounds from the alternating Taylor series and triple-angle formula.
    assert Q(1, 18)-Q(1, 24*3**4) >= Q(11, 200)
    assert Q(1, 3)-Q(1, 6*3**3) == C
    assert 3*(Q(1, 9)-Q(1, 6*9**3)) == Q(485, 1458)
    assert Q(485, 1458)*Q(11, 200) >= Q(1, 55)
    assert Q(1, 324)+Q(16, 9**6) <= Q(1, 320)
    assert Q(30, 2*9**2) == Q(5, 27)
    assert 1-2*C-Q(8, 110) > 0 and U-V/4 > 0
    assert 2-6*C > 0 and 4*(U-V/4)-Q(1, 11) > 0
    assert 2-4*C-Q(8, 55) > 0 and 2*U-3*V/4 > 0
    a = {(0, 0): Q(1), (1, 0): -C, (2, 0): U, (2, 1): -V,
         (3, 0): -Q(1, 110), (3, 1): Q(1, 55)}
    # Cross-check the weighted average without using expanded coefficients.
    for D in (Q(1, 7), Q(5, 3), Q(2)):
        for s in (Q(1, 29), Q(2, 5), Q(1, 2), Q(3, 4)):
            w = s*(1-s)
            R2 = w*D**2
            total = 0
            for weight, l in [(1-s, s*D), (s, (1-s)*D)]:
                upper = (l*l*(1-Q(11, 100)*R2) + l*R2*(D/6-Q(53, 81))
                         + R2**2*(Q(1, 320)-D/55))
                total += weight*upper/l
            assert total/(2*w*D) == sum(v*D**i*w**j for (i, j), v in a.items())
    polys = {"A": a, "2A_plus_D_dA": {k: v*(2+k[0]) for k, v in a.items()},
             "2A_plus_w_dA": {k: v*(2+k[1]) for k, v in a.items()}}
    lower = {}
    for name, poly in polys.items():
        lower[name] = min(map(min, bernstein(poly)))
        assert lower[name] > 0
    endpoint = bernstein(a)[-1][-1]
    assert endpoint == Q(763799, 1425600)
    target = Q(33, 20)
    margin = (target-Q(5, 27))**2-4*endpoint
    assert margin == Q(83, 32076) > 0 and Q(5, 27) < target < Q(5, 3)
    return {"endpoint_radicand": str(endpoint), "squared_margin": str(margin),
            "exponent": str(target), "bernstein_minima": {k: str(v) for k, v in lower.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Rational rotation examples and exact polynomial bounds. No physical spectrum measured.",
        "quaternion_cases": check_geometry(),
        "path_bound": check_bound(),
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
