#!/usr/bin/env python3
"""Check the competing configuration in WILSON_SYM27_FLIP.md, using rationals only."""
import argparse
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_sym27_flip.json"
O = (0, 0, 0, 0)
B = (2, 0, 0, 0)
one = (F(1), F(0))


def paths(mu):
    axes = [i for i in range(4) if i != mu]
    for delta in itertools.product((-1, 0, 1), repeat=3):
        legs = tuple((i, d) for i, d in zip(axes, delta) if d)
        weight = F(1, 2**(3+len(legs))*factorial(len(legs)))
        for perm in itertools.permutations(legs):
            yield weight, perm + ((mu, 1),)*2 + tuple((i, -d) for i, d in perm[::-1])


def check(L, c, alpha, ceiling):
    # Products use the basis 1 and n sqrt(1-c^2).
    h = 1 - c*c
    def walk(x, steps):
        a, b = one
        for i, sign in steps:
            y = x[:i] + ((x[i]+sign) % (2*L),) + x[i+1:]
            if i and (x == O or y == O or x == B or y == B):
                r = sign if x == O or y == O else -sign
                a, b = c*a - h*r*b, c*b + r*a
            x = y
        return a, b

    faces, cost = 0, F(0)
    for x in itertools.product(range(2*L), repeat=4):
        for i, j in itertools.combinations(range(4), 2):
            a, b = walk(x, ((i, 1), (j, 1), (i, -1), (j, -1)))
            if (a, b) != one:
                faces += 1
                assert a*a + h*b*b == 1
                cost += 1-a
    assert cost == 24*(2-c-c*c)
    shapes = Counter()
    count = 0
    longitudinal = (1+7*c)/8
    flip = (7*c*c-3)/4
    trans = (14+34*c)/48
    assert flip < 0
    for i in range(4):
        ps = list(paths(i))
        assert len(ps) == 79 and sum(w for w, _ in ps) == 1
        for x in itertools.product(range(0, 2*L, 2), repeat=4):
            count += len(ps)
            if x not in (O, B) and x[:i]+((x[i]+2) % (2*L),)+x[i+1:] not in (O, B):
                # Still traverse all legs to check that no star is hit.
                assert all(walk(x, p) == one for _, p in ps)
                shapes[one] += 1
                continue
            a, b = F(0), F(0)
            for w, p in ps:
                u, v = walk(x, p)
                a, b = a + w*u, b + w*v
            assert a*a + h*b*b > 0
            assert (a < 0) == (x == O and i == 0)
            shapes[a, abs(b)] += 1
    assert shapes == Counter({one: 4*L**4-15, (flip, 0): 1,
                              (longitudinal, 0): 2, (trans, F(1, 8)): 12})
    # Strict upper bound A on E+12 alpha(1-u/sqrt(v)).
    v = trans**2 + h/64
    def passes(a, A):
        q = (cost + 12*a - A)/(12*a)
        return q >= 0 and q*q*v < trans*trans
    assert passes(alpha, ceiling) and ceiling < 2*alpha
    if c == F(13, 20):
        assert passes(12, F(117, 5)) and passes(18, F(24))
    return dict(coarse_side=L, c=str(c), face_count=6*(2*L)**4, nontrivial_faces=faces,
                fine_action=str(cost), all_paths=count, target_mean=str(flip),
                transverse_real=str(trans), transverse_norm_squared=str(v),
                comparison_alpha=str(alpha), strict_ceiling=str(ceiling))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    values = [check(L, c, 18, upper) for L in (3, 4)
              for c, upper in ((F(3, 5), F(271, 10)), (F(13, 20), F(24)))]
    s = json.dumps(values, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(s)
    print(s, end="")
