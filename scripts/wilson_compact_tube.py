#!/usr/bin/env python3
"""Replay WILSON_COMPACT_TUBE.md. Checks finite examples, not the limit."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from flint import arb, ctx
import json

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec = 180


def interval(x):
    d = 10**14
    i = int((x*d).lower().floor().unique_fmpz())
    assert i < x*d < i+1
    return [f"{n//d}.{n%d:014d}" for n in (i, i+1)]


def bounds(bstr):
    b = arb(bstr)
    k = (6*b).bessel_i(1)/(6*b).bessel_i(0)
    h = 1/(2*arb.pi()*b)
    assert 0 < k < 1 and h/k > h
    return dict(kappa=interval(k), bare=interval(h),
                lower_exponent=interval(h/k),
                lower_strip_coefficient=interval(1/(2*b*k)))


# Independent signed group-word implementation of the transverse torus.
def seam(r):
    def link(i, j, axis, direction):
        i, j = i % r, j % r
        flag = -1 if axis == 1 and j == r-1 else 1
        return flag, (i, j, axis), 1 if direction > 0 else -flag

    total = Counter()
    for i in range(r):
        for j in range(r):
            sign = 1
            for flag, key, coefficient in (
                link(i, j, 0, 1), link(i+1, j, 1, 1),
                link(i, j+1, 0, -1), link(i, j, 1, -1)):
                total[key] += sign*coefficient
                sign *= flag
            assert sign == 1
    assert {k: v for k, v in total.items() if v} == {
        (i, 0, 0): 2 for i in range(r)}
    return r


def main():
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = dict(periods=[seam(r) for r in list(range(1, 25)) + [31, 32, 63, 64]],
               Wilson_U1={s: bounds(s) for s in ("0.80", "1.12", "1.15", "1.50", "2.30", "4", "10")})
    path = Path(__file__).resolve().parents[1]/"data/wilson_compact_tube.json"
    if args.write:
        path.write_text(json.dumps(out, indent=2, sort_keys=True)+"\n")
    else:
        assert json.loads(path.read_text()) == out
    print(len(out["periods"]), "seam identities and", len(out["Wilson_U1"]), "interval tests passed")
    print(out["Wilson_U1"]["1.50"])


if __name__ == "__main__":
    main()
