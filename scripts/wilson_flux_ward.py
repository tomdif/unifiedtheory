"""Checks for WILSON_FLUX_WARD: integer midpoint moments, SU(2) products."""

import argparse
import json
from itertools import permutations, product
from math import factorial
from pathlib import Path
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Checks require assertions enabled")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_flux_ward.json"


def inverse(w):
    return tuple(-s for s in reversed(w))


def paths():
    for offsets in product((-1, 0, 1), repeat=3):
        steps = tuple(x * (j + 2) for j, x in enumerate(offsets) if x)
        n = len(steps)
        for w in permutations(steps):
            yield w, 6 * 2 ** (3 - n) // factorial(n)


def moments(w):
    # Directions 1 (time), 2,3,4 (space). Use twice the link midpoint.
    arr = [[] for _ in range(5)]
    v = [0] * 5
    for t in w:
        i = abs(t)
        sign = t // i
        v[i] += sign
        arr[i].append((sign, v.copy()))
        v[i] += sign
    assert not any(v)
    out = {}
    for i, j in permutations(range(1, 5), 2):
        twice_area = sum(a * x[j] for a, x in arr[i])
        assert twice_area % 2 == 0
        area = twice_area // 2
        b4 = sum(a * b * (x[j] - y[j]) ** 2 for a, x in arr[i] for b, y in arr[i])
        d4 = sum(a * b * (x[j] - y[j]) * (x[i] - y[i]) for a, x in arr[i] for b, y in arr[j])
        assert b4 == -8 * area**2
        assert d4 == 4 * area**2
        assert b4 + 2 * d4 == 0
        out[i, j] = area
    assert all(out[t, s] == -v for (s, t), v in out.items())
    return out


def integer_test():
    ps = list(paths())
    assert len(ps) == 79 and sum(w for _, w in ps) == 384
    cases = []
    detour = []
    for i in range(1, 5):
        row = [0] * 4
        for w, c in ps:
            path = w + (i, i) + inverse(w) + (-i, -i)
            m = moments(path)
            for j in range(1, 5):
                if j != i:
                    row[j - 1] += c * m[i, j] ** 2
            cases.append((path, m))
        assert row == [768 if j != 1 and j != i else 0 for j in range(1, 5)]
        detour.append(row)
    # Add bent, non-planar, overlapping and repeated closed loops.
    for a, b, c in permutations((1, 2, 3, 4), 3):
        r = (a, b, -a, -b)
        s = (a, c, -a, -c)
        for w in [(a, b, c, -a, -b, -c), r * 3, r + inverse(s), r + s + inverse(r) + inverse(s)]:
            cases.append((w, moments(w)))
    return cases, detour


def quat(x, y):
    a, b, c, d = x
    w, p, q, r = y
    return (
        a * w - b * p - c * q - d * r,
        a * p + b * w + c * r - d * q,
        a * q + c * w + d * p - b * r,
        a * r + d * w + b * q - c * p,
    )


def check(cases, prec):
    ctx.prec = prec
    one = (A(1), A(0), A(0), A(0))
    rows = []
    # Smooth noncommuting A_1=0, A_2=i, A_3=j, A_4=k.
    for L in [32, 64, 128, 256, 512]:
        s, c = (A(1) / L).sin(), (A(1) / L).cos()
        step = {1: one, -1: one}
        for d in range(2, 5):
            for sign in (-1, 1):
                step[sign * d] = (c,) + tuple(sign * s if i == d else A(0) for i in range(2, 5))
        # Average both signs of the entire connection to impose inversion.
        err = A(0)
        leading = 0
        for w, m in cases:
            pred = 2 * sum(m[i, j] ** 2 for i, j in [(2, 3), (2, 4), (3, 4)])
            total = A(0)
            for sign in (-1, 1):
                v = one
                for i in w:
                    v = quat(v, step[sign * i])
                total += (1 - v[0]) * L**4 / 2
            diff = total - pred
            err += abs(diff)
            leading += pred
        scaled = err * L**2 / len(cases)
        assert 0 < scaled < 1000
        k = int((scaled * 10**8).floor().unique_fmpz())
        assert k <= scaled * 10**8 < k + 1
        rows.append(dict(L=L, mean_error_times_L2_e8=[k, k + 1]))
    return dict(leading_total=leading, rows=rows)


def main():
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    opt = par.parse_args()
    cases, detour = integer_test()
    a = check(cases, 160)
    assert a == check(cases, 256)
    record = dict(
        loops=len(cases),
        ordered_pairs=len(cases) * 12,
        weight_denominator=384,
        detour_second_moment_numerators=detour,
        constant_connection=a,
    )
    doc = json.dumps(record, indent=2) + "\n"
    if opt.write:
        OUT.write_text(doc)
    assert OUT.read_text() == doc
    print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
