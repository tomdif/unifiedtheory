"""Rigorous radial envelopes, link sets and finite walk tests for the two-slice estimate."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "data/wilson_alternating_links.json"
if not __debug__:
    raise RuntimeError("Assertions required.")

# Site x indexes x_0 + 5*x_1 + 25*x_2.  Edge (x,d) has index 3*x+d.
LEFT = (
    5,
    15,
    21,
    24,
    27,
    32,
    33,
    41,
    50,
    51,
    54,
    57,
    62,
    67,
    71,
    73,
    80,
    81,
    84,
    87,
    92,
    93,
    101,
    110,
    112,
    118,
    127,
    133,
    137,
    146,
    155,
    157,
    163,
    167,
    172,
    176,
    178,
    185,
    195,
    198,
    201,
    204,
    207,
    212,
    217,
    221,
    223,
    230,
    231,
    234,
    237,
    242,
    243,
    251,
    260,
    261,
    264,
    267,
    272,
    277,
    281,
    283,
    302,
    307,
    311,
    313,
    322,
    328,
    332,
    337,
    341,
    343,
    350,
    360,
    363,
    366,
    369,
    372,
)
RIGHT = (
    1,
    8,
    10,
    14,
    20,
    36,
    39,
    42,
    45,
    53,
    59,
    65,
    66,
    69,
    72,
    83,
    89,
    95,
    96,
    99,
    102,
    105,
    108,
    115,
    121,
    128,
    130,
    134,
    136,
    145,
    151,
    158,
    160,
    164,
    166,
    170,
    175,
    181,
    188,
    194,
    200,
    210,
    213,
    216,
    219,
    222,
    245,
    246,
    249,
    252,
    255,
    263,
    269,
    275,
    276,
    279,
    282,
    289,
    293,
    295,
    299,
    300,
    303,
    306,
    309,
    312,
    316,
    323,
    325,
    329,
    331,
    335,
    340,
    346,
    353,
    355,
    359,
    365,
)

# Rows specify v, Y, d, with denominators 1000, 1000, 100000.
ROWS = {
    5: {3: (689, 17955, 1060), 4: (665, 15771, 1224), 5: (644, 13860, 1400)},
    100: {5: (649, 13425, 1444)},
    4: {5: (656, 13607, 1422)},
}
LIMITS = {5: (1020, 20529), 100: (1055, 20355), 4: (1073, 20770)}


def A(q):
    return arb(q.numerator) / q.denominator


def u(x):
    return x.bessel_i(2) / x.bessel_i(1)


def up(x, power=9):
    return int((x * 10**power).upper().ceil().unique_fmpz())


def base_check():
    # For r<=1.9 use u(r)<=r/4. On [1.9,5.365] use adaptive monotone cells.
    k = F(781, 100000)
    assert F(19**3, 1000 * 4**5) < k
    cells = [(F(19, 10), F(5365, 1000))]
    leaves = 0
    while cells:
        a, b = cells.pop()
        if u(A(b)) ** 5 < A(k * a * a):
            leaves += 1
        else:
            assert b - a > F(1, 10**8)
            mid = (a + b) / 2
            cells.extend([(a, mid), (mid, b)])
    # Higher occupied degrees pay at most v_eff per *extra* strand.
    z = A(F(5365, 1000))
    assert z.bessel_i(3) / z.bessel_i(2) < A(F(62, 100))
    # From j>=3 the factorial series gives I_(j+1)/I_j <= z/(2j+2),
    # so j=3 is tested separately.
    assert z.bessel_i(4) / z.bessel_i(3) < A(F(62, 100))
    assert z / 10 < A(F(62, 100))

    # Nontrivial multiplicities in the electric convolution.
    B = F(1073, 1000)

    def radial(x, j):
        if not x:
            return arb(1)
        z = A(x)
        return (1, 2, 6)[j] * z.bessel_i(j + 1) / (z / 2) ** (j + 1)

    highs = []
    for i in range(512):
        a, b = B * i / 512, B * (i + 1) / 512
        bound = radial(b, 0) * radial(b, 2) / radial(a, 1) ** 2
        assert bound < A(F(1024, 1000))
        highs.append(up(bound))
    assert A(B) / (4 * u(A(B))) < A(F(105, 100))
    assert F(105, 100) ** 3 * F(3, 4) < 1 and F(105, 100) * F(3, 5) < 1
    assert F(2, 3) * F(1024, 1000) < F(683, 1000)
    return {"radial_cells": leaves, "edge_cells": len(highs), "degree_two_upper_e9": max(highs)}


def odd_neighbors():
    def edge(x, i):
        return 3 * sum((a % 5) * 5**j for j, a in enumerate(x)) + i

    def shift(x, i):
        return tuple(a + (i == j) for j, a in enumerate(x))

    left, right = set(LEFT), set(RIGHT)
    assert len(left) == len(right) == 78 and not left & right
    assert (left | right) <= set(range(375))
    # Label a vertex of the second independent set by its spatial index.
    # The graph in the reverse direction is identical by exchange of layers.
    adj = {i: {i} for i in left | right}
    for x in product(range(5), repeat=3):
        for i, j in combinations(range(3), 2):
            f = {edge(x, i), edge(x, j), edge(shift(x, i), j), edge(shift(x, j), i)}
            assert len(f) == 4 and len(f & left) <= 1 and len(f & right) <= 1
            for p in f & left:
                for q in f & right:
                    assert q not in adj[p] and p not in adj[q]
                    adj[p].add(q)
                    adj[q].add(p)
    assert Counter(map(len, adj.values())) == {3: 16, 4: 60, 5: 80}
    return adj


def even_colors():
    offsets = [0, 2, 3]
    w = ((0, 1, 2), (1, 0, 3), (2, 3, 0))

    def color(x, i):
        h = offsets[i]
        for j, y in enumerate(x):
            h ^= w[i][j] * (y % 2)
        return h

    def add(x, i):
        return tuple(a + (i == j) for j, a in enumerate(x))

    for x in product(range(2), repeat=3):
        for i, j in combinations(range(3), 2):
            assert {color(x, i), color(x, j), color(add(x, i), j), color(add(x, j), i)} == set(
                range(4)
            )


def graph_check(L, adj):
    m, cap = LIMITS[L]
    B = F(m, 1000)
    pars = {r: (F(v, 1000), F(y, 1000), F(d, 100000)) for r, (v, y, d) in ROWS[L].items()}
    v, Y, d = ({i: pars[len(row)][k] for i, row in adj.items()} for k in range(3))
    first = {i: F(0) for i in adj}
    step = first.copy()
    for i, row in adj.items():
        s = 5 - len(row) + sum(v[j] for j in row)
        X = s * s + sum(1 - v[j] ** 2 for j in row)
        assert X <= Y[i]
        for j in row:
            coeff = s / v[j] - 1
            assert coeff >= 0
            first[j] += coeff / Y[i]
            step[j] += d[i] * coeff
    assert max(first.values()) < 2 and max(step.values()) < F(1, 3)
    Q = {}
    for r, (vv, yy, dd) in pars.items():
        for k in range(1024):
            lo, hi = F(25 * k, 1024), F(25 * (k + 1), 1024)
            val = (2 * (u(A(B) * A(hi).sqrt()) ** 2 - A(vv**2))).exp()
            assert val < A(1 + 2 * dd * (lo - yy))
        q = A(F(781, 100000) * B**2 * yy) ** A(F(1, 5))
        assert A(F(62, 100)) < q < 1
        Q[r] = q
    w = u(A(B))
    if L == 5:
        for r, n in Counter(map(len, adj.values())).items():
            w *= Q[r] ** A(F(n, 375))
    else:
        w *= Q[5].sqrt()
    assert w < A(F(cap, 100000))
    return {
        "field_Q_upper_e9": {str(r): up(q) for r, q in Q.items()},
        "incoming_upper_e9": up(A(max(first.values()))),
        "step_upper_e9": up(A(max(step.values()))),
        "weight_upper_e9": up(w),
    }


def walks():
    source = Path(__file__).with_name("wilson_recent_returns.cpp")
    with TemporaryDirectory() as td:
        exe = Path(td) / "walk"
        subprocess.run(
            ["c++", "-O3", "-ftrapv", "-Wall", "-Wextra", "-std=c++17", str(source), "-o", str(exe)],
            check=True,
        )
        lines = subprocess.check_output([str(exe)], text=True).splitlines()
    out = {}
    for line in lines:
        R, L, rho, n, lo, hi, mn, mx = map(int, line.split())
        assert rho == 683 and mn > 0 and mn <= mx and hi >= lo > 0
        assert hi * LIMITS[L][1] < 10**14
        out[L] = {
            "memory": R,
            "states": n,
            "upper_e9": hi,
            "test_min": mn,
            "test_max": mx,
            "rate_upper_e14": hi * LIMITS[L][1],
        }
    assert set(out) == set(LIMITS)
    return out


def main():
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    even_colors()
    graph = odd_neighbors()
    # A single repeated vertex is shorthand for the regular color class.
    regular = {0: [0] * 5}
    runs = []
    for ctx.prec in (160, 256):
        runs.append(
            {
                "radial": base_check(),
                **{str(L): graph_check(L, graph if L == 5 else regular) for L in LIMITS},
            }
        )
    assert runs[0] == runs[1]
    result = runs[0]
    for L, values in walks().items():
        result[str(L)].update(values)
    print(json.dumps(result, sort_keys=True, indent=2))
    if args.write:
        RECORD.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    assert json.loads(RECORD.read_text()) == result


if __name__ == "__main__":
    main()
