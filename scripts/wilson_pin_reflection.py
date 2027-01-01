"""Exact stencil checks and Arb enclosures for WILSON_PIN_REFLECTION.

Uses the counting-norm conventions of wilson_ape_cascade.py. Only standard
Python and python-flint are required. No sampling of the Brillouin zone.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from pathlib import Path
import json

from flint import arb, arb_poly, ctx

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_pin_reflection.json"
AX = range(4)
SP = range(1, 4)
O = (0,) * 4
A = arb
ctx.prec = 384


def ar(q):
    x = Q(q)
    return A(x.numerator) / x.denominator


def step(x, i, d):
    return tuple(u + (j == i) * d for j, u in enumerate(x))


def loops(i, w):
    for j, q in enumerate(w):
        if not q:
            continue
        for axes in permutations([a for a in (SP if i else AX) if a != i], j):
            for signs in product((-1, 1), repeat=j):
                pre = list(zip(axes, signs))
                yield q, pre + [(i, 1)] * 2 + [(a, -s) for a, s in pre[::-1]]


def verify_spatial_rows(name):
    # Units are 1/32. Enumerate ALL ordered signed detours.
    if name == "full":
        ws = (Q(16), Q(4))
        wt = (Q(64, 5), Q(16, 5))
        base = [16, 4, 0]
        conn = [(4, Q(16, 5)), (0, 0), (0, 0)]
        tm = [Q(64, 5), Q(16, 5), 0, 0]
    else:
        ws = (8, 4, 1)
        wt = (4, 2, Q(1, 2), Q(1, 12))
        base = [8, 4, 2]
        conn = [(6, Q(14, 3)), (1, Q(2, 3)), (0, Q(1, 6))]
        tm = [4, 2, 1, Q(1, 2)]
    m = defaultdict(Counter)
    counts = []
    for i in AX:
        rows = list(loops(i, ws if i else wt))
        counts.append(len(rows))
        assert sum(q for q, _ in rows) == 32
        for q, seq in rows:
            x = O
            for j, sign in seq:
                if sign == -1:
                    x = step(x, j, -1)
                o = tuple(r % 2 for r in x)
                layer = tuple(-(r // 2) for r in x)
                m[o, j][layer, i] += q * sign
                if sign == 1:
                    x = step(x, j, 1)
                assert 0 <= x[0] <= (0 if i else 2)
            assert x == step(O, i, 2)
    for o in product((0, 1), repeat=4):
        for mu in AX:
            row = Counter()
            active = [j for j in SP if j != mu and o[j]]
            sign = 1 - 2 * o[mu]
            h = len(active)
            if not (mu and o[0]):
                for bits in product((0, 1), repeat=h):
                    r = list(O)
                    r[mu] = o[mu]
                    for j, d in zip(active, bits):
                        r[j] = d
                    a = tuple(r)
                    row[step(a, mu, -o[mu]), mu] += base[h] if mu else tm[h]
                    if mu:
                        for nu in AX:
                            if nu == mu or nu in active:
                                continue
                            c = sign * conn[h][int(nu == 0)]
                            row[a, nu] += c
                            row[step(a, nu, -1), nu] -= c
            assert all(row[k] == m[o, mu][k] for k in set(row) | set(m[o, mu])), (name, o, mu)
    totals = [
        sum(2 * comb(dim, h) * 4**h * q * q for h, q in enumerate(vals)) / Q(32**2)
        for dim, vals in [(2, base), (3, tm)]
    ]

    # Pair costs, after the two/four/eight-base CS bound. Restrict to z_0=-sum z_i.
    def remainder(z):
        t = -sum(z)
        extra = Q()
        for i, u in enumerate(z):
            for mask in product((0, 1), repeat=2):
                available = [v for j, v in enumerate(z) if j != i]
                h = sum(mask)
                s, c = conn[h]
                H = s * sum(v for v, d in zip(available, mask) if not d) + c * t
                extra += 4**h * (2 * base[h] * u * H + 2 * H * H)
        return extra

    coeff = (-96, Q(416, 25)) if name == "full" else (-40, Q(-56, 3))
    # Check as a quadratic form including every cross term.
    for z in product((0, 1), repeat=3):
        assert remainder(z) == coeff[0] * sum(v * v for v in z) + coeff[1] * sum(z) ** 2, (
            z,
            remainder(z),
        )
    assert coeff[0] + 3 * max(0, coeff[1]) <= 0
    return {
        "ordered_paths_txyz": counts,
        "rows": 64,
        "spatial_and_time_norm_sq": list(map(str, totals)),
        "coefficients_times_1024": list(map(str, coeff)),
    }


def bisect(f, left, right):
    assert f(left) < 0 and f(right) > 0
    for _ in range(112):
        mid = (left + right) / 2
        v = f(mid)
        if v > 0:
            right = mid
        else:
            assert v < 0
            left = mid
    return left.union(right)


def heat(b, j):
    t = arb_poly([0, 1])
    x = t - 1
    b = ar(b)
    K = arb_poly()
    prev = arb_poly()
    v = arb_poly([1])
    for n in range(1, 41):
        K += n * ((1 - n * n) / (2 * b)).exp() * v
        prev, v = v, 2 * x * v - prev
    n = 41
    assert (A(n + 1) / n) ** 8 * ((-2 * n - 1) / (2 * b)).exp() < ar("1/2")
    rad = A(0, 2 * n**8 * ((1 - n * n) / (2 * b)).exp())
    k = K + rad
    d = K.derivative() + rad
    e = d.derivative() + rad
    f = e.derivative() + rad
    assert all(c > 0 for c in k)
    N = x * k * d + (1 - x * x) * (d * d - k * e)
    Np = k * d + x * (3 * k * e - d * d) + (1 - x * x) * (d * e - k * f)
    poly = t * Np - (A(j) - ar("1/2")) * N
    lb = poly[0] - sum(2**i * abs(c) for i, c in enumerate(poly) if not c > 0)
    assert lb > 0
    root = bisect(N, A(0), A(2))
    vals = [N(A(i)) / k(A(i)) ** 2 for i in [2, 1, 0]]
    if b == 4:
        assert -47 < vals[-1] < -46
    return {
        "j": j,
        "tNprime_minus_j_minus_half_N_lower_bound": lb.lower().str(16),
        "Vpp_at_0_pi_over_2_pi": [v.str(25) for v in vals],
        "convex_cap_rad": (root - 1).acos().str(25),
    }


def transverse(name, alpha):
    # (straight, single space, ordered double space, single time, ordered mixed)
    a, b, c, h, g, d = {
        "straight": (1, 0, 0, 0, 0, 1),
        "full_or_straight_time": (4, 1, 0, 0, 0, 8),
        "ape": (4, 1, 0, 1, 0, 10),
        "sym19": (40, 4, 3, 4, 3, 136),
        "balanced": (8, 4, 1, 0, 0, 32),
    }[name]
    constant = 4 / ar(alpha)
    w = []
    for j, m in enumerate([1, 2, 1]):
        s = 2 - 2 * j
        B = Q(h + 4 * g * s, d)
        C = Q(a + 2 * b * s + 8 * c * (-1) ** j, d) + (2 + 4 * j) * B
        w.append(m * (8 * j + 4) * C * C)
        constant += m * ar(B * B * (8 * j + 4) - 4 * C * B)
    assert w[0] == 4

    def f(y):
        return constant + sum(ar(z) / (16 * j * (j + 1) - y) for j, z in enumerate(w) if z)

    if name == "balanced":
        assert w == [4, 0, 0]
        root = ar(alpha)
    else:
        assert w[1] > 0
        gap = ar("1/100000000000")
        root = bisect(f, gap, 32 - gap)
    return {
        "zero_spatial_transverse_M": (1 + root / 2).acosh().str(24),
        "before_first_unshifted_alias": bool(root < 32),
        "residues": list(map(str, w)),
    }


def main():
    labels = ["straight", "full_or_straight_time", "ape", "sym19", "balanced"]
    data = {
        "arb_bits": ctx.prec,
        "heat_kernel": {
            b: heat(b, j) for b, j in zip(["0.65", "1", "1.5", "2", "4"], [1, 1, 2, 2, 4])
        },
        "stencils": {name: verify_spatial_rows(name) for name in ["full", "balanced"]},
        "fiber_sector": {
            name: {a: transverse(name, a) for a in ["2.5", "4", "10", "50"]} for name in labels
        },
    }
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    for b, row in data["heat_kernel"].items():
        print(b, row["convex_cap_rad"], row["Vpp_at_0_pi_over_2_pi"][-1])
    print(data["stencils"])
    for name, row in data["fiber_sector"].items():
        print(name, row["4"]["zero_spatial_transverse_M"])


if __name__ == "__main__":
    main()
