#!/usr/bin/env python3
"""Recheck finite identities used in WILSON_THRESHOLD_INSERTION.md."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def quaternion_heat_bath():
    """Two disjoint variable links with six staples each in the quaternion group."""
    group = tuple(s*i for s in (1, -1) for i in range(1, 5))
    # 1, 2, 3, 4 represent the real unit, i, j, k.
    table = ((1, 2, 3, 4), (2, -1, 4, -3),
             (3, -4, -1, 2), (4, 3, -2, -1))

    def mul(x, y):
        return (1 if x*y > 0 else -1)*table[abs(x)-1][abs(y)-1]

    def dot(x, y):
        return (x == y) - (x == -y)

    cases = Counter()
    for x, y, z in product(group, repeat=3):
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
        assert dot(mul(x, z), mul(y, z)) == dot(x, y)
        cases["group_triples"] += 1

    # exp(b)=2. A positive power of two gives an exact Wilson-type weight.
    contexts = [(1, -1, 2, -2, 3, -3),
                (2, 2, 2, 2, 2, 2),
                (-3, 1, 4, 4, 4, -3),
                (4, -4, 2, 1, -2, -2)]
    kernels = {}
    for v, t in product(contexts, (0, 1)):
        weights = {x: F(2)**sum(dot(x, y) for y in v) for x in group}
        hit = {x: int(1-dot(x, v[0]) <= t) for x in group}
        marked = sum(weights[x]*hit[x] for x in group)
        cap = sum(weights[mul(q, v[0])] for q in group if 1-dot(q, 1) <= t)
        assert marked == cap
        kernels[v, t] = weights, hit, marked/sum(weights.values())
        cases["cap_integrals"] += 1

    for t, s in product((0, 1), repeat=2):
        mass, pair = F(0), F(0)
        smoothed = F(0)
        rows = []
        for i, v in enumerate(contexts):
            a, f, af = kernels[v, t]
            b, g, bg = kernels[contexts[(i+1) % len(contexts)], s]
            for x, y in product(group, repeat=2):
                w = (1+i)*a[x]*b[y]
                mass += w
                pair += w*f[x]*g[y]
                smoothed += w*af*bg
                rows.append((i, w, af, bg))
        assert pair == smoothed
        cases["conditional_products"] += 1

        # Push formal two-marker coefficients through one stochastic kernel.
        # The derivative at the origin counts each mixed product exactly once.
        c = F(3, 7)
        bins = [[F(0)]*4 for _ in range(3)]
        for i, w, a, b in rows:
            p = [F(i+1, 12), F(1, 3), F(7-i, 12)]
            assert sum(p) == 1
            for output, probability in zip(bins, p):
                for j, value in enumerate((1, a-c, b-c, (a-c)*(b-c))):
                    output[j] += w*probability*value
        assert sum(v[0] for v in bins) == mass
        assert sum(v[3] for v in bins) == sum(w*(a-c)*(b-c) for _, w, a, b in rows)
        for out, (total, first, second, both) in enumerate(bins):
            x, y = first/total, second/total
            mixed_log = sum(w*(a-c-x)*(b-c-y) *
                            (F(i+1, 12), F(1, 3), F(7-i, 12))[out]
                            for i, w, a, b in rows)/total
            assert both/total == x*y+mixed_log
            cases["normalized_mixed_terms"] += 1
    return dict(cases)


def signed_gas():
    """Compare exact coverage to summation over touched components before taking moduli."""
    # Three clusters each have two short alternatives of opposite sign.
    # A profile is (physical support, mark mask, signed scalar).
    flags = {0, 1, 2}
    short = [(frozenset((x, x+3)), 0, F(1, 2)) for x in sorted(flags)]
    short += [(frozenset((x, x+6)), 0, F(-2, 5)) for x in sorted(flags)]
    long = [(frozenset(s), m, F(sign, 10**6))
            for s, m, sign in [([0, 1], 0, -1), ([2, 3], 0, 1),
                               ([0, 8, 9], 1, -1), ([1, 10], 2, 1),
                               ([2, 9, 10], 3, -1)]]
    cases = Counter()

    def select(entries):
        for choices in product((False, True), repeat=len(entries)):
            held, mask, value = set(), 0, F(1)
            for (support, marker, a), enabled in zip(entries, choices):
                if not enabled:
                    continue
                if held & support or mask & marker:
                    break
                held.update(support)
                mask |= marker
                value *= a
            else:
                yield held, mask, value

    exact = [F(0)]*4
    for held, mask, value in select(short+long):
        if flags <= held:
            exact[mask] += value
            cases["compatible_covers"] += 1

    local = {i: [v for v in short if i in v[0]] for i in sorted(flags)}
    base = prod(sum(a for _, _, a in local[i]) for i in flags)
    grouped = [F(0)]*4
    for held, mask, value in select(long):
        for i in sorted(flags):
            if i not in held:
                value *= sum(a for s, _, a in local[i] if not s & held)
        grouped[mask] += value
        cases["long_families"] += 1
    assert grouped == exact
    assert exact[0] > 0 and all(x != 0 for x in exact[1:])

    for lam in (F(1, 3), F(1), F(5)):
        # Short correction factors for touched clusters are bounded by 10 each.
        cost = prod(1+abs(value)*lam**bin(mask).count("1")*10**sum(
            any(s & held for s, _, _ in local[i]) for i in flags)
            for held, mask, value in long)-1
        error = sum(abs(x/base-(index == 0))*lam**bin(index).count("1")
                    for index, x in enumerate(exact))
        assert 0 < error <= cost < F(1, 2)
        for index, x in enumerate(exact[1:], 1):
            assert abs(x/exact[0])*lam**bin(index).count("1") <= 2*cost
        cases["weighted_ratio_bounds"] += 1
    return dict(cases)


def transfer():
    """Axial spectral comparison with different widths and exact rational powers."""
    cases = Counter()
    eigenvalues = [F(1), F(4, 5), F(3, 8)]
    pairs = list(product(range(3), repeat=2))
    a = [[0, 2, -5], [2, 0, 1], [-5, 1, 0]]
    b = [[0, 3, 2], [3, 0, -1], [2, -1, 0]]
    for period in (16, 32, 48):
        def axial(m, width, shift):
            return sum(m[i][j]**2 * eigenvalues[i]**(shift-width)
                       * eigenvalues[j]**(period-shift-width) for i, j in pairs)
        for u, v, r in product((0, 1), (0, 1), range(2, period//2+1)):
            s = r//2
            mixed = sum((-1)**(i+j)*a[i][j]*b[j][i]
                        * eigenvalues[i]**(r-u)*eigenvalues[j]**(period-r-v)
                        for i, j in pairs)
            tight = axial(a, u, r)*axial(b, v, r+v-u)
            assert mixed**2 <= tight <= axial(a, u, s)*axial(b, v, s)
            cases["mixed_width_pairs"] += 1
    return dict(cases)


def rates():
    d = F(3)+F(1, 8)
    row = 2*d-4
    short = F(1, 29)-F(4, 200)
    middle = row/200
    gaussian = F(4, 200)
    assert 2*d == F(25, 4) and row == F(9, 4)
    assert min(short, middle, gaussian) > F(1, 100)
    assert 8*(6+1) < 3**5
    assert 5*4+2 < 30
    assert F(1, 10) > F(1, 13) > F(1, 20)
    return {k: str(x) for k, x in dict(root=d, row=row, short=short,
                                        middle=middle, gaussian=gaussian).items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Finite analogues and exponent arithmetic only.",
                heat_bath=quaternion_heat_bath(), gas=signed_gas(),
                transfer=transfer(), rates=rates())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_threshold_insertion.json").write_text(result)
    print(result, end="")
