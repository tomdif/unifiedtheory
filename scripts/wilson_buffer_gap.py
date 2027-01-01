#!/usr/bin/env python3
"""Exact finite-size constants for WILSON_BUFFER_GAP.md, given the open-box tests."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_buffer_gap.json'
# These cosines are exact rationals by design. No angles need to be evaluated.
COS = {0: F(1), 1: F(8660254, 10**7), 2: F(1, 2), 3: F(0)}
COS.update({6-i: -v for i, v in list(COS.items())})
# k, cut correlation cap, A in 1e-5, gap of the block sum in .001,
# transfer rate in 1e-4 per cell, and nonnegative weights in 1e-8.
CASES = (
    (16, F(1, 32), 84718, 150, 59,
     {'0266': 7829596, '2266': 19385856, '2344': 10322694,
      '2444': 2232646, '3333': 3662420, '3344': 3650484, '6666': 1048357}),
    (32, F(1, 10), 92245, 95, 47,
     {'1266': 3435932, '2255': 2922318, '2266': 9341973,
      '2444': 2805875, '3333': 4430508, '3344': 487352, '6666': 540672}),
    (64, F(1, 8), 96084, 160, 60,
     {'0266': 121076, '1266': 1510786, '1444': 117763, '2255': 1597619,
      '2266': 4629001, '2444': 1384315, '3333': 2342330, '5566': 345207}),
    (128, F(1, 5), 98030, 48, 33,
     {'0266': 221289, '1266': 499492, '1444': 110847, '2255': 917335,
      '2266': 2304421, '2444': 659914, '3333': 1152882, '5566': 176572}),
    (512, F(1, 8), None, 160, 60, {}),
)


def check(b, reason):
    if not b:
        raise ArithmeticError(reason)


def check_case(data):
    k, cap, a, g, m, weights = data
    target = F(a, 10**5) if a else (1-F(1, k))**2
    gamma, rate = F(g, 1000), F(m, 10000)
    lam = (1-2*cap)**4
    diag = 1+F(sum(weights.values()), 10**8)
    check(0 < target < 1 and all(v >= 0 for v in weights.values()), 'positive squares')
    # Beyond stop even the unmodulated overlap times the diagonal suffices.
    stop = next(d for d in range(2, k+1) if (1-F(d, k))*diag <= target)
    cos_table = {}
    for key, x in COS.items():
        check(abs(x) <= 1, 'cosine')
        c = [F(1), x]
        for i in range(2, stop):
            c.append(2*x*c[-1]-c[-2])
        cos_table[key] = c
    orbits = [(F(w, 10**8), sorted(set(permutations(map(int, key)))))
              for key, w in weights.items()]

    def coefficient(d):
        h = prod(1-F(u, k) for u in d)
        b = F(1)
        for w, orbit in orbits:
            b += w*sum(prod(cos_table[a][j] for a, j in zip(t, d)) for t in orbit)/len(orbit)
        return h*b

    cost = diag-target
    counts = [0, 0]
    for d in combinations_with_replacement(range(stop), 4):
        if not d[-1]:
            check(coefficient(d) == diag, 'diagonal')
            continue
        h = prod(1-F(u, k) for u in d)
        near = d[-1] == 1
        if not near and h*diag <= target:
            continue
        c = coefficient(d)
        err = abs(c-target) if near else max(c-target, F(0))
        multiplicity = (2**(4-d.count(0)) * factorial(4)
                        // prod(factorial(d.count(a)) for a in set(d)))
        cost += multiplicity * err
        counts[int(near)] += multiplicity
    check(counts[1] == 80, 'all 80 possibly noncommuting neighbors')
    check(lam >= cost+target*gamma, (k, 'insufficient rate', float((lam-cost)/target)))
    # asinh x >= x/sqrt(1+x^2)
    check(rate**2*(65**2+gamma) < gamma, (k, 'transfer rate'))
    check(0 < cap < F(1, 2) and gamma > 0 and rate > 0, 'range')
    return dict(k=k, cross_sections=[[2]*i + [k+1]*(3-i) for i in range(4)],
                cap=str(cap), A=str(target), diagonal=str(diag),
                weight_units_1e8=weights, first_omitted_distance=stop,
                compared_commuting_offsets=counts[0], overlap_cost_up_1e9=-(-cost*10**9//1),
                patch_gap=str(lam), block_gap=str(gamma), rate_per_cell=str(rate))


def run():
    adj = [d for d in product(range(-1, 2), repeat=4) if any(d)]
    layers = [sum(d[0] == j for d in adj) for j in (-1, 0, 1)]
    check(layers == [27, 26, 27], 'layers')
    a = 65**2-26**2
    check(a > 0 and a*(a-54**2) > (26*54)**2, 'upper triangular norm')
    check([comb(4, j)*2**j for j in range(1, 5)] == [8, 24, 32, 16], 'dimensions')
    # Direct Wilson checks with fixed exteriors, k=64. Wider transverse
    # cells up to 2d would cost an additional factor eight.
    direct = []
    for beta, d in [(F(1, 5), 310), (F(11, 50), 4100)]:
        r = F(9, 2)*beta
        variation = 36*beta*(65*d)**3*r**(d-1)
        check(variation < F(1, 2) and r*F(d+1, d)**3 < 1, 'cross ratio')
        direct.append(dict(beta=str(beta), d=d, log_ratio_up_1e9=-(-variation*10**9//1)))
    return dict(direct_wilson=direct, rows=[check_case(row) for row in CASES], neighbor_layers=layers,
                sweep_norm_bound=65, scope='Block comparison constants given the four cut bounds.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    out = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.write:
        OUTPUT.write_text(out)
    print(out, end='')
