#!/usr/bin/env python3
"""Check the orientation updates and finite inequalities in WILSON_RG_EXIT_AUDIT.md."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

from flint import arb, ctx


DATA = Path(__file__).resolve().parents[1] / 'data/wilson_rg_exit_audit.json'
N = 2**18
ROWS = ((142, 710, 71, 15), (175, 580, 58, 260),
        (180, 560, 56, 300), (220, 460, 46, 500))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def geometry():
    edges = list(combinations(range(4), 2))
    pairs = [(a, b) for a, b in combinations(edges, 2) if set(a) & set(b)]
    edge_counts, pair_counts = Counter(), Counter()
    collisions = 0
    for ij in edges:
        # The two endpoint bits and the parity of the sampled lower layers
        # determine which of the two mixed orientations is used for each row.
        samples = Counter()
        for ei, ej, t in product(range(2), repeat=3):
            parity = (t + ei + ej) % 2
            samples[ij[(parity-ei) % 2], ij[1-(parity-ej) % 2]] += 1
        require(samples == Counter({pair: 2 for pair in product(ij, repeat=2)}), ij)
        for rows in samples:
            mapping = dict(zip(ij, rows))
            src = {e: e if e == ij else tuple(sorted(mapping.get(v, v) for v in e))
                   for e in edges}
            edge_counts.update(src.values())
            for a, b in pairs:
                x, y = sorted([src[a], src[b]])
                if x == y:
                    collisions += 1
                else:
                    pair_counts[x, y] += 1
    require(edge_counts == Counter({e: 24 for e in edges}), edge_counts)
    require(len(pairs) == 12 and collisions == 24, collisions)
    require(pair_counts == Counter({p: 22 for p in pairs}), pair_counts)
    cuts = [sum((a in s) != (b in s) for a, b in pairs)
            for k in range(1, 6) for s in combinations(edges, k)]
    require(min(cuts) == 4, cuts)
    return dict(orientation_updates=24, adjacent_pairs=len(pairs), collisions=collisions,
                surviving_copies_per_pair=22, minimum_nonzero_cut=min(cuts))



def long_tori():
    """Test the two changes of period basis and endpoint parity at the seam."""
    count = seam = 0
    for n, k in product((6, 8, 10, 12, 14, 16), (1, 2, 3, 5, 8, 13)):
        H, h = k*n, n//2
        # Columns are H d_- and n e_i before dropping the shift.
        # Replace n e_i by h d_+ afterwards, then obtain 2H e_j.
        x, y = (H, -H), (n, 0)
        require(x[0]*y[1]-x[1]*y[0] == n*H, 'original determinant')
        z = (h, h)
        require(x[0]*z[1]-x[1]*z[0] == n*H, 'unshifted determinant')
        require(tuple(2*k*a-b for a, b in zip(z, x)) == (0, 2*H), 'new basis')
        for ei, ej in product(range(2), repeat=2):
            parities = Counter()
            for i, j in product(range(h), range(2*H)):
                a, b = i+ei, j+ej
                if a == h:
                    # Subtract h d_+ and reduce the transverse coordinate.
                    require((a+b) % 2 == ((b-h) % (2*H)) % 2, 'seam parity')
                    seam += 1
                parities[(a+b) % 2] += 1
            require(parities[0] == parities[1] == n*H//2, 'balanced height parity')
        count += 1
    return dict(period_pairs=count, seam_checks=seam)


def compression():
    xi = 11/(3*arb.pi()**2)
    rows = []
    for denominator in (32, 64):
        counts = {}
        for exponent in (3, 4, 5):
            threshold = exponent*denominator/xi
            m = int(threshold.ceil().unique_fmpz())
            require(m-1 < threshold < m, 'strict cluster threshold')
            counts[str(exponent)] = m
        rows.append(dict(price_denominator=denominator, size_by_exponent=counts))
    return rows


def upper(x):
    return int((x*10**9).upper().ceil().unique_fmpz())


def lower(x):
    return int((x*10**9).lower().floor().unique_fmpz())


def row(b0, e, d, margin):
    b, E, delta = arb(b0), arb(e)/1000, arb(d)/1000
    r0, r1 = 18/E-arb(1)/4, 3/(4*delta)-arb(1)/4
    require(0 < r0 < b and 0 < r1 < b, 'tilts')
    L = (6*b).log()*3/2 + (arb.pi()/2).log()/2 - (1-1/(8*b)).log()

    def cost(r):
        return (6*b/(r+arb(1)/4)).log()*3/4 - (1-1/(8*b)).log()/2 + 73*L/N

    slope = (arb(3)/4+arb(219)/(2*N))/b
    require(6*slope < E/4 and slope < delta, 'monotonicity')
    q0 = (-(b-r0)*E/4 + 6*cost(r0)).exp()
    q1 = (-(b-r1)*delta + cost(r1)).exp()
    q = q0 + 6*q1
    M = 2 - 8*delta - 6*delta*((1-delta).acos()/4).tan() - (8*E/3).sqrt()
    require(q < arb(228)/10000, 'site probability')
    require(M > arb(margin)/1000, 'scalar margin')
    return dict(b_min=b0, E_millis=e, delta_millis=d, scalar_min_millis=margin,
                scalar_floor_1e9=lower(M), q0_ceil_1e9=upper(q0),
                six_q1_ceil_1e9=upper(6*q1), q_ceil_1e9=upper(q))


def check():
    ctx.prec = 160
    B = Fraction(1, 16)
    fp = B/((1+B)**7*(1+B+B**2)**9)
    q = Fraction(228, 10000)
    y = Fraction(1, 6)*Fraction(6, 7)**7
    require(q < fp and q/y < Fraction(403, 1000), 'tree arithmetic')
    return dict(n_min_even=N, site_probability_base=str(q), tree_radius=str(y),
                component_base=str(q/y), neighbor_trial=str(fp), geometry=geometry(),
                long_tori=long_tori(), compression=compression(),
                rows=[row(*params) for params in ROWS])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh the JSON record')
    report = json.dumps(check(), indent=2, sort_keys=True) + '\n'
    if parser.parse_args().write:
        DATA.write_text(report)
    else:
        print(report, end='')
