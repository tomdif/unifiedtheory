#!/usr/bin/env python3
"""Exact, two-sided eigenvalue bounds for the decorated U(1) arm.

Only integer arithmetic enters the spectral brackets. See WINDING_HAMILTONIAN_GAP.md.
Run with --write to refresh data/winding_hamiltonian_gap.json.
"""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'data' / 'winding_hamiltonian_gap.json'
A, B = 83**2, 100**2  # g^2 = A/B
D = 2*A*B
UNIT = 10**13


def electric(w, k):
    return A*A*((w-k)**2+3*k*k+5*w*w)  # numerator over D


def sturm(w, cut, neumann, trial):
    """Signs of leading minors of D * UNIT * (H_block - trial / UNIT)."""
    coeff = B*B*UNIT
    prev, cur = 0, 1
    signs = ['+']
    for k in range(-cut, cut+1):
        edges = 1 if neumann and abs(k) == cut else 2
        diag = electric(w, k)*UNIT + edges*coeff - D*trial
        prev, cur = cur, diag*cur - coeff*coeff*prev
        # Consecutive zero minors cannot occur. Skip intermediate zeros.
        if cur:
            signs.append('+' if cur > 0 else '-')
    if not cur:
        raise ArithmeticError("threshold hits a block eigenvalue")
    return sum(a != b for a, b in zip(signs, signs[1:])), ''.join(signs)


def eigen(w, cut, index):
    assert 4*cut >= abs(w) and cut >= 1
    tail = min(electric(w, k) for k in (-cut-1, cut+1))
    def bracket(neumann):
        lo, hi = 0, (tail*UNIT-1)//D
        assert sturm(w, cut, neumann, lo)[0] <= index < sturm(w, cut, neumann, hi)[0]
        while hi-lo > 1:
            mid = (lo+hi)//2
            if sturm(w, cut, neumann, mid)[0] <= index:
                lo = mid
            else:
                hi = mid
        return lo, hi
    lower = bracket(True)[0]
    upper = bracket(False)[1]
    nl, sl = sturm(w, cut, True, lower)
    nu, su = sturm(w, cut, False, upper)
    assert nl == index and nu == index+1 and lower < upper and D*upper < tail*UNIT
    return dict(interval=[lower, upper], neumann_signs=sl, dirichlet_signs=su)


def difference(x, y):
    return [x[0]-y[1], x[1]-y[0]]


def certificate(cut):
    levels = [[eigen(w, cut, j) for j in range(2)] for w in (0, 1)]
    neutral, prepared = (difference(row[1]['interval'], row[0]['interval']) for row in levels)
    loading = difference(levels[1][0]['interval'], levels[0][0]['interval'])
    assert 2*A*UNIT <= B*neutral[0]
    assert A*UNIT <= B*prepared[0]
    # Every charged state is above even the upper endpoint of the neutral excitation.
    assert 8*B*neutral[1] < 23*A*UNIT <= 8*B*loading[0]
    assert B*loading[1] <= 3*A*UNIT
    return dict(cut=cut, levels=levels, neutral_gap=neutral, prepared_gap=prepared,
                unit_loading_cost=loading)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    records = [certificate(cut) for cut in (6, 8, 10)]
    for smaller, larger in zip(records, records[1:]):
        for key in ('neutral_gap', 'prepared_gap', 'unit_loading_cost'):
            l, u = smaller[key]
            a, b = larger[key]
            assert l <= a < b <= u
            if larger['cut'] >= 8:
                assert b-a <= 3
    doc = dict(g='83/100', energy_unit='1/a', integer_scale=UNIT,
               level_order='w = 0,1 then j = 0,1', records=records)
    report = json.dumps(doc, indent=2) + '\n'
    if args.write:
        OUT.write_text(report)
    print(report, end='')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the certificate checks.')
    main()
