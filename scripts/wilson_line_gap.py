#!/usr/bin/env python3
"""Exact sufficient tests for the Wilson link-history comparison.

All checks use rational bounds. The time rate for each pass is log(L)/q.
See WILSON_LINE_GAP.md for the operator proof and normalization.
"""
import argparse
from fractions import Fraction as F
import json
from math import ceil, factorial, isqrt
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_line_gap.json'


def ceil_sqrt(y):
    n = isqrt(y.numerator // y.denominator)
    return n if n*n == y else n+1


def influence(delta, z):
    """tanh(atanh(delta) + field), with tanh(field) bounded by z."""
    z = min(z, 1)
    return (delta+z)/(1+delta*z)


def paired_sum(rho, factor):
    return (1+factor)/2*(1/(1-rho*factor)+1/(factor-rho))


def test(b, s, factor):
    assert b >= 0 and s >= 0 and factor > 1
    q = ceil_sqrt(4*b*b+9)
    assert (q-1)**2 < 4*b*b+9 <= q*q
    x = F(1, 20)
    delta = (1+x)/(1-x)**3-1
    rho = influence(delta, 4*s*(q-1))
    assert delta < F(9, 40)
    out = dict(temporal=str(b), spatial=str(s), q=q, L=str(factor),
               sufficient=False, old_224sL_test=bool(224*s*ceil(4*(1+b)) <= 1))
    if rho*factor < 1:
        row = 12*s*q*paired_sum(rho, factor)
        out.update(row_upper=str(row), sufficient=bool(row < 1))
    if s*q <= F(3, 112) and factor <= F(5, 4):
        assert out['sufficient']
    if s*q <= F(1, 56) and factor <= 2:
        assert out['sufficient']
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    assert sum(F(3**k, factorial(k)) for k in range(9)) > 20
    rows = []
    for u, L, rho, expected in [(F(3,112), F(5,4), F(13,40), F(19683,19684)),
                                (F(1,56), F(2), F(3,10), F(135,136))]:
        assert influence(F(9,40), 4*u) <= rho and rho*L < 1
        row = 12*u*paired_sum(rho, L)
        assert row == expected < 1
        rows.append(dict(sq_max=str(u), L=str(L), rho=str(rho), row_upper=str(row)))
    examples = []
    for b in map(F, (0, 1, 4, 20, 100, 1000)):
        q = ceil_sqrt(4*b*b+9)
        examples.extend((test(b, F(3,112*q), F(5,4)), test(b, F(1,56*q), F(2))))
    controls = [test(b, b, F(5,4)) for b in (F(1,200), F(4,5), F(1), F(5), F(20))]
    assert [x['sufficient'] for x in controls] == [True, False, False, False, False]
    assert all(x['sufficient'] and not x['old_224sL_test'] for x in examples)
    report = json.dumps(dict(rate='log(L)/q per time step when sufficient',
                             rows=rows, anisotropic_examples=examples, isotropic_controls=controls),
                        indent=2)+'\n'
    if args.write:
        OUT.write_text(report)
    print(report, end='')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the certificate checks.')
    main()
