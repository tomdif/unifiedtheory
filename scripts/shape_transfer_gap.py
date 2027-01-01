#!/usr/bin/env python3
"""Certify full-disk transfer bounds at lambda=1/100. See SHAPE_TRANSFER_GAP.md.

All enclosures use integer arithmetic. Floating point proposes positive test
vectors and, separately, cross-checks the result by radial quadrature.
"""
import argparse
import json
import math
import operator
import os
from fractions import Fraction
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np
from scipy import linalg as la
from scipy.special import hyp2f1, roots_legendre

OUTPUT = Path(__file__).resolve().parents[1] / 'data/shape_transfer_gap.json'
N = 2048
S = 10**36
D = 10**8


def ceil_div(a, b):
    assert b > 0
    return -(-a // b)


def moments():
    """Floor/ceiling enclosures in units of 1/S. Start with 0 <= q[16N] <= 1."""
    lo, hi = 0, S
    ratios = []
    for k in range(16*N, 0, -1):
        base, mult = (100*k+151)*S, 50*(k+3)
        num = 50*k*S*S
        lo, hi = num // (base-mult*lo), ceil_div(num, base-mult*hi)
        assert 0 < lo <= hi <= S
        ratios.append((lo, hi))
    lower = [50*S*S // (151*S-150*lo)]
    upper = [ceil_div(50*S*S, 151*S-150*hi)]
    for lo, hi in reversed(ratios):
        lower.append(lower[-1]*lo // S)
        upper.append(ceil_div(upper[-1]*hi, S))
    return lower, upper


def tail(lower, upper, k, offset, scale):
    """Bound (k+offset) J_k + scale B_k in units of 1/S."""
    j_lo = 50*(k*lower[k-1]-(k+2)*upper[k])
    j_hi = 50*(k*upper[k-1]-(k+2)*lower[k])
    b_tail = 50*(k*upper[k-1]-j_lo)
    assert 0 < j_lo <= j_hi and b_tail > 0
    return (k+offset)*j_hi + scale*b_tail


def coefficients(m, n):
    """Enclose radial expansion coefficients in units of 1/S^2."""
    if m == 1:
        assert n == 0
        b = [(j+1)*S*S for j in range(N)]
        return b, b
    if m == 2:
        assert n == 0
        lo, hi = [S*S], [S*S]
        for j in range(N-1):
            num, den = (2*j+5)*(2*j+1), (2*j+2)**2
            lo.append(lo[-1]*num // den)
            hi.append(ceil_div(hi[-1]*num, den))
        return lo, hi
    lo, hi = [S], [S]
    for j in range(N):
        lo.append(lo[-1]*(2*j+3) // (2*j+2))
        hi.append(ceil_div(hi[-1]*(2*j+3), 2*j+2))
    return tuple([c[j]*c[j+n] for j in range(N)] for c in (lo, hi))


def witness(b, moments_hi, n):
    """No error assumptions on the proposed vector. All rows are checked below."""
    h = np.array([z / S for z in moments_hi[n:n+2*N]])
    i = np.arange(N)
    matrix = h[i[:, None]+i] * np.array([z / S**2 for z in b])
    v = np.ones(N)
    for _ in range(40):
        v = matrix @ v
        v /= v[0]
    out = [int(z*S) for z in v]
    assert min(out) > 0
    return out


def leading(lower, upper, m, n):
    """Positive-vector bounds on the finite block, plus the omitted trace."""
    b_lo, b_hi = coefficients(m, n)
    v = witness(b_hi, upper, n)
    w_lo = [b*x for b, x in zip(b_lo, v)]
    w_hi = [b*x for b, x in zip(b_hi, v)]
    low, high = S, 0
    for i, x in enumerate(v):
        j = i+n
        lo = sum(map(operator.mul, lower[j:j+N], w_lo))
        hi = sum(map(operator.mul, upper[j:j+N], w_hi))
        low = min(low, lo // (S*S*x))
        high = max(high, ceil_div(hi, S*S*x))
    rem = tail(lower, upper, 2*N, 3, 2)
    trace = ceil_div(sum(b_hi[i]*upper[2*i+n] for i in range(N)), S*S) + rem
    assert 0 < low <= high < S and high-low < S//10**10
    return dict(lower=low*D//S, upper=ceil_div((high+rem)*D, S),
                remainder=ceil_div(rem*D, S), trace_upper=ceil_div(trace*D, S))


def nonradial_unit(lower, upper):
    """HS squared in all n != 0 blocks at m=1. Negative n is dominated."""
    cutoff = 128
    far = tail(lower, upper, cutoff, 1, 1)
    end = 512
    remainder = tail(lower, upper, end, 1, 1)
    values = []
    for n in range(1, cutoff):
        total = 0
        for s in range(n, end):
            k = s-n
            b = (k+1)*(k*(k-1)+6*(n+1)*(s+1)) // 6
            total += b*upper[s]**2
        values.append(ceil_div(total, S)+remainder)
    return dict(cutoff=cutoff, end=end, far_hs_squared=ceil_div(far*D, S),
                near_hs_squared=ceil_div(max(values)*D, S),
                remainder=ceil_div(remainder*D, S))


def clock_returns(lower, upper, m, rank):
    """Enclose <f0, A_m^(M-2) f0> at the origin in units of 1/S."""
    b_lo, b_hi = coefficients(m, 0)
    v_lo, v_hi = lower[:rank], upper[:rank]
    rem = tail(lower, upper, 2*rank, 3, 2)
    scale = S**3
    out = {}
    for step in range(1, 11):
        w_lo = [b*x for b, x in zip(b_lo, v_lo)]
        w_hi = [b*x for b, x in zip(b_hi, v_hi)]
        v_lo = [sum(map(operator.mul, lower[i:i+rank], w_lo)) // scale for i in range(rank)]
        v_hi = [ceil_div(sum(map(operator.mul, upper[i:i+rank], w_hi)), scale) for i in range(rank)]
        if step % 2 == 0:
            out[step+2] = (v_lo[0], v_hi[0]+(step//2)*rem)
    return out


def clock(lower, upper, unit):
    """Control all harmonics at M=8, all even M>=12 by ratio monotonicity."""
    rank = 1024
    p, q, r = [clock_returns(lower, upper, m, rank) for m in range(3)]
    # m>=3 has norm at most 1/2 by the free bound.
    assert r[8][0]*128 > S
    rows = []
    for j in p:
        assert q[j][0] > r[j][1] and p[j][0] > 0
        rows.append(dict(hops=j, lower=(q[j][0]-r[j][1])*D // p[j][1],
                         upper=ceil_div((q[j][1]-r[j][0])*D, p[j][0])))
    # P0(12)/P0(10) <= P0(M+2)/P0(M), while P1 grows at most by ||A1||^2.
    growth_lo = p[12][0]*D // p[10][1]
    growth_hi = ceil_div(unit['upper']**2, D)
    later = ceil_div(q[12][1]*D, p[12][0])
    assert growth_lo > growth_hi
    assert rows[2]['lower'] > max([later]+[x['upper'] for x in rows if x['hops'] != 8])
    # Condition on any measured loop angle. Use rational upper estimates
    # for the sums of b_m and sqrt(b_m) from M=14 onwards.
    assert p[12][0]*1000 >= 85*S and growth_lo >= 755*D//1000
    b, u, v = Fraction(435, 1000), Fraction(831, 1000), Fraction(589, 1000)
    assert later <= b*D and growth_hi <= u*growth_lo and 4*D <= 9*v*growth_lo
    tau = Fraction(2, 3)
    h = tau**10 * Fraction(4, 3) / Fraction(17, 100)
    mass14, mass64 = b*u+h*v, b*u**26+h*v**26
    assert mass14 < Fraction(442, 1000)
    assert b*u < Fraction(602, 1000)**2
    assert (tau**6*Fraction(8, 5))**2 < Fraction(393, 1000)**2*Fraction(17, 100)*Fraction(755, 1000)
    assert 3 < 26*(1-2*mass14)
    tv64 = 2*mass64/(1-2*mass64)
    assert tv64 < Fraction(72, 10000)
    return dict(rank=rank, b1_minus_b2=rows, b1_from_12_upper=later,
                P0_twelve_lower=p[12][0]*D//S,
                midpoint_tv_64_upper=ceil_div(tv64.numerator*D, tv64.denominator),
                successive_P0_lower=growth_lo, successive_P1_upper=growth_hi,
                P2_eight_lower=r[8][0]*D//S)


def certificate():
    lo, hi = moments()
    base = leading(lo, hi, 0, 0)
    first = leading(lo, hi, 0, 1)
    unit = leading(lo, hi, 1, 0)
    others = nonradial_unit(lo, hi)
    assert base['trace_upper']-base['lower'] < first['lower']
    assert max(others['near_hs_squared'], others['far_hs_squared'])*D < unit['lower']**2
    assert 3*unit['lower'] > 2*D
    assert first['upper'] < unit['lower'] < unit['upper'] < base['lower']
    ratios = {}
    for label, block in [('shape', first), ('circle_lift', unit)]:
        q_lo = block['lower']*D // base['upper']
        q_hi = ceil_div(block['upper']*D, base['lower'])
        # -log q = 2 atanh((1-q)/(1+q)) > 2*(t + t^3/3 + t^5/5)
        a, b = D-q_hi, D+q_hi
        log_lo = (2*D*a*(15*b**4+5*a*a*b*b+3*a**4)) // (15*b**5)
        ratios[label] = dict(ratio_lower=q_lo, ratio_upper=q_hi, log_gap_lower=log_lo)
    assert ratios['shape']['log_gap_lower'] >= 22499727
    assert ratios['circle_lift']['log_gap_lower'] >= 9339531
    return dict(rank=N, terminal_ratio=16*N, precision=S, denominator=D, scalar_radial=base,
                scalar_angular_one=first, unit_radial=unit, unit_nonradial=others, clock=clock(lo, hi, unit), **ratios)


def quadrature(end, order):
    """Independent Gauss panels in u=-log(1-|z|^2), using Euler's 2F1 identity."""
    x, w = roots_legendre(order)
    u = (np.arange(0, end, 2)[:, None]+1+x).ravel()
    g = np.exp(-u)
    start = g*np.sqrt(np.tile(w, end//2))*np.exp(-np.expm1(u)/100)
    t = -np.expm1(-u)
    p2 = np.outer(t, t)
    denom = g[:, None]+g[None, :]-np.outer(g, g)
    core = np.outer(start, start)/denom**2
    result, returns = {}, {}
    for m, n in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, -1), (1, 2), (2, 0)]:
        j = abs(n)
        a = (3+(m if n >= 0 else -m))/2
        coeff = math.prod((a+k)/(k+1) for k in range(j))
        mat = core*coeff*p2**(j/2)*hyp2f1(1-a, j+a-2, j+1, p2)
        top = la.eigvalsh(mat, subset_by_index=(len(t)-2, len(t)-1))
        result[f'm{m}_n{n}'] = float(top[-1])
        if m == n == 0:
            result['radial_second'] = float(top[-2])
        if n == 0:
            vec = start
            for M in range(4, 13, 2):
                vec = mat @ vec
                returns[m, M] = float(vec @ vec)
    for M in range(4, 13, 2):
        result[f'b1_minus_b2_{M}'] = (returns[1, M]-returns[2, M])/returns[0, M]
    for label, key in [('shape', 'm0_n1'), ('circle_lift', 'm1_n0')]:
        result[label+'_log_gap'] = math.log(result['m0_n0']/result[key])
    return result


def run():
    cert = certificate()
    small, large = quadrature(10, 20), quadrature(12, 32)
    error = max(abs(large[k]-small[k]) for k in large)
    assert error < 1e-9
    for key, label in [('m0_n0', 'scalar_radial'), ('m0_n1', 'scalar_angular_one'),
                       ('m1_n0', 'unit_radial')]:
        interval = cert[label]
        assert interval['lower'] < large[key]*D < interval['upper']
    for row in cert['clock']['b1_minus_b2']:
        value = large[f"b1_minus_b2_{row['hops']}"]
        assert row['lower'] < value*D < row['upper']
    return dict(lambda_exact='1/100', certificate=cert, quadrature=large,
                max_quadrature_change=error)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh numerical record')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O so all checks are enabled.')
    report = json.dumps(run(), indent=2, sort_keys=True, allow_nan=False)+'\n'
    if args.write:
        OUTPUT.write_text(report)
    print(report, end='')
