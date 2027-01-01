#!/usr/bin/env python3
"""Bound normalized doubling costs on the actual MK trajectory, steps 1-11."""
import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True
import wilson_link_diameter as tube
from wilson_mk_interval import A, N, check, convolve, ctx, initial, norm, step

# For each j use every b between zero and this endpoint in eighths.
ENDPOINTS = (5, 7, 9, 11, 13, 15, 18, 20, 20, 20, 20)
SCALE = 10**9


def up(x, scale=SCALE):
    return int((scale*x).upper().ceil().unique_fmpz())


def profile(g, tail):
    # f(x)=1+a x+c(4x^2-1)+r(x). Keep the correlation in a^2-8c.
    a, c = 2*g[1], g[2]
    u, v = norm(a), norm(c)
    r = tail+sum((k+1)*norm(g[k]) for k in range(3, N+1))
    # tail is the *specific* fourth-convolution bound H^4/(N+2)^6.
    dr = ((N+2)**2*tail+sum((k+1)*k*(k+2)*norm(g[k]) for k in range(3, N+1)))/3
    lo = 1-u-v-r
    check(lo > 0, 'uniform positive density')
    p = norm(a*a-8*c)
    err = dr+u*r
    deriv = (p+3*u*v+err)/lo
    osc = (p/2+2*u*v+2*err)/lo
    influence = (max(u, deriv)+deriv)*(6*osc).exp()/4
    return dict(linear=up(u), residual_derivative=up(deriv),
                residual_oscillation=up(osc), log_lipschitz=up(u+deriv),
                influence=up(influence), deviation=up(u+3*v+r))


def profiles():
    bounds = [{} for _ in ENDPOINTS]
    for i in range(20):
        h = A(1)/16
        series, high = initial(h*(2*i+1), h)
        g, tail = convolve(series, A(0), high)
        for j, endpoint in enumerate(ENDPOINTS, 1):
            if i < endpoint:
                for k, val in profile(g, tail).items():
                    row = bounds[j-1]
                    row[k] = max(row.get(k, 0), val)
            if j != len(ENDPOINTS):
                g, tail = step(g, tail)
    check(bounds[8]['deviation'] < 12100000, 'ninth iterate norm')
    return bounds


def tube_test(g, k, rate, rho):
    old = tube.NUM, tube.DEN
    try:
        tube.NUM, tube.DEN = Fraction(g).as_integer_ratio()
        cert = tube.rows(k, rate)
    finally:
        tube.NUM, tube.DEN = old
    for row in cert['rows']:
        check(max(row['spatial_ceil_1e9'], row['temporal_ceil_1e9']) < A(rho)*SCALE,
              'weighted tube comparison')
    x = A(rate).exp()
    # Time weights at interior transverse legs, endpoints, and outward legs.
    check(A(g)*max(4+x+1/x, 4+x+x.sqrt(), 6*x.sqrt()) < 1, 'fixed cut')
    return cert


def run(bits):
    ctx.prec = bits
    data = profiles()
    plans = [('0.1001', 32, '0.50', '0.989')]*7+[
        ('0.093', 16, '0.95', '0.970'), ('0.0032', 0, '3', '0.2'),
        ('0.0000001', 0, '8', '0.001'), ('0.000000001', 0, '12', '0.001')]
    tubes = [tube_test(*plans[i]) for i in (0, 7)]
    output = []
    total = A(0)
    for j, ((gs, k, rate, ceiling), row, b8) in enumerate(zip(plans, data, ENDPOINTS), 1):
        g, alpha, rho = A(gs), A(rate), A(ceiling)
        n = 40*2**(11-j)
        s = n//4
        check(row['influence'] <= Fraction(gs)*SCALE and k+3 <= 2*s,
              f'schedule applicability at {j}')
        if not k:
            check(g*(12+2*alpha.cosh()+4*(alpha/2).cosh()) < rho, 'one-link comparison')
        H = A(row['log_lipschitz'])/SCALE
        upper = 48*H*n**3*(-alpha*(s-A(1)/2)).exp()/((1-rho)*(1-(-2*alpha*s).exp()))
        check(upper > 0, 'positive enclosure')
        digits = int((-upper.log()/A(10).log()).lower().floor().unique_fmpz())
        check(upper < A(1)/10**digits, 'cost exponent')
        total += upper
        output.append(dict(j=j, side=n, beta_upper_eighths=b8, profile_1e9=row, tube=k,
                           g=gs, alpha=rate, rho=ceiling, D_lt_ten_to=-digits))
    check(total < A(1)/10**21, 'all applicable costs')
    return dict(cost_sum_upper_1e27=up(total, 10**27), profiles=output, tube_certificates=tubes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(160, 256), default=160)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(run(args.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1] / 'data/wilson_mk_comparison.json').write_text(record)
    print(record, end='')
