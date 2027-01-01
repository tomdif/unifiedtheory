#!/usr/bin/env python3
"""Scalar and two-state checks for WILSON_WINDOW_REFLECTION.md."""
import argparse
import json
from pathlib import Path

from flint import arb as A, ctx


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def floor_scaled(value, scale):
    return int((value * scale).lower().floor().unique_fmpz())


def scalar(m, c_units, allowance):
    w = 40960 // m
    check(m % 2 == 0 and w % 64 == 0 and w*m == 40960, 'exact window tiling')
    c = A(c_units)/10000
    # Check F(x) = log(m-(m-1)x) - c(1-x^p) >= 0, 0<=x<=1.
    p = 4*A(m-1)/(m-2)
    peak = (p-1)*m/(p*(m-1))

    def slope(x):
        return c*p*x**(p-1)*(m-(m-1)*x)-(m-1)

    check(0 < peak < 1 and slope(peak) > 0 and slope(A(1)) < 0, 'two critical points')
    lo, hi = A(0), peak
    for _ in range(28):
        mid = (lo+hi)/2
        if slope(mid) < 0:
            lo = mid
        else:
            check(slope(mid) > 0, 'unresolved root')
            hi = mid
    lower = (m-(m-1)*hi).log() - c*(1-lo**p)
    check(lower > 0, 'interior minimum')
    budget = A(65013)/1000000
    required = budget+2*c*(1-(-budget).exp())
    check(required > A(allowance+12)/1000, 'six-term allowance')
    return dict(windows=m, ticks=w, coefficient_lower_1e4=c_units,
                minimum_margin_lower_1e9=floor_scaled(lower, 10**9),
                required_mean_lower_1e9=floor_scaled(required, 10**9),
                sufficient_six_terms_1e3=allowance)


def direct():
    m = 640
    alpha = A(319)/639
    # The numerator decreases in t. Use its right endpoint and the
    # denominator's left endpoint on [0,9/10], then a concavity bound.
    scale, c = 1000, A(15)/2
    for j in range(9*scale//10):
        t = A(j+1)/scale
        v = A(max(j+1,scale//5))/scale
        lower = ((1+(m-1)*(1-t**alpha))/v).log()
        check(lower > c*(1-(A(j)/scale)**2), 'clipped ratio')
    check(5*(1+A(m-1)*alpha/10).log() > c, 'terminal interval')
    d = A(65013)/10**6
    delta = 1-(-d).exp()
    check(c > 5/(m*delta.sqrt()), 'increasing lower bound')
    bound = d/2+c*delta-10*delta.sqrt()/m
    check(bound > A(1)/2, 'symmetric information ceiling')
    return dict(windows=m, coefficient_lower_1e1=75, subdivisions=900,
                sufficient_information_1e3=500,
                required_information_lower_1e9=floor_scaled(bound, 10**9))


def binary():
    # Unit Perron root, second eigenvalue exp(-h/T), (sin theta cos theta)^2=r.
    h = A(339)/100
    T, w = 40960, 64
    r = A(23)/10000
    p = (1+(1-4*r).sqrt())/2
    def power(t):
        y = (-h*t/T).exp()
        off = r.sqrt()*(1-y)
        return [[p+(1-p)*y, off], [off, 1-p+p*y]]

    z = 1+(-h).exp()
    cost = 2*z.log()-(1+(-2*h).exp()).log()
    check(cost > A(65013)/1000000, 'two-state failure of target')
    mu = [power(T)[i][i]/z for i in range(2)]
    left, right = power(w), power(T-w)
    joint = [[left[i][j]*right[i][j]/z for j in range(2)] for i in range(2)]
    value = 2*sum((joint[i][j]-mu[i]*mu[j])*left[i][j].log()
                  for i in range(2) for j in range(2))
    direct = sum(joint[i][j]*joint[a][b] *
                 (left[i][j]*left[a][b]/(left[i][b]*left[a][j])).log()
                 for i in range(2) for j in range(2)
                 for a in range(2) for b in range(2))
    check((value-direct).contains(0), 'direct cross ratio')
    check(A(111)/100 < value < A(1112)/1000, 'two-state signed mean')
    check(value > cost+2*A(61065)/10000*(1-(-cost).exp()), 'entropy lower bound')

    m = T//w
    W = [[left[i][j]*(mu[i]*mu[j]).sqrt() for j in range(2)] for i in range(2)]
    info = sum(joint[i][j]*(joint[i][j]/(mu[i]*mu[j])).log()
               for i in range(2) for j in range(2))
    u = sum(joint[i][j]*(joint[i][j]/W[i][j]).log()
            for i in range(2) for j in range(2))
    def cmi(t):
        b, c, d = power(t-w), power(T-t), power(t)
        return sum(left[i][j]*b[j][k]*c[k][i]/z *
                   (left[i][j]*b[j][k]*mu[i]/(d[i][k]*joint[i][j])).log()
                   for i in range(2) for j in range(2) for k in range(2))

    s = sum(cmi(k*w) for k in range(2, m))
    check((info-z.log()-m*u-s).contains(0), 'ring entropy identity')
    t = (T+w)//2
    mid = cmi(t)
    small, large = power(T-t), power(t)
    M = [[(small[i][j]*large[i][j]/z).sqrt() for j in range(2)] for i in range(2)]
    H = [[sum(M[i][k]*M[k][j] for k in range(2))/(mu[i]*mu[j]).sqrt()
          for j in range(2)] for i in range(2)]
    check(s > (m//2-1)*mid, 'conditioned directed arc')
    check(mid > -sum(joint[i][j]*H[i][j].log() for i in range(2) for j in range(2)),
          'posterior affinity')
    check(sum(mu[i]*mu[j]*H[i][j]**2 for i in range(2) for j in range(2))
          < (-cost).exp(), 'purity')
    g = [[power(T)[i][j]/(z*(mu[i]*mu[j]).sqrt()) for j in range(2)]
         for i in range(2)]
    delta = 1-(-cost).exp()
    error = sum(mu[i]*mu[j]*(joint[i][j]/W[i][j]-g[i][j])**2
                for i in range(2) for j in range(2))
    check(error < 4*delta/m**2, 'complementary arc error')
    rev = sum(mu[i]*mu[j]*(mu[i]*mu[j]/joint[i][j]).log()
              for i in range(2) for j in range(2))
    check(info+rev > cost/2+A(15)*delta/2-10*delta.sqrt()/m,
          'symmetric information lower bound')
    return dict(period=T, ticks=w, h_1e2=339, r_1e4=23, conditional_terms=m-2,
                cost_floor_1e9=floor_scaled(cost, 10**9),
                mean_floor_1e9=floor_scaled(value, 10**9))


def run(bits):
    ctx.prec = bits
    plans = [(640,61065,821), (320,53908,731), (160,46692,640),
             (80,39388,548), (40,31947,455), (20,24281,358)]
    return dict(rows=[scalar(*row) for row in plans], binary_comparison=binary(),
                direct_test=direct(),
                six_wilson_terms_bounded=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(160, 256), default=160)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(run(args.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1]/'data/wilson_window_reflection.json').write_text(record)
    print(record, end='')
