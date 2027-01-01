#!/usr/bin/env python3
"""A signed one-window Wilson test. No estimate on the first six defects is assumed."""
import argparse
from fractions import Fraction as F
import json
from math import prod
from pathlib import Path
from random import Random

from flint import arb as A, ctx


def check(x, label):
    if not x:
        raise ArithmeticError(label)


def ceil12(x):
    return int((x*10**12).upper().ceil().unique_fmpz())


def project():
    # Fourier norm squared after 62 independent fine links, gauge averaged.
    h = A(15)
    q = A(902)/1000
    check(h.bessel_i(2)/h.bessel_i(1) < q, 'tilt up to 15')
    r = q**124
    small = 4*r/(1-3*r)
    V = 1280**3
    squares = 3*V*4*r**4/(1-3*r**4)
    check(30*small < 1 and A(1).exp()*10 < 30, 'animal series')
    larger = 3*V*30**5*small**6/(1-30*small)
    chi2 = (squares+larger).expm1()
    osc = 5*4**6
    residual = 4*chi2*osc*A(3*V).sqrt()
    check(residual < A(12)/1000, 'coarse log odds')
    return dict(side=1280, spacing=64, free_links=62,
                chi2_upper_1e18=int((chi2*10**18).upper().ceil().unique_fmpz()),
                residual_upper_1e12=ceil12(residual))


def scalar(m, allowance):
    # For x >= 10 use 1/x. At 0 < x < 1 use tanh(x/2) <= x/2.
    scale = 512
    upper = A(1)/10
    check(2**(m-2) >= 10, 'below one')
    for j in range(scale, 10*scale):
        t = (A(j+1)/(2*scale)).tanh()
        y = 2*t**(m-1)/(1+t**(m-2))
        upper = max(upper, (scale*y/j).upper())
    cap = A(ceil12(upper)) / 10**12 + A(1)/10**7
    budget = A(65013)/10**6
    loss = cap*(A(allowance)/1000+A(12)/1000)
    check(upper < cap and 1-loss > (-budget).exp(), 'mean budget')
    check(40960 % m == 0 and (40960//m) % 64 == 0, 'spatial and temporal grid')
    row = dict(windows=m, ticks=40960//m, subdivisions=9*scale, mean_allowance_1e3=allowance,
               coefficient_upper_1e12=ceil12(upper), mean_loss_upper_1e12=ceil12(loss))
    if m == 640:
        threshold = A(26)/5
        t = (threshold/2).tanh()**m
        value = 2*t/(1+t)
        check(value+A(6)/100 < 1-(-budget).exp(), 'rare events')
        check(upper < A(1028)/10000 and 1-A(1028)*612/10**7 > (-budget).exp(),
              'rounded comparison')
        row['threshold_score_upper_1e12'] = ceil12(value)
    return row


def finite():
    # Exhaust both orientations on every edge of short Ising cycles. Compare
    # with the orbit sums and the signed rational and unsigned estimates.
    rng = Random(128094)
    count = 0
    for m in range(2, 9):
        for j in range(12):
            pairs = [(rng.randrange(1, 18), rng.randrange(1, 18)) for _ in range(m)]
            if j == 0:
                pairs = [(4, 1)]*m
            d = [F(a-b, a+b) for a, b in pairs]
            r = prod(d)
            signed = [2*v*abs(v)**(m-2)/(1+abs(v)**(m-2)) for v in d]
            neutral = sum(2*abs(v)**m/(1+abs(v)**m) for v in d)/m
            same = crossed = 0
            stat = F(0)
            for mask in range(2**m):
                bit = [(mask >> i) & 1 for i in range(m)]
                weight = prod(pair[b] for pair, b in zip(pairs, bit))
                if sum(bit) % 2:
                    crossed += weight
                else:
                    same += weight
                    stat += weight*sum((-1)**b*s for b, s in zip(bit, signed))/m
            gap = 1-F(crossed, same)
            check(gap == 2*r/(1+r), 'orbit ratio')
            check(stat/same >= gap and neutral >= gap, 'scores')
            if j == 0:
                check(stat/same == neutral == gap, 'constant magnitude')
            count += 1
    return count


def run(bits):
    ctx.prec = bits
    plans = [(640, 600), (320, 540), (160, 500), (80, 450), (40, 398), (20, 345)]
    return dict(projected_cut=project(), signed_bound=[scalar(m, a) for m, a in plans],
                exact_cycles=finite(),
                first_six_defects_bounded=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(160, 256), default=160)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(run(args.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1] / 'data/wilson_mk_window.json').write_text(record)
    print(record, end='')
