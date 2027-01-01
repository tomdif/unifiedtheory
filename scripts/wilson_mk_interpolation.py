#!/usr/bin/env python3
"""Scalar audit for the nine local MK interpolations, conditional on the profile record."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def upward(value, scale):
    return -(-value.numerator*scale // value.denominator)


def result():
    profile = json.loads((ROOT / 'data/wilson_mk_comparison.json').read_text())['profiles'][8]
    deviation = profile['profile_1e9']['deviation']
    check(profile['j'] == 9 and profile['side'] == 160 and profile['beta_upper_eighths'] == 20,
          'ninth-iterate profile geometry')
    delta = F(121, 10000)
    check(0 < deviation <= delta*10**9, 'full ninth-iterate norm')
    volume = 160**3
    p = F(1, 5)
    prob = 1-(1-p)**6-6*p*(1-p)**5
    # Worst non-simple support has seven edges and six vertices.
    check(F(4, 5) > 2*(1-p)**6, 'increase in vertex count')
    check(delta/(2*p*(1-p)**4) < 1, 'decrease along maximal vertex count')
    squares = 3*volume*delta**4/64
    tail = (volume*delta/2)*(5*delta/4)**5/(1-5*delta/4)
    branched = volume*prob*(delta/p)**7/(6*2**5*(1-p)**22)
    total = squares+tail+branched
    check(total < F(71, 10**4), 'total electric activity')
    # exp(total)-1 <= total/(1-total).  sin(x) >= x-x^3/6.
    angle = F(72, 10**4)
    check(total/(1-total) < angle-angle**3/6, 'endpoint angle')
    budget = F(1725, 10**4)
    check(9*F(33, 10**4) <= budget**2, 'sum of nine squared angles')
    # cos(x)^4 >= (1-x^2/2+x^4/24-x^6/720)^4, exp(-z) <= 1-z+z²/2-z³/6+z⁴/24.
    x = angle+budget
    z = F(65013, 10**6)
    check(0 < x < 1 and 0 < z < 1, 'alternating series domain')
    cosine = 1-x*x/2+x**4/24-x**6/720
    check(cosine**4 > 1-z+z**2/2-z**3/6+z**4/24, 'original normalized target')
    n = 40*2**11
    width = 2**9
    q = n//4
    a = (q-width)//2
    check(2*a+width == q and n//width == 160, 'window placement')
    # Use sqrt(2) < 10/7 and drop the near-maximizer ratio to power a.
    initial = F(10, 7)*3*F(5, 2)*n**3*F(8, a+8)**8/2**8
    check(initial < F(4, 10**12), 'compensated initial tangent')
    return dict(source_deviation_1e9=deviation, side=n, width=width, separation=2*a,
                activity_upper_1e12={key: upward(value, 10**12) for key, value in
                                     [('squares', squares), ('cycles_ge_6', tail),
                                      ('branched', branched), ('total', total)]},
                endpoint_angle_lt_1e4=72, initial_tangent_upper_1e15=upward(initial, 10**15),
                sufficient_angle_1e4=1725, sufficient_overlap_cost_1e4=33,
                conditional_D_lt_1e6=65013, mixed_integrals_estimated=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(result(), indent=2, sort_keys=True)+'\n'
    if args.write:
        (ROOT / 'data/wilson_mk_interpolation.json').write_text(record)
    print(record, end='')
