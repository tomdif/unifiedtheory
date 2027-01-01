#!/usr/bin/env python3
"""Finite identities used in the three-period spatial-cube criterion."""

import argparse
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

OUTPUT = Path(__file__).resolve().parents[1] / 'data/wilson_pressure_exit.json'


def derivatives():
    # At a point of an exponential family p_i proportional to w_i exp(-D_i),
    # any positive probabilities are possible with fixed base weights w_i.
    count = nonzero = 0
    for weights in product(range(1, 4), repeat=3):
        p = [F(w, sum(weights)) for w in weights]

        def mean(values):
            return sum(x*y for x, y in zip(p, values))

        for d in combinations_with_replacement(range(-2, 4), 3):
            b = mean(d)
            z = [x-b for x in d]
            for velocity in ((-2, 1, 3), (0, 0, 0), (3, -2, 4)):
                # Enforce the diagonal identity E D' = 4 E D.
                v = [x-mean(velocity)+4*b for x in velocity]
                dp = [pi*(4*b-vi) for pi, vi in zip(p, v)]
                assert sum(dp) == 0 and mean(v) == 4*b
                db = sum(pi*x + qi*y for pi, qi, x, y in zip(dp, p, d, v))
                ds = -4*b + db
                dv = sum(pi*x*x + 2*qi*x*(y-db) for pi, qi, x, y in zip(dp, p, z, v))
                da = ds + dv/2
                assert ds == -mean([x*y for x, y in zip(z, v)])
                assert da == -mean([x*x*(y-4*b) for x, y in zip(z, v)])/2
                count += 1
                nonzero += int(da != 0)
    assert nonzero
    return dict(identity_checks=count, nonzero_corrected_derivatives=nonzero)


def clocks():
    # Take eigenvalues x_i and time two. For k=2r, exp(k*d) is a
    # rational number. The half-clock chi-square is the case k=1.
    count = long = 0
    for rank in range(1, 6):
        for x in combinations_with_replacement(range(1, 8), rank):
            z1, z2, z3 = (sum(t**s for t in x) for s in (1, 2, 3))
            delta = F(z1*z3, z2**2)-1
            chi = sum((F(a*a, z2)-F(a, z1))**2 / F(a, z1) for a in x)
            assert chi == delta >= 0
            assert delta*z2**2 == sum(i*j*(i-j)**2 for i, j in combinations(x, 2))
            assert (delta == 0) == (x[0] == x[-1])
            count += 1
            for k in (2, 3, 5, 12, 25, 100):
                zlong = sum(t**(2+k) for t in x)
                exp_kd = F(z1, z2)**k * F(zlong, z2)
                assert exp_kd >= (1+delta)**k
                # Multiply every transfer eigenvalue by three, so that
                # each raw log partition changes by a linear term.
                assert exp_kd == F(3*z1, 9*z2)**k * F(3**(2+k)*zlong, 9*z2)
                long += 1
    return dict(chi_square_checks=count, long_clock_checks=long)


def bounds():
    count = 0
    for i, j in product(range(-17, 18), repeat=2):
        b, z = F(i, 4), F(j, 4)
        assert abs(z-3*b)+6*(z+b) <= 7*abs(z)+9*max(b, 0)
        # 2 cosh(x/2)-2 >= x^2/4 + x^4/192 >= |x|^3/14.
        assert z**2/4+z**4/192 >= abs(z)**3/14
        count += 1
    assert 8**2*3 < 14**2
    cubic = 7*14//2
    slope = 9*4//2
    now, earlier = 6*4//2, 48*4//2
    assert (cubic, slope, now, earlier) == (49, 18, 12, 96)
    # The 3/2 clock gives c <= 2X/3 + smaller terms.
    fixed = 12 + 12*F(2, 3)
    assert fixed == 20 and 3*fixed > cubic
    # Directed derivative with the auxiliary spatial side 2L/5.
    alpha = F(2, 5)
    k = 3/(1-alpha)-1
    coeff = 6*alpha**(-3)/(1-alpha)
    assert (k, coeff, 2*(4+k)) == (4, F(625, 4), 16)
    intercept = 7*k
    scale = (12+coeff)/12
    longer = intercept+scale
    assert scale == F(673, 48) and longer == F(2017, 48)
    # A strictly admissible test slope and a supersolution in (11).
    b, eta, q = F(1, 44), F(1, 10), F(49, 50)
    p = b*(scale+eta)
    assert 0 < p < q < 1 and q*(1-p) > b*(intercept+eta)
    return dict(grid_checks=count, fixed_threshold=str(1/fixed),
                longer_threshold=str(1/longer), derivative_coefficients=[cubic, slope, now, earlier],
                longer_intercept=int(intercept), longer_scale=str(scale))


def area_and_cap():
    # Bounds on e and e^(1/3) by positive series. Bound the tail of e
    # from term six by a geometric series of ratio 1/7.
    lower_e = F(163, 60)
    assert lower_e > F(8, 3) and lower_e**5 > 144
    assert lower_e + F(1, 720)/(1-F(1, 7)) < F(11, 4)
    assert F(25, 18) > 1 + F(3, 8)
    assert F(8, 3)**2 < 8
    third = 12*4 + F(2*12**3, 144)
    assert third == 72 and third*F(7, 2) == 252
    assert 252 < 49*6 and 56 < 49*6 and F(7, 2) < 2*6
    assert (56*8, F(7, 2)*9, F(7, 2)*6, F(7, 2)*48) == (448, F(63, 2), 21, 168)
    for i in range(101):
        w = F(i, 100)
        assert (1-w)**2 + 2*w*(1-w)*2 + 3*w*w == 1+2*w
    t = F(1, 2)
    short = 6*t*t + (1-t**3)/t + 6*t*(1-t)
    assert short == 1/t + 6*t - t*t == F(19, 4)
    vacuum = 1/t + 2*t
    assert vacuum == 3
    assert 2*(short-1) == F(15, 2) < 8
    assert short < 5
    R = 9*8 + 6*3 + 6*vacuum
    area_delta, area_log = 2*R, 56*5+F(7, 2)*R
    endpoints = (2*short-1)-F(1, 2)+3
    assert (area_delta, area_log, endpoints) == (216, 658, 11)
    return dict(area_delta_divisor=int(area_delta),
                area_log_divisor=int(area_log), area_window_cost=int(endpoints),
                short_clock_coefficient=str(short), capped_third_coefficient=int(third))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = dict(bounds=bounds(), clocks=clocks(), derivatives=derivatives(),
                  area_and_cap=area_and_cap())
    text = json.dumps(record, indent=2, sort_keys=True)+'\n'
    if args.write:
        OUTPUT.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
