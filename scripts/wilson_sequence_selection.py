"""Exact finite checks for WILSON_SEQUENCE_SELECTION.md."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')


def prefix_budgets():
    g = Q(1, 128)
    count = 0
    for jumps in product((1, 2, 7), repeat=4):
        radii = [Q(2)]
        for jump in jumps:
            radii.append(radii[-1] + jump)
        for shares in product((Q(0), Q(1, 3), Q(1)), repeat=4):
            total = [Q(0)]
            fees = []
            for r, share in zip(radii[1:], shares):
                fees.append(share*(g*r-total[-1]))
                total.append(total[-1]+fees[-1])
                assert 0 <= total[-1] <= g*r
            direct = sum(a/r for a, r in zip(fees, radii[1:]))
            parts = total[-1]/radii[-1] + sum(
                total[i]*(1/radii[i]-1/radii[i+1]) for i in range(1, 4))
            upper = g*(1+sum(1-x/y for x, y in zip(radii, radii[1:])))
            assert direct == parts <= upper
            for a, r in zip(fees, radii[1:]):
                delta = Q(40, 17)*a/r
                assert delta <= Q(5, 272)
                assert (1-delta)*Q(17, 23) >= 8*g
                assert delta/(1-delta) <= 3*a/r
            count += 1
    return count


def exponents():
    growth = Q(31, 32)
    inverse, direct = growth/32, 3*growth/128
    assert inverse == Q(31, 1024) and direct == Q(93, 4096)
    bare = direct-Q(1, 32)
    bad = inverse+Q(1, 32)+Q(15, 16)-1
    union = bad+Q(1, 2048)
    close = inverse-6+3
    assert bare < 0 and bad == -Q(1, 1024) and union < 0 and close < -1
    assert 2-Q(15, 16) == Q(17, 16)
    return {'direct': str(direct), 'inverse': str(inverse),
            'bare_shift': str(bare), 'union_excluding_log': str(union),
            'closer_summable': str(close)}


def paired_moments():
    checks = 0
    # Taylor coefficients of the product of the two oppositely tilted MGFs.
    for masses in product((1, 2, 3), repeat=3):
        law = [(Q(i, 3), Q(m, sum(masses))) for i, m in zip((-2, 0, 5), masses)]
        moments = [sum(p*x**k for x, p in law)/factorial(k) for k in range(9)]
        variance = 2*moments[2]-moments[1]**2
        for k in range(9):
            coeff = sum(moments[i]*(-1)**(k-i)*moments[k-i] for i in range(k+1))
            copies = sum(p*q*(x-y)**k for x, p in law for y, q in law)/factorial(k)
            assert coeff == copies >= 0
            if k == 2:
                assert coeff == variance
            if k % 2:
                assert coeff == 0
            checks += 1
    return checks


def inversion():
    checks = 0
    # Write r <= derivative_lower/(4*coefficient_norm).
    for slope, bound in product((Q(1, 64), Q(1, 4), Q(1)), (2, 5, 17)):
        r = slope/(4*bound)
        for k in range(2, 11):
            assert bound*r**k <= slope*r/4
        assert bound*r**2+slope*r/2 < slope*r
        checks += 1
    return checks


if __name__ == '__main__':
    print(json.dumps({'prefix_budget_examples': prefix_budgets(),
                      'exponents': exponents(),
                      'two_copy_coefficients': paired_moments(),
                      'local_inversion_margins': inversion()},
                     sort_keys=True, indent=2))
