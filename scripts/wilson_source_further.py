"""Exact finite checks for WILSON_SOURCE_FURTHER.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')


def block_geometry():
    cells = blocks = 0
    for m in (32, 48, 64):
        seen = set()
        for j in (-1, 0, 1, 2, 3):
            length = 2**max(0, j)
            start = 0 if j == -1 else length
            times = range(start, start+length)
            count = m//(4*length)
            for y in product(range(count), repeat=3):
                sides = [range(length*u, length*(u+1)) for u in y]
                points = set(product(times, *sides))
                assert len(points) == length**4 and seen.isdisjoint(points)
                assert all(0 <= v < m//2 for pt in points for v in pt)
                seen.update(points)
                blocks += 1
                h = Q(sum(y)-2, 3)
                assert len(points)*(h/length**2)**2 == h**2
            if j >= 0:
                # Worst band edge at b E = 1/(4 L). Lower bounds
                # exp(-x) >= 1-x and cos(x) >= 1-x^2/2.
                heat = sum(1-Q(t, 4*length) for t in times)
                phase = sum(1-Q(d, 4*length)**2/2 for d in range(length))
                assert heat**2*phase**6 / length**4 >= Q(length**4, 256)
                assert Q(1, length**3)*(length**4)**2 == length**5
        cells += len(seen)
    return {'blocks': blocks, 'disjoint_cells': cells}


def gaussian_comparison():
    # Each strip has three overlapping averages of three independent signs.
    # Its source bound has A=1/2 by cosh(u)<=exp(u^2/2) and averaging.
    vectors = [(Q(a+b, 2), Q(b+c, 2), Q(c+a, 2))
               for a, b, c in product((-1, 1), repeat=3)]
    assert sum(x[0]*x[1] for x in vectors) != 0
    tests = 0
    for weights in ((1, 1, 1), (1, -2, 3), (0, 2, -1)):
        dots = [sum(a*b*t for a, b, t in zip(u, v, weights))
                for u, v in product(vectors, repeat=2)]
        for n in range(1, 8):
            # Coefficients of z^(2n) in the exact dot MGF and
            # the independent Gaussian upper product in (6).
            exact = sum(x**(2*n) for x in dots)/(len(dots)*factorial(2*n))
            upper = Q(0)
            for i in range(n+1):
                for j in range(n-i+1):
                    term = Q(1)
                    for t, k in zip(weights, (i, j, n-i-j)):
                        term *= Q(comb(2*k, k)*t**(2*k), 4**k)
                    upper += term
            assert 0 < exact < upper
            tests += 1
    return {'correlated_marginal_states': len(vectors),
            'even_coefficient_comparisons': tests}


def dyadic_tail():
    # b=1, a=1/4, d=1/8. On E in (1/(8L),1/(4L)] use
    # (1-exp(-E/4))^2/4 >= (E/(4+E))^2/4 >= 1/(4356 L^2).
    pairs = 0
    grid = [Q(u, 2**k) for k in range(1, 10) for u in (1, 3, 5)]
    lengths = [2**j for j in range(10)]
    for x, y in product(grid, repeat=2):
        for h in (1, 5):
            cost = 1+sum(l**h for l in lengths if 4*l*max(x, y) <= 1)
            assert (x+y)**(-h) <= 8**h * cost
            pairs += 1
    for l in lengths:
        low = Q(1, 8*l)
        assert (low/(4+low))**2/4 >= Q(1, 4356*l*l)
        assert l**5*Q(1, l**2)**2 == l
    tests = 0
    for masses in product(range(3), repeat=6):
        dyadic = sum(2**j*m*m for j, m in enumerate(masses))
        tails = sum(2**j*sum(masses[j:])**2 for j in range(len(masses)))
        # (1-1/sqrt(2))^-2 < 12.
        assert tails <= 12*dyadic
        tests += 1
    return {'kernel_comparisons': pairs, 'tail_sequences': tests,
            'annulus_multiplier_lower_constant': '1/4356'}


if __name__ == '__main__':
    print(json.dumps({'geometry': block_geometry(),
                      'gaussian': gaussian_comparison(),
                      'dyadic': dyadic_tail()}, indent=2, sort_keys=True))
