"""Exact finite checks for WILSON_SOURCE_LIMIT.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')


def diagonal():
    # Coordinates in units of B.  The same (k,l) array has two different
    # identifications before and after the shift is dropped in u.
    points = rows = 0
    for m in (8, 16, 24, 32, 64, 128):
        assert m % 4 == 0
        original, untwisted = set(), {}
        for k, ell in product(range(m//2), range(m)):
            x, y = k+ell, k-ell
            original.add((x % m, y % m))
            # Reflection in u=k+1/2 reverses both ordinary coordinates
            # and exchanges them.  Its partner has the same v.
            a, b = 2*k+1-y, 2*k+1-x
            assert a+b == 2*(k+1) and a-b == 2*ell
            assert (-1)**((a+b)//2) == -(-1)**k
            # Reduce on generators (m/2,m/2), (0,2m).
            quot, j = divmod(x, m//2)
            yr = (y-quot*(m//2)) % (2*m)
            assert (j, yr) not in untwisted
            untwisted[j, yr] = (-1)**k
            points += 1
        assert original == {(x, y) for x in range(m) for y in range(m)
                            if (x-y) % 2 == 0}
        assert len(untwisted) == m*m//2
        for j in range(m//2):
            signs = [untwisted[j, (j+2*r) % (2*m)] for r in range(m)]
            assert signs == [(-1)**(j+r) for r in range(m)]
            # Reflect the row through x=j+1/2.  Its y values and signs
            # stay fixed, independent of the original next row.
            reflected = {(2*j+1-j, (j+2*r) % (2*m)): signs[r] for r in range(m)}
            assert all(reflected[j+1, (j+2*r) % (2*m)] == (-1)**(j+r)
                       for r in range(m))
            rows += 1
    return {'diagonal_centers': points, 'alternating_rows': rows}


def tilts():
    coeff = [Q((-1)**j*comb(6, j), 64) for j in range(7)]
    assert coeff == coeff[::-1] and sum(map(abs, coeff)) == 1
    for k in range(6):
        assert sum(q*(j-3)**k for j, q in enumerate(coeff)) == 0
    count = 0
    for m in range(8, 105, 8):
        # Verify the coefficient identity for arbitrary entries, including wrap.
        for position in range(m):
            weight = sum((-1)**((position-j) % m)*q for j, q in enumerate(coeff))
            assert weight == (-1)**position
            count += 1
    geometries = 0
    for J, R in product((4, 8, 12, 16, 32768), (1, 2, 4, 16, 128)):
        T = 8*R
        m = J*T
        for swap in (False, True):
            steps = (1, 2, 1, 1) if swap else (1,)*4
            sides = (m//2, 2*m, m, m) if swap else (m,)*4
            assert prod(sides) == m**4
            assert all((J//d) % 2 == 0 for d in steps)
            strength = (2 if swap else 1)*prod(J//d for d in steps)
            assert strength == J**4
            small = T//2 if swap else T
            shortened = prod(n//(J*small) for n in sides)
            assert shortened == (16 if swap else 1)
            assert Q(shortened, m**4) == Q(1, J**4*small**4)
            assert small % (2*R) == 0
            geometries += 1
    return {'difference_coefficients': list(map(str, coeff)),
            'periodic_coefficient_checks': count, 'normalizations': geometries}


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def ptrace(a, k):
    out = a
    for _ in range(k-1):
        out = mm(out, a)
    return sum(row[i] for i, row in enumerate(out))


def holder():
    # The first example includes non-self-adjoint positive-entry rows.
    # The second has symmetric rows.  All comparisons retain the closing shift.
    shift = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    strict = 0
    for symmetric, k in product((False, True), (4, 6, 8, 12)):
        out = shift
        bound = 1
        for j in range(k):
            a = [[1+(x*x+3*y+5*j*x+7*j*y) % 13 for y in range(3)]
                 for x in range(3)]
            if symmetric:
                a = mm(a, list(zip(*a)))
            out = mm(out, a)
            bound *= ptrace(mm(a, list(zip(*a))), k//2)
        assert ptrace(out, 1)**k < bound
        strict += 1
    return strict


def summability():
    beta = 6*Q(31, 32)**4
    assert beta > 5
    for j in range(1, 500):
        assert (2*j+1)**4-(2*j-1)**4 == 64*j**3+16*j <= 80*j**3
    for k in range(6, 15):
        r = 2**k
        good = sum(min(2*j+1, 2*r-2*j-1)*32 >= r for j in range(r))
        assert Q(good, r) == Q(31, 32)
    return {'beta': str(beta), 'integer_exponent_below_beta': 5,
            'one_axis_good_fraction': '31/32'}


if __name__ == '__main__':
    print(json.dumps({'periods': diagonal(), 'tilts': tilts(),
                      'shifted_trace_comparisons': holder(),
                      'summability': summability()}, sort_keys=True, indent=2))
