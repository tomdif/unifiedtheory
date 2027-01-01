"""Exact finite checks for WILSON_SOURCE_RIGIDITY.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')


def seam_chords():
    # For c_k=A(2k), expand m*c_n-n*c_m in the nonnegative second
    # differences.  Check each coefficient, including the c_0 boundary.
    checks = 0
    for n in range(1, 65):
        for m in range(n+1):
            result = [0]*(n+1)
            for j in range(1, n):
                weight = min(j, m)*(n-max(j, m))
                assert weight >= 0
                result[j-1] += weight
                result[j] -= 2*weight
                result[j+1] += weight
            expected = [0]*(n+1)
            expected[0] += n-m
            expected[n] += m
            expected[m] -= n
            assert result == expected
            checks += 1
    return checks


def prefix_sums():
    # Equation (5) with all 16 terms of the mixed forward difference.
    values = []
    for sides in ((1, 2, 3, 4), (4, 3, 2, 5), (3, 3, 3, 3)):
        grid = list(product(*(range(n) for n in sides)))
        ys = {z: (19*i*i+11*i+2) % 97-48 for i, z in enumerate(grid)}
        fs = {z: (23*i**3+3*i+5) % 53-26 for i, z in enumerate(grid)}
        direct = sum(ys[z]*fs[z] for z in grid)
        via_prefix = 0
        for w in grid:
            prefix = sum(ys[z] for z in grid if all(i <= j for i, j in zip(z, w)))
            diff = sum((-1)**sum(e)*fs.get(tuple(i+j for i, j in zip(w, e)), 0)
                       for e in product(range(2), repeat=4))
            via_prefix += prefix*diff
        assert via_prefix == direct
        values.append(direct)
    return values


def collisions():
    alpha = Q(13, 15)
    assert alpha/2+(1-alpha)/12 == Q(4, 9)
    pair = 2*3*alpha
    assert 8-pair < 3 and pair-4 > 0
    return {'interpolation_weight': str(alpha), 'pair_power': str(pair),
            'singularity_upper_power': str(8-pair), 'contact_saving': str(pair-4)}


def pairings():
    def wick(n):
        return prod(range(1, 2*n, 2))

    tuples = 0
    for size in range(1, 6):
        for m in range(1, 7):
            total = 0
            for indices in product(range(size), repeat=m):
                # Distinct orthonormal tests pair only with themselves.
                total += prod(wick(count) for count in Counter(indices).values())
                tuples += 1
            assert total == prod(size+2*i for i in range(m))
    for m in range(25):
        assert wick(m)*2**m*factorial(m) == factorial(2*m)
    return tuples


def kernel_lower():
    # X=|x-y|^2 for independent uniform points of the unit four-cube.
    # The certificate 1/X >= 2P(X)-X P(X)^2 works for any polynomial P.
    coeffs = [Q(k, 100) for k in
              (2728, -23036, 89888, -191704, 243037, -190525,
               92951, -27396, 4454, -306)]
    count = 2*len(coeffs)
    single = [Q(2, (2*i+1)*(2*i+2)) for i in range(count)]
    moments = [Q(1)]+[Q(0)]*(count-1)
    for _ in range(4):
        moments = [sum(comb(i, j)*moments[j]*single[i-j] for j in range(i+1))
                   for i in range(count)]
    assert moments[:2] == [1, Q(2, 3)]
    lower = (2*sum(x*moments[i] for i, x in enumerate(coeffs))
             - sum(x*y*moments[i+j+1] for i, x in enumerate(coeffs)
                   for j, y in enumerate(coeffs)))
    assert lower > Q(13, 5)
    return {'polynomial_lower': str(lower), 'rounded_lower': '13/5'}


if __name__ == '__main__':
    print(json.dumps({'even_chord_identities': seam_chords(),
                      'four_dimensional_prefix_sums': prefix_sums(),
                      'collision_exponents': collisions(),
                      'orthogonal_pairing_tuples': pairings(),
                      'unit_cube_kernel': kernel_lower()}, sort_keys=True, indent=2))
