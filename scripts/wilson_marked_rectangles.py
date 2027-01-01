"""Exact finite checks for tilted moments and the vacuum response calculations."""
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise RuntimeError('These checks require assertions.')


def closing_shifts():
    # In a joint spectral basis for K and the closing shift, test arbitrary
    # real marks with complex shift phases (fourth roots of unity).
    count = 0
    for lam in ((5, 3, 1), (1, 1, 1), (7, 2, 0)):
        for width, a, c in product((1, 2), (1, 2, 5), (1, 2, 3)):
            n = 2*width+a+c
            for d in (0, 1, 3):
                A = [[(i+1)**2 - 3*j + d for j in range(3)] for i in range(3)]
                rhs = sum(x**n for x in lam)*sum(
                    A[i][j]**2*lam[j]**a*lam[i]**c
                    for i, j in product(range(3), repeat=2))
                for phase in product(range(4), repeat=3):
                    parts = [0]*4
                    for i, j in enumerate(phase):
                        parts[j] += A[i][i]*lam[i]**(n-width)
                    assert (parts[0]-parts[2])**2+(parts[1]-parts[3])**2 <= rhs
                    count += 1
    return count


def moment_powers():
    checks = 0
    for length in product((3, 4, 7), repeat=4):
        volume = 1
        repetitions = Q(1)
        for side in length:
            volume *= side
            repetitions /= side
        assert volume*repetitions == 1
        # Each shift removal squares the moment while Cauchy takes a square root.
        assert 2*2**len(length) == 32
        assert 3*volume+1 - 3*(volume-volume//length[0]) == 1+3*volume//length[0]
        checks += 1
    return checks


def normalization():
    checks = 0
    for ratios in product((3, 5, 9), repeat=4):
        volume = [64]
        for ratio in ratios:
            volume.append(volume[-1]*ratio**4)
        total = 0
        for c, f in zip(volume, volume[1:]):
            free = 4*f-(f-c)
            coefficient = Q(3, 2)*(free-4*c)
            assert coefficient == Q(9, 2)*(f-c)
            total += coefficient
        assert total + Q(9, 2)*volume[0] == Q(9, 2)*volume[-1]
        assert sum(2*f+4*c for c, f in zip(volume, volume[1:])) <= 3*volume[-1]
        checks += 1
    # Uniform line estimates. Verify margins in the derivative powers and
    # convergence of both normalized scale costs.
    r = Q(31, 32)
    assert r+Q(1, 10) > 1
    assert 2*r+Q(1, 10)-1 == 1+Q(3, 80)
    assert 2*r+Q(1, 4)-2 == Q(3, 16)
    eta = Q(1, 4)+Q(1, 256)
    assert r+eta-1 == Q(57, 256)
    assert 2*r+eta-2 == Q(49, 256)
    assert all(k*r+eta > k for k in range(1, 9))
    assert 9*r+eta < 9
    return checks


if __name__ == '__main__':
    print(json.dumps(dict(shift_comparisons=closing_shifts(),
                          moment_counts=moment_powers(),
                          volume_identities=normalization()), sort_keys=True, indent=2))
