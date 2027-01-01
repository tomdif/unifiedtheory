"""Compare fixed-Hilbert-space singlet-bond modular response with physical energy."""

import numpy as np


def entropy(state):
    values = np.linalg.eigvalsh(state)
    values = values[values > 1e-14]
    return -np.dot(values, np.log(values))


def region_state(bond, singlet, size):
    # The central perturbed bond is entirely inside both nested regions.
    # The smaller region cuts the second bond. The larger includes it.
    if size == 3:
        return np.kron(bond, np.eye(2)/2)
    return np.kron(bond, singlet)


def verify_modular_readings():
    s = np.array([0, 1, -1, 0])/np.sqrt(2)
    phase_flip = np.kron(np.diag([1., -1.]), np.eye(2))
    singlet = np.outer(s, s)
    triplet = phase_flip @ singlet @ phase_flip
    gap = 2.
    energy = gap*(np.eye(4)-singlet)
    for p in np.logspace(-7, -2, 6):
        changed = (1-p)*singlet+p*triplet
        assert abs(np.trace(energy @ (changed-singlet))-p*gap) < 1e-14
        assert abs(np.trace((np.eye(4)-singlet) @ changed)-p) < 1e-14
        expected = -p*np.log(p)-(1-p)*np.log1p(-p)
        for size in (3, 4):
            baseline = region_state(singlet, singlet, size)
            perturbed = region_state(changed, singlet, size)
            np.testing.assert_allclose(entropy(perturbed)-entropy(baseline), expected,
                                       atol=3e-14)
    r = .06
    reference = (1-3*r)*singlet+r*(np.eye(4)-singlet)
    population_derivative = triplet-singlet
    dp = 1e-6
    predicted = np.log((1-3*r)/r)/gap
    ratios = []
    for size in (3, 4):
        plus = region_state(reference+dp*population_derivative, reference, size)
        minus = region_state(reference-dp*population_derivative, reference, size)
        ratio = (entropy(plus)-entropy(minus))/(2*dp*gap)
        np.testing.assert_allclose(ratio, predicted, rtol=2e-9)
        ratios.append(ratio)
    return ratios


if __name__ == '__main__':
    first, second = verify_modular_readings()
    print(f'faithful dimer entropy/energy response in nested regions: {first:.9f}, '
          f'{second:.9f}; central conformal weights for radii 1 and 2: '
          f'{np.pi:.9f}, {2*np.pi:.9f}')
