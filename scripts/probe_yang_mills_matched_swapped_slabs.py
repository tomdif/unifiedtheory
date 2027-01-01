"""Finite tests of MatchedAndSwappedWilsonSlabs and the dyadic crossing bound."""

from itertools import product

import numpy as np
from scipy.special import ive


def check_two_cuts():
    rng = np.random.default_rng(42611)
    count = 0
    for size in (2, 4, 8):
        for _ in range(4):
            factor = rng.uniform(0.02, 1.1, (size, size))
            transfer = factor @ factor.T + rng.uniform(0.05, 1.2)*np.eye(size)
            transfer /= np.linalg.eigvalsh(transfer)[-1]
            for d, n in ((1, 7), (2, 9), (3, 6)):
                a, c = (np.linalg.matrix_power(transfer, j) for j in (d, n-d))
                z = np.sum(a*c)
                law = a*c/z
                matched = np.einsum("ij,kl->ijkl", law, law)
                swapped = matched.transpose(0, 3, 2, 1)
                affinity = np.sqrt(matched*swapped).sum()
                amplitude = np.sqrt(a*c)
                np.testing.assert_allclose(affinity, np.trace(np.linalg.matrix_power(amplitude, 4))/z**2)
                assert affinity + 1e-12 >= (z / (np.trace(a)*np.trace(c)))**2
                assert np.log(np.trace(a)) + 1e-12 >= (n-d)/(2*n)*np.log(1/affinity)
                count += 1
    print(f"Thermal two-cut affinity and heat trace bounds passed {count} positive-matrix cases.")


def check_mask_and_slabs():
    size = 8
    anchors = ((0, 0, 0), (0, 1, 0), (1, 0, 1))
    orientations = ((0, 1), (1, 2), (2, 0))

    def edges(x, i, j):
        def shifted(direction):
            result = list(x)
            result[direction] = (result[direction]+1) % size
            return tuple(result)
        return {(x, i), (x, j), (shifted(j), i), (shifted(i), j)}

    selected = set()
    singleton_squares = set()
    for x in product(range(size), repeat=3):
        parity = tuple(v % 2 for v in x)
        for anchor, (i, j) in zip(anchors, orientations):
            if parity == anchor:
                selected.update(edges(x, i, j))
        if parity == (0, 0, 1):
            square = edges(x, 0, 1)
            assert square.isdisjoint(singleton_squares)
            singleton_squares.update(square)
    assert len(singleton_squares) == 4*size**3//8
    assert selected.isdisjoint(singleton_squares)
    for beta in (16, 64, 256):
        rho = ive(2, beta)/ive(1, beta)
        assert abs(-beta*np.log(rho)-1.5) < 1.0/beta
    print(f"All {size**3//8} disjoint test squares use singleton edges of the diluted Wilson mask.")


def check_maxwell_readout():
    grid = 48
    momentum = 2*np.pi*(np.arange(grid)+0.5)/grid
    dx, dy, dz = np.ix_(2-2*np.cos(momentum), 2-2*np.cos(momentum), 2-2*np.cos(momentum))
    w = dx+dy+dz
    root = np.sqrt(w*(w+4))
    symbol = (dx+dy)/root
    ratio = 2/(2+w+root)
    u = symbol.mean()
    values = []
    for d in (1, 2, 4, 8):
        k = np.mean(symbol*ratio**d)
        # Stable positive difference of the two Gaussian determinants.
        delta = (1+u)**(-3)*np.expm1(-1.5*np.log1p(-(k/(1+u))**2))
        assert k > 0 and delta > 0
        values.append(delta)
    assert all(a > b for a, b in zip(values, values[1:]))
    print(f"Gaussian-limit plaquette test covariances for 1, 2, 4, 8 ticks: {values}.")


def check_gaussian_spectator():
    # On a fixed spatial grid, integrate the temporal momentum exactly.
    momentum = 2*np.pi*(np.arange(32)+0.5)/32
    dx, dy, dz = np.ix_(2-2*np.cos(momentum), 2-2*np.cos(momentum), 2-2*np.cos(momentum))
    spatial = dx+dy+dz

    def covariance(mass, d):
        symbol = spatial + mass**2
        root = np.sqrt(symbol*(symbol+4))
        return np.mean((dx+dy)/root * (2/(2+symbol+root))**d)

    for beta in (8, 16, 32, 64):
        mass = 1/beta
        gap = 2*np.arcsinh(mass/2)
        assert 0.99 < beta*gap < 1
        for d in (0, 1, 3):
            assert abs(covariance(0, d) - covariance(mass, d)) < mass**2
        n = int(beta**2)
        ratios = np.exp(-n*2*np.arcsinh(np.sqrt(spatial+mass**2)/2))
        trace = -np.log1p(-ratios).sum()
        assert 0 < trace <= 2*spatial.size*np.exp(-n*gap)
    print("Massive Gaussian spectator preserves local curl covariance to O(beta^-2) "
          "and its thermal trace decays on the fast time scale.")


def check_dyadic_crossing():
    for mass in (1e-7, 0.01, 0.2):
        for multiplicity in (1, 8, 10**8):
            def excited(j):
                return multiplicity * np.exp(-mass*j)

            def curvature(j):
                return np.expm1(np.log1p(excited(j)) + np.log1p(excited(3*j))
                                - 2*np.log1p(excited(2*j)))
            j = 1
            while excited(2*j) >= 0.1:
                j *= 2
            assert excited(j) >= 0.1 and curvature(j) > 1/32
            j *= 2
            assert 0.7*excited(j) <= curvature(j) <= 2.1*excited(j)
    print("Dyadic crossing detected excitations including multiplicity 100 million.")


if __name__ == "__main__":
    check_two_cuts()
    check_mask_and_slabs()
    check_maxwell_readout()
    check_gaussian_spectator()
    check_dyadic_crossing()
