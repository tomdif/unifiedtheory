"""Full periodic Hodge trace for a warped flat four-torus and a scaled two-form norm."""
from itertools import combinations, combinations_with_replacement

import numpy as np

from tensor_hodge_vacuum_curvature import mass_filter


def warped_spectrum(n, distortion, orientation=1):
    spacing = 2*np.pi/n
    jacobian = 1 + distortion*np.cos(spacing*np.arange(n))
    shift = np.roll(np.eye(n), -orientation, axis=0)
    derivative = orientation*(shift - np.eye(n))/spacing
    weighted = derivative/np.sqrt(jacobian[:, None]*jacobian[None, :])
    return np.linalg.svd(weighted, compute_uv=False)**2


def transverse_spectrum(n):
    labels = np.array(list(combinations_with_replacement(range(n//2+1), 3)))
    a, b, c = labels.T
    permutations = np.where(a == c, 1, np.where((a == b) | (b == c), 3, 6))
    signs = np.prod(np.where((labels == 0) | (2*labels == n), 1, 2), axis=1)
    weights = permutations*signs
    assert weights.sum() == n**3
    eigen = np.sum((n/np.pi*np.sin(np.pi*labels/n))**2, axis=1)
    return eigen, weights


def signed_trace(plane, axial, mass, two_form_factor):
    transverse, multiplicities = plane
    value = 0.
    for first in np.array_split(axial, max(len(axial)//4, 1)):
        eigen = first[:, None] + transverse
        original = mass_filter(eigen, mass)[0]
        scaled = mass_filter(two_form_factor*eigen, mass)[0]
        value += np.sum((scaled - original)*multiplicities)
    return 3*value


def continuum_trace(mass, two_form_factor, max_norm_squared):
    # Jacobi's four-square formula counts signed ordered Fourier vectors.
    counts = np.zeros(max_norm_squared+1, dtype=np.int64)
    for divisor in range(1, max_norm_squared+1):
        if divisor % 4:
            counts[divisor::divisor] += 8*divisor
    eigen = np.arange(1, max_norm_squared+1)
    trace = 3*np.dot(counts[1:], mass_filter(two_form_factor*eigen, mass)[0]
                     - mass_filter(eigen, mass)[0])
    # For t>1, 0 <= f(lambda)-f(t lambda) <= (3/8) M^6 lambda^(-5/2).
    # Sum_{m>K} r4(m)m^(-5/2) <= 16 sqrt(2) zeta(2)/sqrt(K)
    #   + (16/3) zeta(3/2) K^(-3/2) <= 52/sqrt(K).
    tail = 3*3/8*mass**6*52/np.sqrt(max_norm_squared)
    return trace, tail


def direct_matrix_check(mass, t, distortion):
    # Use a rectangular grid to independently check the spectral reduction.
    sizes = (5, 2, 2, 2)
    sites = int(np.prod(sizes))
    jacobian = np.repeat(1 + distortion*np.cos(2*np.pi*np.arange(sizes[0])/sizes[0]),
                         sites//sizes[0])
    differences = []
    for axis, n in enumerate(sizes):
        factors = [np.eye(size) for size in sizes]
        factors[axis] = (np.roll(np.eye(n), -1, axis=0)-np.eye(n))*n/(2*np.pi)
        matrix = factors[0]
        for factor in factors[1:]:
            matrix = np.kron(matrix, factor)
        differences.append(matrix)
    pairs = list(combinations(range(4), 2))
    d0 = np.vstack(differences)
    d1 = np.zeros((len(pairs)*sites, 4*sites))
    for row, (i, j) in enumerate(pairs):
        block = d1[sites*row:sites*(row+1)]
        block[:, sites*i:sites*(i+1)] = -differences[j]
        block[:, sites*j:sites*(j+1)] = differences[i]
    g1 = np.concatenate([1/jacobian, jacobian, jacobian, jacobian])
    g2 = t*np.concatenate([1/jacobian if 0 in pair else jacobian for pair in pairs])
    d0 = np.sqrt(g1[:, None]/jacobian[None, :])*d0
    d1 = np.sqrt(g2[:, None]/g1[None, :])*d1
    scalar = np.linalg.eigvalsh(d0.T@d0)
    vector = np.linalg.eigvalsh(d0@d0.T + d1.T@d1)
    actual = mass_filter(vector, mass)[0].sum() - 4*mass_filter(scalar, mass)[0].sum()
    axes = [warped_spectrum(sizes[0], distortion)]
    axes.extend((n/np.pi*np.sin(np.pi*np.arange(n)/n))**2 for n in sizes[1:])
    eigen = sum(np.ix_(*axes)).ravel()
    expected = 3*(mass_filter(t*eigen, mass)[0] - mass_filter(eigen, mass)[0]).sum()
    np.testing.assert_allclose(actual, expected, atol=1e-12, rtol=0)
    print(f"Direct cochain matrix trace error {abs(actual-expected):.2g}")


def main():
    mass, t, distortion, step = .65, 1.45, .4, .008
    direct_matrix_check(mass, t, distortion)
    reference, tail = continuum_trace(mass, t, 100000)
    print(f"Continuum trace in [{reference-tail:.8f}, {reference:.8f}]")
    errors = []
    for n in (8, 16, 32, 64):
        plane = transverse_spectrum(n)
        def energy(warp):
            return signed_trace(plane, warped_spectrum(n, warp), mass, t)
        np.testing.assert_allclose(warped_spectrum(n, distortion),
                                   warped_spectrum(n, distortion, -1), atol=1e-12)
        minus, center, plus = [energy(distortion+shift) for shift in (-step, 0., step)]
        slope = (plus-minus)/(2*step)
        curvature = (plus-2*center+minus)/step**2
        warp_error = center-energy(0.)
        errors.append(np.abs([warp_error, slope, curvature]))
        print(f"N={n:2d} trace={center:+.8f}  warp error={warp_error:+.8f}  "
              f"dB={slope:+.8f}  d2B={curvature:+.8f}")
    assert np.all(errors[-1] < .2*errors[0])
    assert abs(center-reference) < .10*abs(reference)


if __name__ == "__main__":
    main()
