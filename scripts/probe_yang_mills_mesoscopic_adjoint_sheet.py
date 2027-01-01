"""Finite checks for the conditioned Wilson sheet and its Dirichlet comparison."""

from itertools import product

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.special import ndtri
from scipy.stats import qmc


def grid_matrix(radius, length):
    sites = list(product(range(-radius + 1, radius), range(-radius + 1, radius), range(1, length)))
    index = {site: i for i, site in enumerate(sites)}
    rows, cols, values = [], [], []
    exterior = []
    for i, site in enumerate(sites):
        rows.append(i)
        cols.append(i)
        values.append(6)
        for axis, direction in product(range(3), (-1, 1)):
            neighbor = list(site)
            neighbor[axis] += direction
            neighbor = tuple(neighbor)
            if neighbor in index:
                rows.append(i)
                cols.append(index[neighbor])
                values.append(-1)
            else:
                exterior.append((i, neighbor))
    size = len(sites)
    matrix = coo_matrix((values, (rows, cols)), shape=(size, size)).tocsc()
    return sites, index, exterior, matrix


def harmonic(matrix, exterior, wall):
    rhs = np.zeros(matrix.shape[0])
    for i, point in exterior:
        rhs[i] += wall(*point)
    return spsolve(matrix, rhs)


def temporal_difference(index, t):
    vector = np.zeros(len(index))
    vector[index[0, 0, t]] = 1
    vector[index[0, 0, t + 1]] = -1
    return vector


def mode_green(kappa, s, t, length):
    a, b = sorted((s, t))
    return np.sinh(kappa * a) * np.sinh(kappa * (length - b)) / (
        np.sinh(kappa) * np.sinh(kappa * length)
    )


def check_grid(radius):
    length = 3 * radius
    sites, index, exterior, matrix = grid_matrix(radius, length)
    kappa = 2 * np.arcsinh(np.sqrt(2) * np.sin(np.pi / (4 * radius)))

    def profile(x, y):
        return np.cos(np.pi * x / (2 * radius)) * np.cos(np.pi * y / (2 * radius)) / radius

    mode = harmonic(matrix, exterior, lambda x, y, t: profile(x, y) if t == 0 else 0)
    expected = [
        profile(x, y) * np.sinh(kappa * (length - t)) / np.sinh(kappa * length)
        for x, y, t in sites
    ]
    np.testing.assert_allclose(mode, expected, atol=2e-13)
    affine = harmonic(matrix, exterior, lambda x, y, t: t / radius**2)
    source = temporal_difference(index, 1)
    target = temporal_difference(index, radius + 1)
    np.testing.assert_allclose((source @ affine) ** 2, radius**-4, atol=2e-13)
    green_vector = spsolve(matrix, source)
    direct = target @ green_vector
    spectral = 0.0
    for j, k in product(range(1, 2 * radius), repeat=2):
        spatial_value = np.sin(np.pi * j / 2) * np.sin(np.pi * k / 2) / radius
        eigenvalue = 4 * sum(np.sin(np.pi * i / (4 * radius)) ** 2 for i in (j, k))
        theta = 2 * np.arcsinh(np.sqrt(eigenvalue) / 2)
        for i, h in product(range(2), repeat=2):
            spectral += (-1) ** (i + h) * spatial_value**2 * mode_green(theta, 1+i, radius+1+h, length)
    np.testing.assert_allclose(direct, spectral, rtol=1e-11)
    assert 1 / 6 <= source @ green_vector <= 1
    print(f"R={radius}: Dirichlet mode, affine curvature and Green function agree on {len(sites)} sites.")


def qexp(x):
    radius = np.linalg.norm(x, axis=-1, keepdims=True)
    return np.concatenate((np.cos(radius), np.sinc(radius / np.pi) * x), axis=-1)


def qmul(q, r):
    scalar = q[..., :1] * r[..., :1] - (q[..., 1:] * r[..., 1:]).sum(axis=-1, keepdims=True)
    vector = q[..., :1] * r[..., 1:] + r[..., :1] * q[..., 1:] + np.cross(q[..., 1:], r[..., 1:])
    return np.concatenate((scalar, vector), axis=-1)


def compact_two_site_check():
    # Two adjacent retained parallel links have one common Wilson face,
    # and five faces apiece with a pinned link at the other endpoint.
    # Independently chosen noncommuting transverse transports enter all
    # eleven faces. Gaussian importance sampling uses exact Wilson weights.
    rng = np.random.default_rng(293)
    ends = [(0, 1)] + [(0, i) for i in range(2, 7)] + [(1, i) for i in range(7, 12)]
    left, right = rng.normal(scale=0.35, size=(2, 11, 3))
    pinned = rng.normal(scale=0.3, size=(10, 3))
    incidence = np.zeros((11, 2))
    shift = right - left
    for i, (x, y) in enumerate(ends):
        incidence[i, x] = 1
        if y < 2:
            incidence[i, y] = -1
        else:
            shift[i] -= pinned[y - 2]
    precision = incidence.T @ incidence
    covariance = np.linalg.inv(precision)
    mean = -covariance @ incidence.T @ shift
    normal = ndtri(qmc.Sobol(d=6, scramble=True, seed=311).random_base2(15)).reshape(-1, 2, 3)
    coordinates = np.linalg.cholesky(covariance) @ normal + mean
    bonds = incidence @ coordinates + shift
    gaussian_prices = (bonds**2).sum(axis=-1) / 2
    k01 = (incidence @ covariance @ incidence.T)[0, 1]
    m = incidence @ mean + shift
    wick = 1.5 * k01**2 + k01 * (m[0] @ m[1])

    def moments(prices, weights):
        weighted_means = np.average(prices[:, :2], weights=weights, axis=0)
        corr = np.average(np.prod(prices[:, :2] - weighted_means, axis=1), weights=weights)
        return np.append(weighted_means, corr)

    comparison = moments(gaussian_prices, None)
    assert abs(comparison[-1] - wick) < 0.003
    errors = []
    for beta in (32, 256, 2048):
        scale = np.sqrt(beta)
        samples = qexp(coordinates / scale)
        fixed = qexp(pinned / scale)
        left_q, right_q = qexp(left / scale), qexp(-right / scale)
        squared_chords = []
        for i, (x, y) in enumerate(ends):
            endpoint = samples[:, y] if y < 2 else fixed[y - 2]
            transport = qmul(qmul(left_q[i], endpoint), right_q[i])
            squared_chords.append(np.sum((samples[:, x] - transport)**2, axis=1))
        wilson = beta * np.stack(squared_chords, axis=1) / 2
        radii = np.linalg.norm(coordinates / scale, axis=-1)
        assert radii.max() < np.pi
        jacobian = 2 * np.log(np.sinc(radii / np.pi)).sum(axis=1)
        log_weights = (gaussian_prices - wilson).sum(axis=1) + jacobian
        weights = np.exp(log_weights - log_weights.max())
        adjoint_prices = np.minimum(wilson, 2 * beta - wilson)
        errors.append(np.max(abs(moments(adjoint_prices, weights) - comparison)))
    assert errors[-1] < 0.01 and errors[-1] < errors[1] < errors[0]
    print("Two-site compact Wilson integral, Gaussian mean/covariance discrepancies:",
          ", ".join(f"{x:.5f}" for x in errors))


if __name__ == "__main__":
    for width in (3, 5):
        check_grid(width)
    compact_two_site_check()
