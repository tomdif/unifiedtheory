"""Finite checks for the Wilson horizontal transport and Hessian arguments."""

from itertools import combinations, product

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import brentq
from scipy.special import ive
from scipy.spatial.transform import Rotation


def spatial_operators(n, rotations):
    sites = list(product(range(n), repeat=3))
    index = {site: k for k, site in enumerate(sites)}
    size = 3*n**3
    shifts = [np.zeros((size, size)) for _ in range(3)]
    for i in range(3):
        for x, site in enumerate(sites):
            target = list(site)
            target[i] = (target[i]+1) % n
            y = index[tuple(target)]
            shifts[i][3*x:3*x+3, 3*y:3*y+3] = rotations[i, x]
    derivatives = [np.eye(size) - shift for shift in shifts]
    gradient = np.vstack(derivatives)
    curl = np.zeros((3*size, 3*size))
    for row, (i, j) in enumerate(combinations(range(3), 2)):
        curl[row*size:(row+1)*size, i*size:(i+1)*size] = derivatives[j]
        curl[row*size:(row+1)*size, j*size:(j+1)*size] = -derivatives[i]
    return derivatives, gradient, curl


def check_covariant_completion():
    rng = np.random.default_rng(19068)
    n = 3
    count = n**3
    size = 3*count
    for amplitude in (0, 0.15):
        rotations = Rotation.from_rotvec(amplitude*rng.normal(size=(3*count, 3)))
        derivatives, gradient, curl = spatial_operators(n, rotations.as_matrix().reshape(3, count, 3, 3))
        laplacian = gradient.T @ gradient
        remainder = curl.T @ curl + gradient @ gradient.T - np.kron(np.eye(3), laplacian)
        for i, d_i in enumerate(derivatives):
            for j, d_j in enumerate(derivatives):
                block = remainder[i*size:(i+1)*size, j*size:(j+1)*size]
                np.testing.assert_allclose(block, d_i @ d_j.T - d_j.T @ d_i, atol=2e-13)
        for row, (i, j) in enumerate(combinations(range(3), 2)):
            np.testing.assert_allclose((curl @ gradient)[row*size:(row+1)*size],
                                       derivatives[j] @ derivatives[i]-derivatives[i] @ derivatives[j],
                                       atol=2e-13)
        if amplitude == 0:
            levels = np.linalg.eigvalsh(curl.T @ curl)
            scalar_levels = [sum(2-2*np.cos(2*np.pi*np.array(k)/n))
                             for k in product(range(n), repeat=3)]
            expected = np.r_[np.zeros(3*count), np.repeat(scalar_levels, 6)]
            np.testing.assert_allclose(levels, np.sort(expected), atol=2e-12)
    print("Covariant curl commutators and the complete flat transverse spectrum agree.")


def check_negative_star():
    n = 6
    edge = np.zeros((3, n, n, n))
    edge[0, 2, 2, 2] = 1
    planes = list(combinations(range(3), 2))

    def diff(a, axis):
        return np.roll(a, -1, axis=axis)-a

    def curl(a):
        return np.array([diff(a[j], i)-diff(a[i], j) for i, j in planes])

    faces = curl(edge)
    tangent = np.zeros_like(edge)
    for f, (i, j) in zip(faces, planes):
        tangent[j] += np.roll(f, 1, axis=i) - f
        tangent[i] -= np.roll(f, 1, axis=j) - f
    np.testing.assert_equal(np.sum(tangent**2), 28)
    dc = curl(tangent)
    assert np.count_nonzero(abs(dc) == 7) == 4
    assert np.count_nonzero(abs(dc) == 1) == 20
    for cosine in (-0.25, -2/9):
        theta = np.arccos(cosine)
        hessian = (np.cos(theta*faces)*dc**2).sum() + 2*(np.cos(theta*edge)*tangent**2).sum()
        expected = (228*cosine+44)/28
        np.testing.assert_allclose(hessian/28, expected)
        assert expected < -0.23
    print("One-star singlet gradient has the predicted negative full spacetime Hessian.")


def check_nonlinear_plaquette():
    rng = np.random.default_rng(31311)

    def multiply(a, b):
        return np.r_[a[0]*b[0] - a[1:] @ b[1:],
                     a[0]*b[1:] + b[0]*a[1:] + np.cross(a[1:], b[1:])]

    def adjoint(q, v):
        return v + 2*np.cross(q[1:], np.cross(q[1:], v) + q[0]*v)

    def expq(v):
        angle = np.linalg.norm(v)
        return np.r_[np.cos(angle), np.sinc(angle/np.pi)*v]

    for _ in range(16):
        links = [expq(v) for v in rng.normal(size=(4, 3))]
        variations = rng.normal(size=(4, 3))
        orientation = (1, 1, -1, -1)
        def evaluate(step):
            p = np.array([1., 0., 0., 0.])
            for q, v, sign in zip(links, variations, orientation):
                varied = multiply(expq(step*v), q)
                p = multiply(p, varied * [1, sign, sign, sign])
            return 1-p[0]

        p = np.array([1., 0., 0., 0.])
        terms = []
        for q, v, sign in zip(links, variations, orientation):
            if sign == 1:
                terms.append(adjoint(p, v))
                p = multiply(p, q)
            else:
                p = multiply(p, q*[1, -1, -1, -1])
                terms.append(-adjoint(p, v))
        commutators = sum(np.cross(terms[i], terms[j]) for i, j in combinations(range(4), 2))
        analytic = p[0]*np.linalg.norm(np.sum(terms, axis=0))**2 + 2*p[1:] @ commutators
        h = 1e-3
        finite = (-evaluate(2*h)+16*evaluate(h)-30*evaluate(0)+16*evaluate(-h)-evaluate(-2*h))/(12*h**2)
        np.testing.assert_allclose(finite, analytic, atol=1e-7)
    print("Sixteen noncommuting plaquettes reproduce the signed commutator term in the price Hessian.")


def check_site_rotations():
    # At beta=0 each site has an independent Haar temporal rotation.
    # Its adjoint second moment gives the exact expectation of T* P T.
    rng = np.random.default_rng(1526)
    n = 3
    sites = n**3
    rotations = Rotation.random(3*sites, random_state=rng).as_matrix().reshape(3, sites, 3, 3)
    _, gradient, _ = spatial_operators(n, rotations)
    horizontal = null_space(gradient.T)
    projector = horizontal @ horizontal.T
    largest = 0.0
    for site in range(sites):
        block = np.empty((3, 3))
        for i, j in product(range(3), repeat=2):
            start, stop = 3*(i*sites+site), 3*(j*sites+site)
            block[i, j] = np.trace(projector[start:start+3, stop:stop+3])/3
        largest = max(largest, np.linalg.eigvalsh(block)[-1])
    assert largest <= 1-1/12 + 1e-12
    print(f"Exact Haar-averaged squared horizontal norm is bounded by {largest:.6f} on this cut.")


def check_transfer_derivative():
    # Fourier quadrature on a circle isolates the force term from (3).
    n = 128
    x = np.arange(n)*2*np.pi/n
    def derivative(v):
        return np.fft.ifft(1j*np.fft.fftfreq(n, d=1/n)*np.fft.fft(v)).real
    w = np.exp(0.23*np.cos(2*x)+0.14*np.sin(x))
    convolution = np.exp(2.0*np.cos(x[:, None]-x[None, :]))/n
    transfer = w[:, None]*convolution*w[None, :]
    levels, basis = np.linalg.eigh(transfer)
    h = basis[:, -1]
    if h.mean() < 0:
        h = -h
    markov = transfer*h[None, :]/(levels[-1]*h[:, None])
    f = np.cos(3*x) + 0.3*np.sin(x)
    drift = derivative(np.log(w*h))
    first = markov @ derivative(f)
    covariance = markov @ (f*drift) - (markov @ f)*(markov @ drift)
    np.testing.assert_allclose(derivative(markov @ f), first+covariance, atol=2e-12)
    np.testing.assert_allclose(drift, 2*derivative(np.log(w))+markov @ drift, atol=2e-12)
    assert np.linalg.norm(covariance) > 0.1
    print("Ground-state transfer differentiation and the drift recurrence retain the force covariance.")


def check_initial_wall_predictor():
    variances = (0.26, 0.83)
    v = 1.7
    for vs in variances:
        det_moment = lambda cov, precisions: np.linalg.det(
            np.eye(len(precisions)) + cov @ np.diag(precisions))**(-1.5)
        factor = (v/(2*v-vs))**1.5
        two_slices = np.array([[v, vs], [vs, v]])
        one_slice_and_predictor = np.array([[v, vs], [vs, vs]])
        norm = det_moment(two_slices, [1/v, 1/v])
        mixed = factor*det_moment(one_slice_and_predictor, [1/v, 1/(2*v-vs)])
        predictor_norm = factor**2*(1+2*vs/(2*v-vs))**(-1.5)
        np.testing.assert_allclose([mixed, predictor_norm], norm, atol=1e-14)
    print("The initial-wall Poisson predictor reproduces all three limiting radial moments.")


def check_magnetic_tuning():
    # Two disjoint SU(2) squares in the product character basis. This smaller
    # Galerkin check probes the crossing; the analytical barrier uses 12 squares.
    beta, target = 8.0, 0.85
    crossings = []
    for size, nodes in ((8, 32), (12, 40)):
        labels = np.arange(size)
        theta = np.pi*np.arange(1, nodes+1)/(nodes+1)
        transform = np.sqrt(2/(nodes+1))*np.sin(np.outer(theta, labels+1))
        rho = ive(labels+1, beta)/ive(1, beta)
        basis = np.kron(transform, transform)*np.kron(rho**2, rho**2)
        price = 1-((np.cos(theta)[:, None]+np.cos(theta)[None, :])/2).ravel()**2
        odd = ((labels[:, None]+labels[None, :]) % 2).ravel() == 1

        def ratio(coupling):
            matrix = basis.T @ (np.exp(-beta*coupling*price)[:, None]*basis)
            top_odd = np.linalg.eigvalsh(matrix[np.ix_(odd, odd)])[-1]
            top_even = np.linalg.eigvalsh(matrix[np.ix_(~odd, ~odd)])[-1]
            return top_odd/top_even

        np.testing.assert_allclose(ratio(0), rho[1]**4)
        assert ratio(1) > 0.98
        root = brentq(lambda b: ratio(b)-target, 0, 1)
        np.testing.assert_allclose(ratio(root), target, atol=1e-11)
        crossings.append(root)
    np.testing.assert_allclose(*crossings, rtol=1e-6)
    print(f"Two-square SU(2) comparison crosses eigenratio {target} at "
          f"magnetic coupling {crossings[-1]:.7f} in both character truncations.")


def check_plaquette_odd_weight():
    # One square permits finer character resolution of the two well profiles.
    # Use the fixed measured multiplication cos(theta), not an eigenstate map.
    overlaps = []
    for beta in (4, 8, 16, 32, 64):
        size, nodes = 48, 128
        labels = np.arange(size)
        theta = np.pi*np.arange(1, nodes+1)/(nodes+1)
        z = np.cos(theta)
        transform = np.sqrt(2/(nodes+1))*np.sin(np.outer(theta, labels+1))
        rho = ive(labels+1, beta)/ive(1, beta)
        magnetic = np.exp(-beta*(1-z*z))
        root_factor = magnetic[:, None] * transform * rho**2
        matrix = root_factor.T @ root_factor
        states = []
        for parity in (0, 1):
            indices = labels % 2 == parity
            levels, vectors = np.linalg.eigh(matrix[np.ix_(indices, indices)])
            states.append(root_factor[:, indices] @ vectors[:, -1] / np.sqrt(levels[-1]))
        measured = z*states[0]
        overlaps.append((states[1] @ measured)**2 / (measured @ measured))
    # The large-beta limit is a weight of one; no monotonicity is
    # asserted at finite beta, where a near-uniform vacuum also has
    # strong overlap with the first odd character.
    assert 0 <= 1-overlaps[-1] < (1-overlaps[-2])/2
    assert overlaps[-1] > 0.9999
    print(f"Fixed plaquette trace picks out the odd well state; squared spectral weights {overlaps}.")


if __name__ == "__main__":
    check_covariant_completion()
    check_negative_star()
    check_nonlinear_plaquette()
    check_site_rotations()
    check_transfer_derivative()
    check_initial_wall_predictor()
    check_magnetic_tuning()
    check_plaquette_odd_weight()
