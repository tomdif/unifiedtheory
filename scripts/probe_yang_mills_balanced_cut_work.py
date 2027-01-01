"""Finite tests of the binary cut construction and its static response."""

from functools import reduce

import numpy as np
from scipy.integrate import quad
from scipy.special import ive, logsumexp, poch, factorial


def tensor(factors):
    return reduce(np.kron, factors)


def trace_norm(matrix):
    return np.linalg.svd(matrix, compute_uv=False).sum()


def plaquette_transfer(beta, spatial, size):
    # Galerkin check on an open single spatial plaquette. The kinetic
    # eigenvalues are the fourth powers of the SU(2) character multipliers.
    theta = np.pi * np.arange(1, 257) / 257
    modes = np.arange(size + 10)
    sin_basis = np.sin((modes[:, None] + 1) * theta)
    w = (2 / 257) * (sin_basis[:size] * np.exp(spatial * np.cos(theta) / 2)) @ sin_basis.T
    kinetic = (ive(modes + 1, beta) / ive(1, beta)) ** 4
    transfer = (w * kinetic) @ w.T
    values, vectors = np.linalg.eigh(transfer)
    energy = -np.log(values[::-1] / values[-1])
    return energy, vectors[:, ::-1]


def balanced_probe(energy, period, source, n):
    q = np.exp(-period * energy - logsumexp(-period * energy))
    omega = np.diag(np.sqrt(q))
    assert abs(np.vdot(omega, source)) < 1e-12 and abs(np.linalg.norm(source) - 1) < 1e-12
    b = trace_norm(source.conj().T @ omega)
    tau = source.conj().T @ source
    weight = q ** -0.25
    collision = np.linalg.norm(weight[:, None] * (tau - np.diag(q)) * weight[None, :])
    sources = [tensor([source if i == j else omega for i in range(n)]) for j in range(n)]
    jn = sum(sources) / np.sqrt(n)
    qn = tensor([q] * n)
    en = energy.copy()
    for _ in range(1, n):
        en = (en[:, None] + energy).ravel()
    wn = np.diag(np.sqrt(qn))
    far = trace_norm(jn.conj().T @ jn - np.diag(qn))
    cross = trace_norm(jn.conj().T @ wn)
    assert far <= collision / np.sqrt(n) + (n - 1) * b**2 + 1e-10
    assert cross <= np.sqrt(n) * b + 1e-10
    x = np.concatenate((wn, jn), axis=1)
    u, _, vh = np.linalg.svd(x, full_matrices=False)
    v0, v1 = np.hsplit(u @ vh, 2)
    soft = v0 @ v1.conj().T + v1 @ v0.conj().T
    eig, axes = np.linalg.eigh(soft)
    binary = (axes * np.where(eig < 0, -1, 1)) @ axes.conj().T
    eps = trace_norm(x.conj().T @ x - np.diag(np.tile(qn, 2)))
    assert np.linalg.norm(binary @ wn - jn) <= 6 * np.sqrt(eps) + 1e-10
    assert np.linalg.norm(binary @ binary - np.eye(len(qn))) < 1e-10
    for s in (-1.1, 0.0, 2.7):
        diff = en[:, None] - en
        observed = np.sum(abs(jn) ** 2 * np.exp(1j * s * diff))
        reference = np.sum(abs(source) ** 2 * np.exp(1j * s * (energy[:, None] - energy)))
        np.testing.assert_allclose(observed, reference, atol=1e-11)
    return en, qn, binary, np.linalg.norm(binary @ wn - jn)


def check_measurement(en, q, binary, period):
    omega = en[:, None] - en
    mask = abs(omega) > 1e-12
    work = abs(binary) ** 2 * q
    plus = (np.eye(len(q)) + binary) / 2
    minus = np.eye(len(q)) - plus
    failed = 0.0
    for i, j in [(plus, minus), (minus, plus)]:
        failed += np.linalg.norm(j @ (np.exp(0.7j * en)[:, None] * i) * np.sqrt(q)) ** 2
    correlation = np.sum(work * np.cos(0.7 * omega))
    np.testing.assert_allclose(failed, (1 - correlation) / 2, atol=1e-12)

    t, gamma = 0.6, 0.9
    # Integrate one nonzero Cauchy frequency separately from the closed form.
    frequency = max(abs(omega[mask]).min(), 0.1)
    cosine_mean = quad(lambda s: 2*t / (np.pi*(t*t+s*s)), 0, np.inf,
                       weight="cos", wvar=frequency, epsabs=1e-10)[0]
    np.testing.assert_allclose(cosine_mean, np.exp(-t*frequency), atol=2e-9)
    filtered = -np.expm1(-abs(omega) / gamma) * binary
    g = np.zeros_like(omega)
    g[mask] = 2 * np.tanh(period * abs(omega[mask]) / 2) / abs(omega[mask])
    susceptibility = np.sum(g * abs(filtered)**2 * q)
    field = 0.0003

    def pressure(s):
        levels = np.linalg.eigvalsh(np.diag(en) - s * filtered)
        return logsumexp(-period * levels) / period

    curvature = (pressure(field) + pressure(-field) - 2 * pressure(0)) / field**2
    np.testing.assert_allclose(curvature, susceptibility, rtol=3e-5, atol=3e-7)
    return susceptibility


def check_synthetic_mixture():
    # A two-phase diagnostic with identical vacuum energy but different
    # normalized source weights. The one-copy right-density defect remains.
    energy = np.array([0.0, 0.0, 1.0, 1.7])
    source = np.zeros((4, 4))
    source[2, 0], source[3, 1] = np.sqrt(0.8), np.sqrt(0.2)
    q = np.exp(-24 * energy - logsumexp(-24 * energy))
    defects = []
    omega = np.diag(np.sqrt(q))
    for n in (1, 2, 3):
        terms = [tensor([source if i == j else omega for i in range(n)]) for j in range(n)]
        jn = sum(terms) / np.sqrt(n)
        defects.append(trace_norm(jn.T @ jn - np.diag(tensor([q] * n))))
        balanced_probe(energy, 24, source, n)
    assert defects[-1] < defects[0] and defects[0] > 0.5
    print("Two-phase right-density defects for 1, 2, 3 copies:", [round(x, 5) for x in defects])


def check_gaussian_wall():
    # For three independent colors, covariance of centered squared norms
    # is exactly 6 r^2. A bounded radial readout exp(-|z|^2/2) has covariance
    # (4-r^2)^(-3/2)-1/8, so it also sees no term linear in r.
    for r in (0.03, 0.25, 0.7, 0.99):
        variance = 3**-1.5 - 1/8
        covariance = (4-r*r)**-1.5 - 1/8
        assert 0 < covariance <= r*r * variance + 1e-14
    print("Bounded rotationally invariant Gaussian wall test obeys the squared correlation bound.")


def check_smeared_work():
    # Gaussian spatial profiles give an explicit radial energy density
    # 2u^3 exp(-u^2) for the continuum Maxwell comparison.
    variance = 3**-1.5 - 1/8
    orders = np.arange(1, 19)
    weights = poch(1.5, orders) / (8 * variance * 4.0**orders * factorial(orders))
    np.testing.assert_allclose(weights.sum(), 1.0, atol=2e-10, rtol=0)
    for s in (0.0, 0.5, 2.0, 5.0):
        r = quad(lambda u: 2*u**3*np.exp(-u*u-s*u), 0, np.inf)[0]
        direct = ((4-r*r)**-1.5-1/8) / variance
        np.testing.assert_allclose(np.dot(weights, r**(2*orders)), direct, atol=2e-10)

    # At scale x, integrate the two-particle probability on a unit
    # simplex after rescaling, keeping the x^8 coefficient visible.
    x = 0.01
    def integrand(u):
        return u**3 * quad(lambda v: v**3*np.exp(-x*x*(u*u+v*v)), 0, 1-u)[0]
    coefficient = 4 * quad(integrand, 0, 1)[0]
    np.testing.assert_allclose(coefficient, 1/280, rtol=x*x)
    print("Smeared Gaussian flux test reproduces the positive convolution weights and eighth-power tail.")


def check_physical_buffer():
    # Integrate the continuum comparison after the e^(-m t) factor
    # has been removed, so that the large-time ratio is well resolved.
    def scaled_covariance(mass, time):
        def radial(p):
            energy = np.hypot(p, mass)
            return p**4 / energy * np.exp(-time * (energy-mass))
        return quad(radial, 0, np.inf, epsabs=1e-14)[0] / (6*np.pi**2)

    for time in (0.75, 2.0, 10.0):
        np.testing.assert_allclose(scaled_covariance(0, time), 1/(np.pi**2*time**4))
    for mass in (0, 1):
        def two_particle_effective_mass(time):
            return 2*mass + 2*np.log(scaled_covariance(mass, time) /
                                     scaled_covariance(mass, time+1))
        assert 2*mass < two_particle_effective_mass(200) < 2*mass+0.05
        assert two_particle_effective_mass(200) < two_particle_effective_mass(20)
    print("Positive-time comparison resolves thresholds 0 and 2 from the two-particle heat ratios.")


if __name__ == "__main__":
    levels, vectors = plaquette_transfer(4.0, 0.8, 4)
    # A real plaquette multiplication projected into this character space,
    # followed by heat buffering and a time difference in the transfer basis.
    character = np.eye(4, k=1) + np.eye(4, k=-1)
    magnetic = vectors.T @ character @ vectors
    seed = (np.exp(-0.4*levels)[:, None] * magnetic) * np.exp(-2.2*levels)
    j = -np.expm1(-0.2*(levels[:, None]-levels)) * seed
    j /= np.linalg.norm(j)
    energy, prob, readout, error = balanced_probe(levels, 7.0, j, 2)
    chi = check_measurement(energy, prob, readout, 7.0)
    print(f"Wilson plaquette Galerkin test: preparation error {error:.6f}, susceptibility {chi:.6f}.")
    check_synthetic_mixture()
    check_gaussian_wall()
    check_smeared_work()
    check_physical_buffer()
