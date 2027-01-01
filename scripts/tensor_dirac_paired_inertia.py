"""Finite-frequency response of the statically cancelling Dirac–oscillator pair."""

import numpy as np
import scipy.linalg as la

from tensor_dirac_squared_oscillators import realify


def independent_transitions(hamiltonian, vertex, frequency):
    levels, modes = la.eigh(hamiltonian)
    matrix = modes.conj().T @ vertex @ modes
    occ = levels < 0
    fermion_gaps = levels[None, ~occ] - levels[occ, None]
    weights = 2 * abs(matrix[np.ix_(occ, ~occ)])**2  # two independent filled seas
    fermion = np.sum(2 * weights / (fermion_gaps * (fermion_gaps**2 + frequency**2)))

    h, v = realify(hamiltonian), realify(vertex)
    rates_squared, rotations = la.eigh(h @ h)
    rates = np.sqrt(rates_squared)
    dk = rotations.T @ (v @ h + h @ v) @ rotations
    # Enumerate the distinct normalized two-boson states in real oscillator coordinates.
    boson = 0.
    for i, ri in enumerate(rates):
        for j in range(i, len(rates)):
            rj = rates[j]
            amplitude = dk[i, j] / (2 * np.sqrt(ri * rj * (1 + (i == j))))
            gap = ri + rj
            boson += 2 * amplitude**2 / (gap * (gap**2 + frequency**2))

    r = abs(levels)
    sums = r[:, None] + r[None, :]
    predicted = np.sum(abs(matrix)**2 * sums / (2 * r[:, None] * r[None, :]
                                                 * (sums**2 + frequency**2)))
    np.testing.assert_allclose(fermion + boson, predicted, atol=1e-12, rtol=2e-13)
    return fermion, boson, predicted


def matrix_check():
    rng = np.random.default_rng(7241)

    def random_matrix():
        return rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))

    levels = np.array([-3., -1.5, -0.5, 0.75, 1.25, 3.])
    basis, _ = la.qr(random_matrix())
    h = (basis * levels) @ basis.conj().T
    v = random_matrix()
    v = (v + v.conj().T) / 2
    v -= np.trace(v) / 6 * np.eye(6)
    assert la.norm(h @ v - v @ h) > 1
    for frequency in (0., 0.5, 3.):
        results = independent_transitions(h, v, frequency)
        print(f"ν={frequency:.1f}  two seas {results[0]:.9f}, oscillators {results[1]:.9f}, "
              f"combined {results[2]:.9f}")
    for step in (-0.2, 0., 0.2):
        d = h + step * v
        e = la.eigvalsh(d)
        two_seas = 2 * e[e < 0].sum()
        boson = np.sqrt(la.eigvalsh(realify(d) @ realify(d))).sum() / 2
        np.testing.assert_allclose(two_seas + boson, 0., atol=3e-13)


def native_inertia(am):
    # Reflect the BZ about every sine extremum. Integrate a doubler octant
    # with logarithmic panels at the massive node. Report I/m² in each case.
    edges = [0., am / 2]
    while edges[-1] < np.pi / 2:
        edges.append(min(2 * edges[-1], np.pi / 2))
    node, weights = np.polynomial.legendre.leggauss(10)
    quadrature = [((lo + hi + (hi - lo) * node) / 2, (hi - lo) * weights / np.pi)
                  for lo, hi in zip(edges, edges[1:])]
    theta, w = (np.concatenate(v) for v in zip(*quadrature))
    s2 = np.sin(theta)**2
    xy = s2[:, None] + s2[None, :]
    wxy = w[:, None] * w[None, :]
    result = np.zeros(3)
    for sz, wz in zip(s2, w):
        p2 = xy + sz
        r2 = p2 + am**2
        denominator = r2**2.5
        fermion = p2 / denominator
        boson = am**2 / denominator
        # Third output is (a² I) for the lapse-linear alternate oscillator plus the seas.
        lapse_linear = p2 / r2**1.5
        result += wz * np.sum(wxy * np.array([fermion, boson, lapse_linear]), axis=(1, 2))
    return result


def native_check():
    target_boson = 4 / (3 * np.pi**2)
    target_log = 4 / np.pi**2
    previous = None
    for am in (0.08, 0.04, 0.02, 0.01, 0.005, 0.0025, 0.00125, 0.000625):
        fermion, boson, lapse_linear = native_inertia(am)
        total = fermion + boson
        slope = np.nan if previous is None else (total - previous) / np.log(2)
        print(f"am={am:g}  I_2F/m²={fermion:.8f}, I_B/m²={boson:.8f}, "
              f"log slope={slope:.8f}, lapse-linear a²I={lapse_linear:.8f}")
        previous = total
    np.testing.assert_allclose(boson, target_boson, atol=2e-6)
    np.testing.assert_allclose(slope, target_log, atol=5e-6)
    assert lapse_linear > 0.5


if __name__ == '__main__':
    matrix_check()
    native_check()
