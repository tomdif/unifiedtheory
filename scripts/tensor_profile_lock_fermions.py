"""Filled local fermions paired with the three-dimensional Gaussian profile rows."""

from itertools import product
from math import factorial, sqrt

import numpy as np
from scipy.integrate import cumulative_simpson, simpson
from scipy.linalg import eigvalsh, orth


def hermite_overlap(n):
    # sqrt(2*pi) times the integral of the normalized h_0^3 h_n.
    if n % 2:
        return 0.
    m = n // 2
    return (-1)**m * sqrt(factorial(n)) / (4**m * factorial(m))


def measured_rows(radius, degree):
    labels = [x for x in product(range(degree+1), repeat=3) if sum(x) <= degree]
    size = len(labels) + 1  # Last coordinate is the signed spin clock.
    origin = (0, 0, 0)
    pairs = {}
    for j, label in enumerate(labels):
        for axis, n in enumerate(label):
            if not n:
                continue
            prev = list(label)
            prev[axis] -= 1
            one = tuple(int(i == axis) for i in range(3))
            for pair, sign in [((one, tuple(prev)), 1), ((tuple(prev), one), -1)]:
                if pair not in pairs:
                    pairs[pair] = np.zeros(size)
                pairs[pair][j] += sign*radius*sqrt(n)
    volume = np.zeros(size)
    trace = np.zeros(size)
    dilation = np.zeros(size)
    for j, label in enumerate(labels):
        volume[j] = radius**5 * (4*np.prod([hermite_overlap(n) for n in label])
                                  - 6*(label == origin))
        if label == origin:
            trace[j] = -6*radius
            dilation[j] = radius
        if sorted(label) == [0, 0, 2]:
            dilation[j] = -sqrt(2)*radius/3
    trace[-1] = 2*sqrt(3)*radius
    dilation[-1] = sqrt(3)*radius
    rows = np.stack([*pairs.values(), volume, trace])
    return rows, dilation, labels


def spectra(radius, degree=4):
    rows, tangent, labels = measured_rows(radius, degree)
    metric = 2*np.eye(rows.shape[1])
    metric[-1, -1] = -2
    inverse = metric/4
    norm = tangent @ metric @ tangent
    np.testing.assert_allclose(rows @ tangent, 0, atol=5e-12)
    np.testing.assert_allclose(norm, -8*radius**2/3, rtol=1e-14)

    # Solve the actual oscillator generalized eigenproblem on the spacelike normal.
    normal = orth(inverse @ rows.T)
    rank = normal.shape[1]
    assert rank == len(labels)+1-6
    stiffness = normal.T @ rows.T @ rows @ normal
    frequency = np.sqrt(eigvalsh(stiffness, normal.T @ metric @ normal))

    # Independently fill the ordinary Hermitian onsite fermion hopping matrix.
    reflected = inverse + 2*np.outer(tangent, tangent)/(-norm)
    physical = rows @ np.linalg.cholesky(reflected)
    naive = rows / sqrt(2)
    def occupied_energy(off_diag):
        m, n = off_diag.shape
        hopping = np.block([[np.zeros((m, m)), off_diag],
                            [off_diag.T, np.zeros((n, n))]])/2
        levels = eigvalsh(hopping)
        assert levels[rank-1] < -1e-4 and abs(levels[rank]) < 1e-10
        return np.sum(levels[:rank])
    bosons = np.sum(frequency)/2
    fermions = occupied_energy(physical)
    wrong = occupied_energy(naive)
    np.testing.assert_allclose(bosons + fermions, 0, atol=2e-11)
    assert bosons + wrong < -1e-5
    return np.array([bosons, fermions, wrong])


def nonlinear_odd(radius, hbar, points=48):
    """Hermite Galerkin matrices for the actual four polynomial rows on one normal."""
    # In units Delta=1 the oscillator width for s/sqrt(hbar) is 1/(2 sqrt(r)).
    # Twelve extra levels evaluate all polynomial matrix elements before truncation.
    ext = points+12
    d = np.sqrt(np.arange(1, ext))
    y = (np.diag(d, 1)+np.diag(d, -1))/(2*sqrt(radius))
    powers = [np.eye(ext)]
    for _ in range(12):
        powers.append(powers[-1] @ y)
    def spow(n):
        return hbar**(n/2)*powers[n][:points, :points]
    # The harmonic oscillator basis already includes kinetic + r^2 s^2.
    h0 = np.diag(radius*(.5+np.arange(points)))
    k = (9/4)*radius**2
    h0 += (13*spow(4) + k*k*spow(8)+2*k*spow(10)+spow(12))/(2*hbar)
    # F'(s) connects four row orbitals to the single displacement orbital.
    hoppings = [sqrt(2)*radius*spow(0), 4*spow(1), -6*spow(1),
                -4*k*spow(3)-6*spow(5)]
    full = np.kron(np.eye(5), h0)
    for i, hop in enumerate(hoppings):
        full[i*points:(i+1)*points, -points:] = hop/(2*sqrt(2))
        full[-points:, i*points:(i+1)*points] = hop.T/(2*sqrt(2))
    return eigvalsh(full, subset_by_index=[0, 0])[0]/hbar


def oriented_row_force(radius, hbar):
    s = np.linspace(0, 2.4, 4001)
    def row(r):
        curved = 9*r*r/4 + s*s
        sq = 2*r*r + 13*s*s + s**6*curved**2
        derivative = 26*s + 6*s**5*curved**2 + 4*s**7*curved
        return s*np.sqrt(sq), np.sqrt(sq) + s*derivative/(2*np.sqrt(sq))
    b, _ = row(radius)
    action = cumulative_simpson(b, x=s, initial=0)
    density = np.exp(-2*sqrt(2)*action/hbar)
    b, db = row(radius + 1j*1e-19)
    dv = (b*b/2 - hbar*db/(2*sqrt(2))).imag/1e-19
    force = -simpson(density*dv, x=s)/simpson(density, x=s)
    assert abs(force) < 5e-10
    return force


if __name__ == "__main__":
    for r in (.71, 1., 1.32):
        Eb, Ef, Ewrong = spectra(r)
        step = 2e-5
        derivatives = (spectra(r+step)-spectra(r-step))/(2*step)
        assert abs(derivatives[0]+derivatives[1]) < 2e-8
        print(f"r={r:.2f}: bare zero point {Eb:.8f}, filled {Ef:.8f}, "
              f"net slope {sum(derivatives[:2]):.3g}; Euclidean residual {Eb+Ewrong:.8f}.")
    for r in (.9, 1.3):
        expected = 65/(96*r*r)
        vals = [nonlinear_odd(r, h) for h in (.008, .004, .002, .001)]
        assert abs(vals[-1]-expected) < .05*expected
        assert abs(nonlinear_odd(r, .001, 36)-vals[-1]) < 1e-8
        extrapolated = 2*vals[-1]-vals[-2]
        assert abs(extrapolated-expected) < .002*expected
        print(f"Nonlinear odd lock r={r}: E/hbar² {vals[-1]:.8f}, "
              f"extrapolated {extrapolated:.8f}, analytic {expected:.8f}.")
        print(f"Oriented nonlinear row, hbar=0.24: force {oriented_row_force(r, .24):.3g}.")
