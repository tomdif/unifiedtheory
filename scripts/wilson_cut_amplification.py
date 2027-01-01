"""Finite controls for WILSON_CUT_AMPLIFICATION.md.

All quantum examples are finite matrices. No assumptions about Wilson
thermodynamics are checked by those examples.
"""

import json
from itertools import product
from math import pi
from fractions import Fraction as Q
import numpy as np
from scipy.linalg import expm


def adj(a):
    return a.conj().T


def bracket(x, y):
    return x @ y - y @ x


def random_hermitian(rng, n):
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    b = a + adj(a)
    return b / np.linalg.norm(b, 2)


def kron(x):
    a = np.eye(1)
    for y in x:
        a = np.kron(a, y)
    return a


def test_moments(rng):
    # Commuting grid readings. H consists of an on-site quantum term plus
    # arbitrary diagonal interactions, hence the thermal law need not factor.
    worst = 0.0
    fraction = 0.0
    cases = 0
    for n in range(2, 6):
        N = 2**n
        for _ in range(4):
            H = np.diag(rng.normal(size=N)).astype(complex)
            O = []
            Id = np.eye(2)
            for j in range(n):
                H += kron(random_hermitian(rng, 2) if i == j else Id for i in range(n))
                O.append(kron(np.diag(rng.uniform(-1, 1, 2)) if i == j else Id for i in range(n)))
            E, U = np.linalg.eigh(H)
            temp = rng.uniform(0.1, 2.0)
            p = np.exp(-temp * E)
            p /= p.sum()
            sigma = (U * p) @ adj(U)
            a = (rng.normal(size=n) + 1j * rng.normal(size=n)) / n
            S = sum(abs(z) ** 2 for z in a)
            A = sum(z * o for z, o in zip(a, O))
            D = bracket(adj(A), bracket(H, A))
            local = [bracket(o, bracket(H, o)) for o in O]
            direct = sum(abs(z) ** 2 * d for z, d in zip(a, local))
            worst = max(worst, np.linalg.norm(D - direct))
            price = max(np.linalg.norm(d, 2) for d in local)
            powers = [np.linalg.matrix_power(A, j) for j in range(8)]
            for m in range(1, 8):
                G = powers[m]
                left = bracket(adj(G), bracket(H, G))
                right = sum(
                    adj(powers[j]) @ powers[i] @ D @ powers[m - 1 - i] @ adj(powers[m - 1 - j])
                    for i, j in product(range(m), repeat=2)
                )
                val = np.trace(sigma @ left)
                V = adj(U) @ G @ U
                spec = ((p[None, :] - p[:, None]) * (E[:, None] - E[None, :]) * abs(V) ** 2).sum()
                M = np.trace(sigma @ adj(G) @ G).real ** (1 / (2 * m))
                bound = price * m * m * S * (M + 2 * max(abs(a))) ** (2 * m - 2)
                worst = max(
                    worst,
                    np.linalg.norm(left - right) / (1 + np.linalg.norm(left)),
                    abs(val - spec) / (1 + abs(val)),
                )
                assert -1.0e-12 <= spec <= bound * (1 + 1.0e-10)
                fraction = max(fraction, spec / bound)
                cases += 1
    assert worst < 2e-12
    return dict(cases=cases, max_relative_error=float(worst), max_bound_fraction=float(fraction))


def test_reversal(rng):
    worst = 0.0
    n = 6
    E = np.sort(rng.uniform(0, 3, n))
    P = 14.0
    sigma = np.exp(-P * E)
    sigma /= sigma.sum()
    sqrt = np.diag(np.sqrt(sigma))

    def op(x, t):
        return x * np.exp(1j * t * (E[:, None] - E[None, :]))

    def heat(z):
        return np.diag(np.exp(-z * E))

    count = 0
    for m in range(2, 10):
        F = [random_hermitian(rng, n) for _ in range(m)]
        for _ in range(20):
            t = rng.normal(size=m)
            prod1 = np.eye(n)
            for x, s in zip(F, t):
                prod1 = prod1 @ op(x, s)
            gaps = 1j * (t[:-1] - t[1:])

            def B(z):
                M = F[0]
                for x, y in zip(F[1:], z):
                    M = M @ heat(y) @ x
                return M @ heat(-sum(z)) @ sqrt

            worst = max(worst, np.linalg.norm(op(B(gaps), t[0]) - prod1 @ sqrt))
            z = gaps + rng.uniform(0, 0.7, len(gaps))
            assert np.linalg.norm(B(z)) <= 1 + 1.0e-12
            count += 1
    assert worst < 1.0e-12
    return dict(cases=count, max_error=float(worst))


def test_patches(rng):
    # Angles in cycles. Use representatives with their distance to the
    # nearest multiple of 1/m in at least one coordinate as the margin.
    cases = 0
    least = 1.0
    for m in (1, 2, 3, 5, 13, 25, 100):
        for _ in range(180):
            z = rng.integers(0, m, 3) / m
            theta = 2.0 ** (-rng.integers(1, 19)) / m
            offset = rng.uniform(-0.8, 0.8, size=3) * theta
            offset[0] = theta * 0.8
            centers = z + offset
            points = centers + rng.uniform(-0.03, 0.03, (m, 3)) * theta
            y = points.sum(axis=0)
            ratio = max(abs(y - np.rint(y))) / (m * theta)
            assert ratio > 0.75
            least = min(least, ratio)
            cases += 1
    return dict(cases=cases, min_distance_ratio=float(least))


def effect_test(rng):
    # A positive-frequency matrix with arbitrarily small total response.
    # It has norm of order one at high energies.
    worst = 0.0
    max_ratio = 0.0
    count = 0
    for l in (0, 1, 2, 3, 4, 5):
        for s in (1, 2, 3, 4):
            H = np.diag([0.0, 1.0, 1.5, 2.0, 3.0, 4.0])
            p = np.exp(-180 * np.diag(H))
            p /= p.sum()
            sig = np.diag(p)
            C = np.zeros_like(H, dtype=complex)
            C[1, 0] = 10.0 ** (-l)
            C[3, 2] = rng.uniform(0.2, 1.0)
            C[4, 1] = rng.uniform(0.3, 0.7)
            C[5, 4] = rng.uniform(0.3, 0.6)
            r = np.trace(sig @ adj(C) @ C).real
            E = C @ np.linalg.inv(adj(C) @ C + np.eye(6) * r / 16) @ adj(C)
            A = C + adj(C)
            h = s * 0.01
            U = expm(1j * h * A)
            p0 = np.trace(sig @ E).real
            p1 = np.trace(sig @ adj(U) @ E @ U).real
            price = np.trace(sig @ (adj(U) @ H @ U - H)).real
            p2 = np.trace(sig @ adj(U) @ bracket(H, U)).real
            worst = max(worst, abs(price - p2))
            assert p0 < 1.0e-20 * p1
            assert 0.25 * h * h * r <= p1 <= 2 * h * h * r
            assert price <= 2 * h * h * r
            max_ratio = max(max_ratio, price / (h * h * r))
            rho = 1.0e-6
            mean = (1 - rho) * p0 + rho * p1
            kl = p1 * np.log(p1 / mean) + (1 - p1) * (np.log1p(-p1) - np.log1p(-mean))
            assert kl >= p1 * (np.log(0.5 / rho) - 1) > price
            count += 1
    return dict(
        cases=count, min_response=1.0e-10, max_energy_ratio=max_ratio, price_error=float(worst)
    )


def detuned_averages():
    # The one-coordinate sine average is bounded by the geometric series.
    # Also test very narrow annuli via the closed formula.
    cases = 0
    ratio = 1.0
    for m in (1, 2, 7, 45):
        for q in (400, 800, 10000):
            for r in (1.0, 0.05, 0.001, 1e-6):
                J = int(np.ceil(8 * q / (m * r)))
                x = m * np.geomspace(r / q, 3 / q, 1000)
                val = 0.5 - np.sin(J * x) * np.cos((J + 1) * x) / (2 * J * np.sin(x))
                assert val.min() >= 0.25
                ratio = min(ratio, float(val.min()))
                cases += len(x)
    return dict(cases=cases, min_average=ratio)


def exact_dyadic():
    # Summable envelope for a scaled frequency piece from each of the
    # three-dimensional resonance points, using integer shell counts.
    count = 0
    for j in range(80):
        x = Q(2**j, 2**20)
        for i in range(30):
            assert x / (1 + x + i) ** 8 <= x / (1 + x) ** 2 / (1 + i) ** 6
            count += 1
    return count


if __name__ == "__main__":
    rng = np.random.default_rng(241225)
    print(
        json.dumps(
            dict(
                noncommuting=test_moments(rng),
                imaginary_face=test_reversal(rng),
                resonances=test_patches(rng),
                rotations=effect_test(rng),
                sine=detuned_averages(),
                exact=exact_dyadic(),
            ),
            indent=2,
        )
    )
