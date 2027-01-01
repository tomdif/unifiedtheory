"""Uniform extrinsic rank, a competing flat preparation and free sideband support."""

from itertools import combinations_with_replacement, product

import numpy as np
import sympy as sp


space = [k for k in product((-1, 0, 1), repeat=3) if sum(x*x for x in k) <= 2]
pairs = list(combinations_with_replacement(range(4), 2))


def phase_vectors():
    return sp.Matrix([[-sp.sqrt(1 + sum(x*x for x in k)), *k] for k in space])


def symmetric_rows(p):
    # The Euclidean Frobenius norm counts both symmetric off-diagonal indices.
    return sp.Matrix([[p[j, u]*p[j, v]*(1 if u == v else sp.sqrt(2))
                       for u, v in pairs] for j in range(p.rows)])


def check_exact(p):
    time = sp.diag(sp.Rational(-59, 10), 0, 0, 0)
    eta = sp.diag(-1, 1, 1, 1)
    assert time + p.T*p/10 == eta
    rows = symmetric_rows(p)
    gram = rows.T*rows/10
    expected = {sp.Rational(56, 10): 3, sp.Rational(8, 10): 3, sp.Rational(6, 10): 2,
                (151 + sp.sqrt(22633))/20: 1, (151 - sp.sqrt(22633))/20: 1}
    assert gram.eigenvals() == expected

    def sparse_weight(k):
        x, y, z = k
        if k == (0, 0, 0):
            return sp.Rational(2, 5)
        if (x, y) == (-1, 0) and abs(z) == 1 or (x, z) == (1, 0) and abs(y) == 1:
            return sp.Rational(1, 4)
        if x == 0 and abs(y) == abs(z) == 1:
            return sp.Rational(1, 8)
        return 0
    weights = sp.diag(*(sparse_weight(k) for k in space))
    assert time + p.T*weights*p == eta and (weights*rows).rank() == 9
    blind = sp.zeros(4)
    blind[0, 1] = blind[1, 0] = -sp.sqrt(3)/6
    blind[2, 2], blind[3, 3] = -1, 1
    assert all(weights[j, j]*(p[j, :]*blind*p[j, :].T)[0] == 0 for j in range(p.rows))
    print(f"Uniform singular-value interval [{float(sp.sqrt(min(expected))):.9f}, "
          f"{float(sp.sqrt(max(expected))):.9f}]; competing rank 9")
    return np.array(rows, dtype=float)/np.sqrt(10)


def check_variations(p, rows):
    rng = np.random.default_rng(2307)
    clock = np.diag([-5.9, 0., 0., 0.])
    worst = 0.
    for _ in range(8):
        h = rng.normal(size=(4, 4))
        h = (h+h.T)/2
        hv = np.array([h[u, v]*(1 if u == v else np.sqrt(2)) for u, v in pairs])
        f = rows @ np.linalg.solve(rows.T @ rows, hv)/2
        df = rng.normal(size=p.shape)
        phase = p @ rng.normal(size=4)
        radial = np.column_stack((np.cos(phase), np.sin(phase)))
        tangent = np.column_stack((-np.sin(phase), np.cos(phase)))
        def metric(eps):
            dy = ((1/np.sqrt(10)+eps*f)[:, None, None]*tangent[:, :, None]*p[:, None, :]
                  + eps*radial[:, :, None]*df[:, None, :])
            return clock + np.einsum("jai,jal->il", dy, dy)
        eps = .001
        np.testing.assert_allclose(metric(0), np.diag([-1., 1, 1, 1]), atol=3e-14)
        worst = max(worst, np.linalg.norm((metric(eps)-metric(-eps))/(2*eps)-h))
    assert worst < 1e-10
    print(f"Normal right inverse tested on differentiated ambient coordinates: {worst:.2e}")

    k = rng.normal(size=(120, 3))
    k *= rng.uniform(.01, 1, size=(120, 1))/np.linalg.norm(k, axis=1)[:, None]
    omega_after = np.sqrt(1 + np.sum((p[:, None, 1:] + k[None, :, :])**2, axis=2))
    ratios = np.abs(omega_after + p[:, 0, None])/np.linalg.norm(k, axis=1)
    bound = (np.sqrt(2)+1)/np.sqrt(1+(np.sqrt(2)+1)**2)
    assert np.max(ratios) < bound < 1
    print(f"Free sideband |frequency|/|wavevector|: sample max {np.max(ratios):.7f}, "
          f"rigorous unit-window bound {bound:.7f}")


if __name__ == "__main__":
    covectors = phase_vectors()
    matrix = check_exact(covectors)
    check_variations(np.array(covectors, dtype=float), matrix)
