"""Exact fixed-space and quadratic-form test for a scalar in the Clifford port."""

from itertools import combinations

import sympy as sp


def check_singlets():
    pairs = list(combinations(range(4), 2))
    triples = list(combinations(range(4), 3))
    rows = []
    for i, j in combinations(range(1, 4), 2):
        rotation = sp.zeros(4)
        rotation[i, j], rotation[j, i] = 1, -1
        exterior = sp.zeros(6)
        for col, (b, c) in enumerate(pairs):
            for k in range(4):
                for left, right, scale in ((k, c, rotation[k, b]),
                                           (b, k, rotation[k, c])):
                    if left != right and scale:
                        pair = tuple(sorted((left, right)))
                        exterior[pairs.index(pair), col] += (1 if left < right else -1) * scale
        rows.append(sp.kronecker_product(rotation, sp.eye(6))
                    + sp.kronecker_product(sp.eye(4), exterior))
    singlets = sp.Matrix.vstack(*rows).nullspace()
    assert len(singlets) == 2
    basis = sp.Matrix.hstack(*singlets)

    contraction, wedge = sp.zeros(4, 24), sp.zeros(4, 24)
    for a in range(4):
        for i, (b, c) in enumerate(pairs):
            col = 6 * a + i
            if a == b:
                contraction[c, col] = 1
            elif a == c:
                contraction[b, col] = -1
            else:
                target = tuple(sorted((a, b, c)))
                wedge[triples.index(target), col] = (-1)**target.index(a)
    schur = (sp.eye(24) - contraction.T * contraction - wedge.T * wedge / 2) / 2
    metric = basis.T * basis
    restriction = basis.T * schur * basis
    eigenvalues = (metric.inv() * restriction).eigenvals()
    assert eigenvalues == {sp.Integer(-1): 1, -sp.Rational(1, 4): 1}
    positive = (schur - sp.eye(24) / 2).nullspace()
    assert len(positive) == 16
    assert all(contraction * vec == sp.zeros(4, 1) and wedge * vec == sp.zeros(4, 1)
               for vec in positive)
    print(f"Scalar multiplicity {len(singlets)}, normalized Schur eigenvalues {eigenvalues}")
    print(f"Pure direct gravitational input dimension {len(positive)}")


def scalar_curvature_along_x(q, dq, ddq):
    """Christoffel evaluation at a point from a metric's exact two-jet along x."""
    dim = q.rows
    inverse = q.inv()
    inverse_prime = -inverse * dq * inverse

    def lowered(first, i, j, k):
        return ((first[j, k] if i == 0 else 0) + (first[i, k] if j == 0 else 0)
                - (first[i, j] if k == 0 else 0)) / sp.Integer(2)

    gamma, gamma_prime = {}, {}
    for i in range(dim):
        for j in range(dim):
            for k in range(dim):
                gamma[k, i, j] = sum(inverse[k, t] * lowered(dq, i, j, t)
                                     for t in range(dim))
                gamma_prime[k, i, j] = sum(
                    inverse_prime[k, t] * lowered(dq, i, j, t)
                    + inverse[k, t] * lowered(ddq, i, j, t) for t in range(dim))
    scalar = 0
    for i in range(dim):
        for j in range(dim):
            ricci = gamma_prime[0, i, j]
            if j == 0:
                ricci -= sum(gamma_prime[k, i, k] for k in range(dim))
            ricci += sum(gamma[k, k, t] * gamma[t, i, j] - gamma[k, j, t] * gamma[t, i, k]
                         for k in range(dim) for t in range(dim))
            scalar += inverse[i, j] * ricci
    return scalar


def check_circle_reduction():
    trace, p, square = sp.symbols("trace p square")
    internal = (p + trace) / 2
    kinetic = square + internal**2 - (trace + internal)**2 / 3
    assert sp.expand(kinetic - (square - trace**2 / 2 + p**2 / 6)) == 0

    # Curved base with off-diagonal components, nonzero scalar gradient and
    # Hessian. The actual four-dimensional curvature is computed independently.
    q = sp.Matrix([[3, 1, 0], [1, 2, 1], [0, 1, 4]])
    dq = sp.Matrix([[1, 2, 0], [2, 0, 1], [0, 1, -1]])
    ddq = sp.Matrix([[0, 1, 2], [1, 3, 0], [2, 0, 4]])
    es, ds, dds = 2, sp.Rational(3, 5), sp.Rational(-2, 7)
    full = sp.diag(q / es, es**2)
    dfull = sp.diag((dq - ds * q) / es, 2 * es**2 * ds)
    ddfull = sp.diag((ddq - 2 * ds * dq + (ds**2 - dds) * q) / es,
                     es**2 * (4 * ds**2 + 2 * dds))
    assert full.det() == q.det() / es
    r3 = scalar_curvature_along_x(q, dq, ddq)
    r4 = scalar_curvature_along_x(full, dfull, ddfull)
    grad_square = ds**2 * q.inv()[0, 0]
    assert r4 == es * (r3 - 3 * grad_square / 2)
    print(f"Circle reduction: exact kinetic polynomial; curvature R3={r3}, R4={r4}")


if __name__ == "__main__":
    check_singlets()
    check_circle_reduction()
