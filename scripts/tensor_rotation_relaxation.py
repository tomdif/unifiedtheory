"""Coordinate-change test and microscopic realization of the relaxed symmetric curl."""
from itertools import product

import numpy as np
from scipy.linalg import block_diag


def tensor_basis():
    result = []
    for i in range(3):
        for j in range(i, 3):
            a = np.zeros((3, 3))
            a[i, j] = a[j, i] = 1 if i == j else 1/np.sqrt(2)
            result.append(a)
    return np.array(result)


BASIS = tensor_basis()


def pack(matrix):
    return np.einsum("aij,ij->a", BASIS, matrix)


def symbols(p):
    cross = np.cross(p, np.eye(3)).T
    curl = np.column_stack([pack((cross @ a+(cross @ a).T)/2) for a in BASIS])
    grad = np.column_stack([pack((np.outer(p, e)+np.outer(e, p))/2) for e in np.eye(3)])
    perp = np.eye(3)-np.outer(p, p)/(p @ p)
    tt = np.column_stack([pack(perp @ a @ perp-perp*np.trace(perp @ a)/2) for a in BASIS])
    return curl, grad, tt


def check_projection():
    rng = np.random.default_rng(924)
    max_error = 0.
    for k in [np.array([np.pi, 0, 0]), np.full(3, np.pi), *rng.uniform(-np.pi, np.pi, (32, 3))]:
        p = 2*np.sin(k/2)
        curl, grad, tt = symbols(p)
        projection = np.eye(6)-grad @ np.linalg.solve(grad.T @ grad, grad.T)
        stiffness = curl.T @ projection @ curl
        max_error = max(max_error, np.linalg.norm(stiffness-(p@p)*tt, 2))
        assert np.linalg.matrix_rank(stiffness, tol=1e-10) == 2
        xi = rng.normal(size=3)
        gauge = pack(np.outer(p, xi)+np.outer(xi, p))
        assert np.linalg.norm(curl @ gauge-grad @ np.cross(p, xi)) < 1e-13
        assert np.linalg.norm(tt @ gauge) < 1e-13
    assert max_error < 3e-14
    print(f"Relaxed curl versus TT stiffness, full-zone maximum error {max_error:.3g}")


def check_spectrum():
    p = np.array([.21, -.31, .28])
    curl, grad, tt = symbols(p)
    mass, spin_exchange = .8, .6
    # Coordinates h, canonical spin position, and comparison field. Spin
    # quadratures have [X,P]=i and annihilator (X+iP)/sqrt(2).
    identity = np.eye(6)
    source = np.column_stack((-np.sqrt(2)*identity, identity, np.zeros((6, 3))))
    row = np.column_stack((np.zeros((6, 6)), curl, -np.sqrt(2)*grad))
    potential = source.T @ source+spin_exchange*row.T @ row
    assert np.linalg.matrix_rank(potential, tol=1e-10) == 11
    connection_poles = []
    for inertia in (.7, .07, .007):
        kinetic = block_diag(identity/mass, identity+spin_exchange*curl.T @ curl, np.eye(3)/inertia)
        root = np.linalg.cholesky(kinetic)
        squared = np.linalg.eigvalsh(root.T @ potential @ root)
        assert np.count_nonzero(abs(squared) < 3e-12) == 4
        delta = 1+spin_exchange*(p @ p)
        target = np.roots([mass, -(2+mass*delta**2), 2*delta*(delta-1)]).min()
        assert np.count_nonzero(abs(squared-target) < 1e-10) == 2
        # Positive non-TT poles include the three massive-in-frequency modes
        # when the comparison inertia tends to zero at fixed spatial momentum.
        connection_poles.append(squared[-1])
    assert connection_poles[-1] > 5*connection_poles[0]
    print("Four static null directions and two equal TT wave poles verified")


def check_spin_rows():
    # Two periodic sites on the z axis, six local qubits encoded in the
    # one-flip sector. Directly apply the actual two-site spin contractions.
    labels = np.array(list(product(range(7), repeat=2)))
    empty = np.array([1. if tuple(x) == (0, 0) else 0. for x in labels])
    difference = []
    for index in range(1, 7):
        source = ((labels[:, 0] == 0) & (labels[:, 1] == index)).astype(float)
        source -= ((labels[:, 0] == index) & (labels[:, 1] == 0)).astype(float)
        difference.append(np.outer(empty, source))
    curl, grad, tt = symbols(np.array([0., 0., 1.]))
    operators = np.einsum("ab,bij->aij", curl, difference)
    local = np.diag(np.count_nonzero(labels, axis=1).astype(float))
    j_exchange = .4
    # Two directed bonds with alternating orientation.
    unforced = local+2*j_exchange*sum(b.T @ b for b in operators)
    rng = np.random.default_rng(418)
    h = rng.normal(size=6)
    rotation = np.linalg.lstsq(grad, curl @ h, rcond=None)[0]
    targets = 2*(grad @ rotation)
    # Site perturbations plus/minus h/sqrt(2) and similarly for the comparison.
    drive = sum((d.T @ empty)*c/np.sqrt(2) for d, c in zip(difference, h))
    drive += np.sqrt(2)*j_exchange*sum((b.T @ empty)*t for b, t in zip(operators, targets))
    second = h @ h+j_exchange*(targets @ targets)
    correction = second - drive[1:] @ np.linalg.solve(unforced[1:, 1:], drive[1:])
    predicted = 4*j_exchange/(1+4*j_exchange)*np.linalg.norm(tt @ h)**2
    assert abs(correction-predicted) < 2e-13
    print(f"49-state spin vacuum stiffness {correction:.9f}, transverse prediction {predicted:.9f}")


if __name__ == "__main__":
    check_projection()
    check_spectrum()
    check_spin_rows()
