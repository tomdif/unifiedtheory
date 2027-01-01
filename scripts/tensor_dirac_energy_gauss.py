"""Independent-clock energy constraints and clocks with unequal stopping times."""

import numpy as np
from scipy import sparse
from scipy.linalg import expm
from scipy.sparse.linalg import norm as sparse_norm


def dirac_densities(side, dimensions, spacing, mass):
    eye = sparse.eye(2, format="csr")
    pauli = [
        sparse.csr_matrix([[0, 1], [1, 0]], dtype=complex),
        sparse.csr_matrix([[0, -1j], [1j, 0]]),
        sparse.diags([1, -1], format="csr"),
    ]
    alpha = [sparse.kron(pauli[0], matrix) for matrix in pauli]
    beta = sparse.kron(pauli[2], eye)
    coordinates = np.array(list(np.ndindex((side,) * dimensions)))
    n = len(coordinates)
    hamiltonian = mass * sparse.kron(sparse.eye(n), beta)
    for axis in range(dimensions):
        next_sites = coordinates.copy()
        next_sites[:, axis] = (next_sites[:, axis] + 1) % side
        rows = np.ravel_multi_index(next_sites.T, (side,) * dimensions)
        shift = sparse.csr_matrix((np.ones(n), (rows, np.arange(n))), shape=(n, n))
        hamiltonian = hamiltonian + sparse.kron((shift - shift.T) / (2j * spacing), alpha[axis])
    hamiltonian = hamiltonian.tocsr()
    terms = []
    for x in range(n):
        mask = np.zeros(4 * n)
        mask[4 * x:4 * x + 4] = 1
        site = sparse.diags(mask, format="csr")
        terms.append(((site @ hamiltonian + hamiltonian @ site) / 2).tocsr())
    return hamiltonian, terms


def check_gauss(side, dimensions, spacing, mass):
    hamiltonian, terms = dirac_densities(side, dimensions, spacing, mass)
    n = len(terms)
    summed = sparse.csr_matrix(hamiltonian.shape, dtype=complex)
    error = 0.
    for x, left in enumerate(terms):
        y = (x // side) * side + (x % side + 2) % side
        right = terms[y]
        bracket = left @ right - right @ left
        expected = sparse.csr_matrix(([-1., 1.], ([x, y], [y, x])), shape=(n, n))
        expected = sparse.kron(expected, sparse.eye(4)) / (16 * spacing**2)
        error = max(error, sparse_norm(bracket - expected))
        summed += bracket.getH() @ bracket
    error = max(error, sparse_norm(summed - sparse.eye(4 * n) / (128 * spacing**4)))
    local_norm = np.max(np.abs(np.linalg.eigvalsh(terms[0].toarray())))
    expected_norm = (abs(mass) + np.sqrt(mass**2 + dimensions / (2 * spacing**2))) / 2
    assert error < 1e-11 and abs(local_norm - expected_norm) < 1e-12
    energy = np.linalg.eigvalsh(hamiltonian.toarray())
    sea_gap = -2 * n * abs(mass) - np.sum(energy[energy < 0])
    analytic_gap = dimensions * n / (spacing**2 * (
        np.sqrt(mass**2 + dimensions / spacing**2) + abs(mass)))
    assert sea_gap >= analytic_gap
    print(f"{dimensions}D side={side}: rotation and square errors {error:.3g}, "
          f"certified master floor {1 / (2048 * spacing**4 * local_norm**2):.7g}, "
          f"sea deficit at least {sea_gap:.6g}")


def after_reading(terms, readings, start):
    points = sorted({start, *(t for t in readings if t > start)})
    result = np.eye(len(terms[0]), dtype=complex)
    for first, last in zip(points, points[1:]):
        active = sum((h for h, t in zip(terms, readings) if t > first),
                     np.zeros_like(terms[0]))
        result = expm(-1j * (last - first) * active) @ result
    return result


def stopped(terms, readings):
    first = np.min(readings)
    return after_reading(terms, readings, first) @ expm(-1j * first * sum(terms))


def source(terms, readings, x):
    later = after_reading(terms, readings, readings[x])
    return later @ terms[x] @ later.conj().T


def check_clock():
    _, sparse_terms = dirac_densities(7, 1, 1., .24)
    terms = [h.toarray() for h in sparse_terms]
    n = len(terms)
    readings = np.array([.21, -.11, .04, .13, .32, .25, -.05])
    clock = stopped(terms, readings)
    increment = 3e-6
    unit = np.eye(n)
    derivative = max(np.linalg.norm(1j * (stopped(terms, readings + increment * unit[x])
                     - stopped(terms, readings - increment * unit[x])) @ clock.conj().T
                     / (2 * increment) - source(terms, readings, x)) for x in range(n))
    shift = np.linalg.norm(stopped(terms, readings + .38)
                           - clock @ expm(-.38j * sum(terms)))
    flat = np.linalg.norm(stopped(terms, np.full(n, .31)) - expm(-.31j * sum(terms)))
    x, y = 0, 2
    def slope(i, j):
        return (source(terms, readings + increment * unit[j], i)
                - source(terms, readings - increment * unit[j], i)) / (2 * increment)
    sx, sy = source(terms, readings, x), source(terms, readings, y)
    curvature = np.linalg.norm(slope(y, x) - slope(x, y) + 1j * (sx @ sy - sy @ sx))
    assert max(derivative, shift, flat, curvature) < 1e-8
    print(f"stopped clocks: source {derivative:.3g}, origin shift {shift:.3g}, "
          f"diagonal {flat:.3g}, flatness {curvature:.3g}")


def check_spatial_tails():
    side = 21
    _, sparse_terms = dirac_densities(side, 1, 1., .24)
    terms = [h.toarray() for h in sparse_terms]
    distance = np.minimum(np.arange(side), side - np.arange(side))
    readings = .23 * distance
    measured = source(terms, readings, 0)
    errors = []
    for radius in [2, 4, 6, 8]:
        nearby = [h if dist <= radius else np.zeros_like(h)
                  for dist, h in zip(distance, terms)]
        errors.append(np.linalg.norm(measured - source(nearby, readings, 0), 2))
    assert all(later < earlier / 2 for earlier, later in zip(errors, errors[1:]))
    print("source truncation at site radii 2,4,6,8:", *(f"{e:.4g}" for e in errors))


if __name__ == "__main__":
    check_gauss(7, 1, .6, .37)
    check_gauss(5, 3, 1.1, .53)
    check_clock()
    check_spatial_tails()
