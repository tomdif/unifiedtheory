"""Finite electric flux Hamiltonian for §202. Reference transport uses an independent LP."""

from itertools import product
from math import ceil

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import shortest_path
from scipy.sparse.linalg import eigsh


def cube_cycle():
    # Edges oriented 0->1->2->3->0. Sources at 0,1 and sinks at 2,3.
    incidence = np.eye(4) - np.roll(np.eye(4), 1, axis=0)
    return incidence


def target(lengths, left, right):
    costs = np.zeros((4, 4))
    for i, length in enumerate(lengths):
        costs[i, (i + 1) % 4] = costs[(i + 1) % 4, i] = length
    distances = shortest_path(costs)
    p, s = left / sum(left), right / sum(right)
    margins = [[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0]]
    plan = linprog(distances[:2, 2:].ravel(), A_eq=margins, b_eq=[*p, s[0]],
                   bounds=(0, None), method="highs")
    assert plan.success
    return plan.fun, distances.max()


def finite_energy(q, lengths, left, right, penalty, return_states=False):
    incidence = cube_cycle()
    basis, diagonal = [], []
    for n, m in product(range(q + 1), repeat=2):
        charge = np.array([n, q - n, -m, m - q])
        # Every solution differs by a constant oriented circulation.
        partial = np.cumsum(charge)
        circulation = np.arange(-q - min(partial), q - max(partial) + 1)
        fluxes = circulation[:, None] + partial
        assert np.all(fluxes @ incidence.T == charge)
        cost = np.abs(fluxes) @ lengths
        mismatch = abs(left[1]*n-left[0]*(q-n)) + abs(right[1]*m-right[0]*(q-m))
        diagonal.extend((cost + penalty*mismatch) / q)
        if return_states:
            basis.extend((n, m, int(k)) for k in circulation)
    diagonal = np.array(diagonal)
    return (basis, diagonal) if return_states else diagonal.min()


def quantum_mixing_test(lengths, left, right, penalty):
    # The coordinates n,m,k describe a fixed sector of the local Gauss law.
    # One step moves a source or sink by one edge or adds one loop of flux.
    q = 3
    basis, diagonal = finite_energy(q, lengths, left, right, penalty, True)
    index = {state: i for i, state in enumerate(basis)}
    rows, cols, data = [], [], []
    for i, state in enumerate(basis):
        for axis in range(3):
            for sign in (-1, 1):
                neighbor = list(state)
                neighbor[axis] += sign
                j = index.get(tuple(neighbor))
                if j is not None:
                    rows.extend([i, i])
                    cols.extend([i, j])
                    data.extend([1., -1.])
    lap = coo_matrix((data, (rows, cols)), shape=(len(basis), len(basis))).tocsr()
    from scipy.sparse import diags
    from scipy.sparse.csgraph import connected_components
    assert connected_components(lap, directed=False)[0] == 1
    hopping = .003
    h = diags(diagonal) + hopping*lap
    values, vectors = eigsh(h, k=2, which="SA", v0=np.ones(len(basis)))
    assert 0 < values[0] - min(diagonal) <= hopping*max(lap.diagonal())
    assert values[1] > values[0]
    force_op = np.array([abs(n+k)/q for n, m, k in basis])
    lev = lambda step: eigsh(h + diags(step*force_op), k=1, which="SA",
                             return_eigenvectors=False, v0=np.ones(len(basis)))[0]
    derivative = (lev(.0001)-lev(-.0001))/.0002
    measured = np.dot(vectors[:, 0]**2, force_op)
    assert abs(derivative-measured) < 1e-7
    return len(basis), values[0], measured


def main():
    lengths = np.array([1.1, .7, .9, 1.4])
    left, right = np.array([1.2, .9]), np.array([.8, 1.7])
    expected, diameter = target(lengths, left, right)
    penalty = ceil(diameter/min(sum(left), sum(right))) + .2
    for q in [2, 6, 12, 30, 60]:
        energy = finite_energy(q, lengths, left, right, penalty)
        error_bound = (diameter + penalty*(sum(left)+sum(right)))*2/q
        assert -2e-12 <= energy - expected <= error_bound
        print(f"Q={q:2}  electric energy {energy:.8f}  transport {expected:.8f}")
    # Q=60 does not exactly represent both marginals. A common denominator does.
    rational_q = 175
    # Test exact representability with one feasible minimum, avoiding a cubic scan.
    charge = np.array([100, 75, -56, -119])
    partial = np.cumsum(charge)
    flux = min(np.abs(partial + k) @ lengths for k in range(-rational_q, 1))
    assert abs(flux/rational_q-expected) < 1e-12
    size, energy, derivative = quantum_mixing_test(lengths, left, right, penalty)
    print(f"Mixed {size}-state sector: E0 {energy:.8f}, edge derivative {derivative:.8f}")


if __name__ == "__main__":
    main()
