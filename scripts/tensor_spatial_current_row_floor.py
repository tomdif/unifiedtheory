"""Certify the neighboring scalar-current obstruction at fixed periodic spacing."""

from itertools import combinations_with_replacement

import numpy as np
from scipy.sparse import coo_matrix, eye, kron, vstack
from scipy.sparse.linalg import eigsh


def stencils(sites):
    identity = np.eye(sites, dtype=int)
    derivative = np.roll(identity, 1, axis=1) - np.roll(identity, -1, axis=1)
    rows = [np.outer(identity[i], derivative[i]) for i in range(sites)]
    induced = [np.outer(derivative[:, i], identity[i]) for i in range(sites)]
    return identity, derivative, rows, induced


def comm(left, right):
    return left @ right - right @ left


def wedge(left, right):
    return np.outer(left, right) - np.outer(right, left)


def certify_stencils(sites):
    identity, derivative, rows, induced = stencils(sites)
    flows = []
    metrics = []
    for i in range(sites):
        j = (i + 1) % sites
        coordinate = comm(rows[i], rows[j])
        current = comm(induced[i], induced[j])
        assert np.array_equal(derivative @ coordinate, current @ derivative)
        assert np.array_equal(current @ current @ current, current)
        positive = np.outer(derivative[:, j], identity[i])
        negative = -np.outer(derivative[:, i], identity[j])
        zero = identity - positive - negative
        assert np.array_equal(positive - negative, current)
        assert all(np.array_equal(projector @ projector, projector)
                   for projector in (positive, negative, zero))
        metric = sum(projector.T @ projector for projector in (positive, negative, zero))
        assert np.array_equal(metric @ current, current.T @ metric)
        eigenvalues = np.linalg.eigvalsh(metric)
        assert eigenvalues[0] >= 1 / 3 and eigenvalues[-1] <= 4
        # The full coordinate commutator has precisely one growing and one shrinking direction.
        assert np.linalg.matrix_rank(coordinate) == 2
        assert np.array_equal(coordinate @ coordinate @ coordinate, coordinate)
        assert np.trace(coordinate) == 0
        flows.append(current)
        metrics.append(metric)

    # Equal quadratic forms iff equal at all e_i and all e_i + e_j.
    vectors = list(identity)
    vectors.extend(identity[i] + identity[j] for i in range(sites) for j in range(i))
    for w in vectors:
        minors = [wedge(w, current @ w) for current in flows]
        for i in range(sites):
            j = (i + 2) % sites
            assert minors[i][i, j] + minors[i - 1][i, j] == -w[i] ** 2

    generator = np.random.default_rng(217 + sites)
    smallest = np.inf
    for _ in range(200):
        w = derivative @ generator.normal(size=sites)
        angular_derivative = 0.
        for J, metric in zip(flows, metrics):
            denom = w @ metric @ w
            Jw = J @ w
            average = w @ metric @ Jw / denom
            variance = (Jw - average*w) @ metric @ (Jw - average*w) / denom
            angular_derivative += 2 * variance
        smallest = min(smallest, angular_derivative)
        assert angular_derivative >= 1 / (12 * sites)
    print(f"{sites} sites: exact stencil, projector and all minor coefficients pass; "
          f"least angular test {smallest:.4f}, certified lower bound {1/(12*sites):.5f}")



def certify_four_site_block(sites):
    identity, derivative, rows, _ = stencils(sites)
    readout = derivative[:4]
    fields = [np.outer(readout[:, i], identity[i, :4]) for i in range(4)]
    assert round(np.linalg.det(readout[:, :4])) == 1
    for i in range(4):
        assert np.array_equal(readout @ rows[i], fields[i] @ readout)
    rotations = [comm(fields[i], fields[i+1]) for i in range(3)]
    metrics = []
    for rotation in rotations:
        square = rotation @ rotation
        projectors = [(square+rotation)//2, (square-rotation)//2, np.eye(4, dtype=int)-square]
        metric = sum(part.T @ part for part in projectors)
        assert np.array_equal(rotation.T @ metric, metric @ rotation)
        assert all(np.array_equal(part @ part, part) for part in projectors)
        eigenvalues = np.linalg.eigvalsh(metric)
        assert eigenvalues[0] >= 1/3 and eigenvalues[-1] <= 4
        metrics.append(metric)
    basis = np.eye(4, dtype=int)
    vectors = list(basis) + [basis[i]+basis[j] for i in range(4) for j in range(i)]
    for w in vectors:
        left, middle, right = [wedge(w, rotation @ w) for rotation in rotations]
        recovered = np.array([left[0,2]+right[0,2], left[1,3]+middle[1,3],
                              middle[0,2]+right[0,2], left[1,3]+right[1,3]])
        assert np.array_equal(recovered, -w**2)
    print(f"{sites} sites: four-site readout, its metric bounds and all four squared minors pass")

def matter_basis(sites, max_degree):
    states = []
    for degree in range(max_degree + 1):
        for excitations in combinations_with_replacement(range(sites), degree):
            states.append(tuple(np.bincount(excitations, minlength=sites)))
    return states


def residual_matrix(sites, cutoff, coupling):
    # Actual scalar centers. Keep all output states through cutoff+2, including leakage.
    # The example spin row is the cyclic difference of commuting two-level lowerers.
    matter = matter_basis(sites, cutoff)
    targets = matter_basis(sites, cutoff + 2)
    indices = {state: idx for idx, state in enumerate(targets)}
    inclusion = eye(len(targets), len(matter), format="csr")
    spin_size = 2 ** sites
    spin_states = np.arange(spin_size)
    lowers = []
    for i in range(sites):
        source = spin_states[(spin_states & (1 << i)) != 0]
        target = source - (1 << i)
        lowers.append(coo_matrix((np.ones(len(source)), (target, source)),
                                  shape=(spin_size, spin_size)).tocsr())
    result = []
    for i in range(sites):
        row, column, value = [], [], []
        for index, state in enumerate(matter):
            for neighbor, sign in [((i + 1) % sites, 1), ((i - 1) % sites, -1)]:
                for step_i in [1, -1]:
                    for step_j in [1, -1]:
                        power = (state[i] + (step_i == 1)) * (state[neighbor] + (step_j == 1))
                        if power == 0:
                            continue
                        altered = list(state)
                        altered[i] += step_i
                        altered[neighbor] += step_j
                        row.append(indices[tuple(altered)])
                        column.append(index)
                        value.append(-coupling * step_i * sign * np.sqrt(power) / 2)
        centered = coo_matrix((value, (row, column)), shape=(len(targets), len(matter)))
        spin_row = lowers[(i + 1) % sites] - lowers[i]
        result.append(kron(spin_row, inclusion) + kron(eye(spin_size), centered))
    return vstack(result).tocsr()


if __name__ == "__main__":
    for length in (5, 6, 7, 11):
        certify_stencils(length)
        certify_four_site_block(length)
    previous = np.inf
    for degree in (0, 1, 2, 3):
        residual = residual_matrix(5, degree, coupling=1.0)
        gram = (residual.T @ residual).tocsr()
        lowest = eigsh(gram, k=1, which="SA", return_eigenvectors=False,
                       v0=np.random.default_rng(42).normal(size=gram.shape[0]), tol=3e-10)[0]
        assert 1e-5 < lowest <= previous + 1e-8
        previous = lowest
        print(f"5-site, one spin per site, scalar input degree ≤ {degree}: "
              f"lowest squared residual {lowest:.9f}")
