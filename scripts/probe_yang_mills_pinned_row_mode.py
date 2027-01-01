"""Check the rooted-box curl and Gaussian Rayleigh quotient for the row probe."""
from itertools import product
from math import pi, sin

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import lsqr


def shift(site, axis, step):
    point = list(site)
    point[axis] += step
    return tuple(point)


def check_box(side):
    sites = list(product(range(side), repeat=4))
    edges = [(site, axis) for site in sites for axis in range(4)]
    index = {edge: j for j, edge in enumerate(edges)}
    faces = set()
    for site, axis in edges:
        for transverse in range(4):
            if transverse != axis:
                directions = tuple(sorted((axis, transverse)))
                faces.add((site, directions))
                faces.add((shift(site, transverse, -1), directions))

    rows, columns, entries = [], [], []
    for i, (site, (mu, nu)) in enumerate(sorted(faces)):
        oriented = [
            ((site, mu), 1), ((shift(site, mu, 1), nu), 1),
            ((shift(site, nu, 1), mu), -1), ((site, nu), -1),
        ]
        for edge, coefficient in oriented:
            if edge in index:
                rows.append(i)
                columns.append(index[edge])
                entries.append(coefficient)
    curl = coo_matrix((entries, (rows, columns)),
                      shape=(len(faces), len(edges))).tocsr()
    assert np.all(np.asarray(curl.power(2).sum(axis=0)).ravel() == 6)
    theta = pi / (side + 1)
    trial = np.array([
        np.prod([sin(theta * (y + 1)) for y in site[1:]]) if axis == 0 else 0.
        for site, axis in edges
    ])
    weights = np.array([
        min(min(x + 1, side - x) for x in site) / side for site, _ in edges
    ])
    norm_sq = trial @ trial
    curl_sq = np.linalg.norm(curl @ trial) ** 2
    assert np.isclose(norm_sq, side * ((side + 1) / 2) ** 3)
    assert np.isclose(curl_sq, 12 * sin(theta / 2) ** 2 * norm_sq)

    free_vertices = product(range(1, side), repeat=4)
    forest = {index[(shift(vertex, 0, -1), 0)] for vertex in free_vertices}
    columns = [j for j in range(len(edges)) if j not in forest]
    # Minimum-norm y for D* y=u on the gauge slice has squared norm Var(u.X).
    system = curl[:, columns].T
    rhs = trial[columns]
    dual = lsqr(system, rhs, atol=1e-12, btol=1e-12,
                iter_lim=20*len(edges))[0]
    assert np.linalg.norm(system @ dual - rhs) < 1e-8 * np.linalg.norm(rhs)
    variance = dual @ dual
    assert variance >= (1-1e-9) * norm_sq ** 2 / curl_sq
    numerator = weights @ (trial ** 2) / 6
    measured = side ** 2 * numerator / variance
    envelope = side ** 2 * numerator * curl_sq / norm_sq ** 2
    upper = side * (side + 2) / 2 * sin(theta / 2) ** 2
    assert measured <= envelope + 1e-9 and envelope <= upper + 1e-9
    assert upper < pi ** 2 / 8 < 5 / 4
    print(f"L={side}  Gaussian row={measured:.6f}  "
          f"weighted bound={envelope:.6f}  row bound={upper:.6f}")


if __name__ == "__main__":
    for size in (4, 6, 8):
        check_box(size)
