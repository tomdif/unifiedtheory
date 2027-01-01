"""Enclose the minimizing commutator coefficient on the 5 x 4 x 3 x 4 buffer.

NumPy and SciPy generate candidates for a finite linear system.
The bounds on the candidates, the infinite-volume remainder, and the final
interval tests use integer arithmetic and fractions.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb

import numpy as np
from scipy.linalg import solve


def planar_walk_count(steps, x, y):
    """Count simple square-lattice paths in the two diagonal coordinates."""
    if (steps + x + y) % 2 or max(abs(x+y), abs(x-y)) > steps:
        return 0
    return comb(steps, (steps+x+y)//2) * comb(steps, (steps+x-y)//2)


def four_dimensional_walk(steps, x, y):
    count = sum(
        comb(steps, k) * planar_walk_count(k, x, y)
        * planar_walk_count(steps-k, 0, 0)
        for k in range(steps+1)
    )
    return Fraction(count, 8**steps)


def bulk_cross_interval(order=90):
    partial = sum(
        four_dimensional_walk(n, 0, 0) - 2*four_dimensional_walk(n, 1, 0)
        + four_dimensional_walk(n, 1, 1)
        for n in range(2*order)
    ) / 8
    tail = four_dimensional_walk(2*order, 0, 0) / 2
    return partial, partial+tail


def step(vertex, axis):
    return tuple(coordinate + (direction == axis)
                 for direction, coordinate in enumerate(vertex))


def finite_matrices():
    vertices = product(range(5), range(4), range(3))
    edges = {edge: index for index, edge in enumerate(product(vertices, range(3)))}
    faces = []
    marked = {}
    for vertex in product(range(-1, 5), range(-1, 4), range(-1, 3)):
        for i, j in combinations(range(3), 2):
            boundary = (((vertex, i), 1), ((step(vertex, i), j), 1),
                        ((step(vertex, j), i), -1), ((vertex, j), -1))
            row = np.zeros(180, dtype=int)
            for edge, sign in boundary:
                if edge in edges:
                    row[edges[edge]] = sign
            if row.any():
                if vertex == (1, 1, 1):
                    marked[i, j] = row
                faces.append(row)
    assert len(edges) == 180 and len(faces) == 274
    curl = np.asarray(faces)
    time = (2*np.eye(4, dtype=int) - np.eye(4, k=1, dtype=int)
            - np.eye(4, k=-1, dtype=int))
    hessian = np.kron(np.eye(4, dtype=int), curl.T @ curl)
    hessian += np.kron(time, np.eye(180, dtype=int))
    rhs_rows = np.column_stack([marked[0, 1], marked[0, 2]])
    return hessian, rhs_rows


def coefficient_interval(hessian, rhs_rows, time, bulk):
    rhs = np.zeros((720, 2), dtype=int)
    rhs[180*time:180*(time+1)] = rhs_rows
    scale = 10**10
    candidate = np.rint(solve(hessian, rhs, assume_a="pos") * scale)
    candidate = np.vectorize(int, otypes=[object])(candidate)
    # These object-arrays multiply arbitrary-precision Python integers.
    residual = scale*rhs.astype(object) - hessian.astype(object) @ candidate
    max_residual = int(np.max(np.abs(residual)))
    # lambda_min(H)>1/3, sqrt(720)<27, and each target incidence has norm 2.
    entry_error = Fraction(2*3*27*max_residual, scale)
    product_matrix = rhs.T.astype(object) @ candidate
    diagonal = [Fraction(1, 2)-Fraction(product_matrix[k, k], scale)
                for k in range(2)]
    cross_low = bulk[0] - Fraction(product_matrix[0, 1], scale) - entry_error
    cross_high = bulk[1] - Fraction(product_matrix[0, 1], scale) + entry_error
    assert min(diagonal) > entry_error
    cross_abs_max = max(abs(cross_low), abs(cross_high))
    cross_abs_min = (0 if cross_low <= 0 <= cross_high
                     else min(abs(cross_low), abs(cross_high)))
    low = (diagonal[0]-entry_error)*(diagonal[1]-entry_error)-cross_abs_max**2
    high = (diagonal[0]+entry_error)*(diagonal[1]+entry_error)-cross_abs_min**2
    return 12*low, 12*high


def main():
    bulk = bulk_cross_interval()
    hessian, rhs_rows = finite_matrices()
    bounds = [("0.00204509", "0.00204555"), ("0.00012047", "0.00012055")]
    for time, (low_text, high_text) in enumerate(bounds):
        low, high = coefficient_interval(hessian, rhs_rows, time, bulk)
        assert Fraction(low_text) < low <= high < Fraction(high_text)
        print(f"Time {time+1} and {4-time}: "
              f"{low_text} < limiting mean coefficient < {high_text}")


if __name__ == "__main__":
    main()
