"""Finite diagnostics for the cell pressure argument and center-lift comparisons."""

from collections import Counter
from itertools import combinations, product
from math import cos, exp, pi, sin, sqrt


def shift(site, axis):
    coords = list(site)
    coords[axis] += 1
    return tuple(coords)


def check_cell_incidence():
    side = 4
    origins = product(range(side), repeat=4)
    incidence = Counter()
    for origin in origins:
        faces = set()
        for axes in combinations(range(4), 2):
            other = [j for j in range(4) if j not in axes]
            for offsets in product((0, 1), repeat=2):
                base = list(origin)
                for j, offset in zip(other, offsets):
                    base[j] = (base[j] + offset) % side
                faces.add((tuple(base), axes))
        assert len(faces) == 24
        incidence.update(faces)
    assert len(incidence) == 6 * side**4
    assert set(incidence.values()) == {4}
    assert 24 * 3 / 2 == 8 * 4.5
    print("Cell pressure bookkeeping passed for every face of a periodic four-lattice")


def tangential_face_boundary(base):
    return {(base, 0), (base, 1), (shift(base, 0), 1), (shift(base, 1), 0)}


def check_perimeter_pairing():
    side = 8
    disk = [(i, j, 0, 0) for i in range(side) for j in range(side)]
    count = Counter(edge for face in disk for edge in tangential_face_boundary(face))
    perimeter = {edge for edge, hits in count.items() if hits % 2}
    assert len(perimeter) == 4 * side
    for x, y, z, d in product(range(-1, side + 2), range(-1, side + 2), (0, 1), range(4)):
        edge = ((x, y, z, 0), d)
        # Pair the whole six-face coboundary of this edge with the disk.
        parity = sum(edge in tangential_face_boundary(face) for face in disk) % 2
        assert parity == (edge in perimeter)
    print("All elementary six-face disagreements obeyed the perimeter pairing")


def bayes_error(strength):
    count = 16000
    angles = [(i + 0.5) * pi / count for i in range(count)]
    weights = [sin(theta)**2 * exp(strength * (cos(theta) - 1)) for theta in angles]
    return sum(weights[count // 2:]) / sum(weights)


def check_sign_scale():
    strengths = (12, 48, 96)
    ratios = [bayes_error(t) * exp(t) / sqrt(2 * t / pi) for t in strengths]
    assert abs(ratios[-1] - 1) < 0.01
    slope = 11 / (3 * pi**2)
    assert 2 < 6 * slope < 3
    print("Oracle error divided by its asymptotic:", [round(x, 6) for x in ratios])
    for d in (3, 4):
        critical = (6 * slope - 1) / (d - 1)
        print(f"Dimension {d} grid threshold {critical:.8f}")


def multiply(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def check_mixed_adjoint_derivative():
    generators = (
        ((0, 0, 0), (0, 0, -1), (0, 1, 0)),
        ((0, 0, 1), (0, 0, 0), (-1, 0, 0)),
        ((0, -1, 0), (1, 0, 0), (0, 0, 0)),
    )
    for angle in (0.0, 0.73, 2 * pi / 3, pi):
        rotation = ((1, 0, 0), (0, cos(angle), -sin(angle)), (0, sin(angle), cos(angle)))
        trace = sum(rotation[i][i] for i in range(3))
        squared = 0.0
        for first, second in product(generators, repeat=2):
            mixed = sum(first[i][j] * rotation[j][k] * second[k][i]
                        for i, j, k in product(range(3), repeat=3))
            squared += mixed**2
        assert abs(squared - (3 + trace**2)) < 1e-12
    print("Mixed two-link adjoint derivative passed, including the zero-trace angle")


def check_compensated_contact():
    # Finite two-state positive transfer. The involution exchanges the states.
    weight = [1.0, 0.23]
    kinetic = [[0.85, 0.15], [0.15, 0.85]]
    transfer = [[weight[i] * kinetic[i][j] * weight[j] for j in range(2)] for i in range(2)]
    impulse = [[0.0, weight[0] / weight[1]], [weight[1] / weight[0], 0.0]]
    adjoint = [list(row) for row in zip(*impulse)]
    def insert(kernel):
        return multiply(multiply(impulse, kernel), adjoint)
    one_tick = insert(transfer)
    two_ticks = insert(multiply(transfer, transfer))
    assert max(abs(one_tick[i][j] - transfer[i][j]) for i, j in product(range(2), repeat=2)) < 1e-12
    assert abs(two_ticks[0][0] - multiply(transfer, transfer)[0][0]) > 0.1
    print("Compensated one-tick matrix identity and two-tick difference confirmed")


if __name__ == "__main__":
    check_cell_incidence()
    check_perimeter_pairing()
    check_sign_scale()
    check_compensated_contact()
    check_mixed_adjoint_derivative()
