"""Finite cubical-complex and positive-kernel checks for Wilson boundary screening."""

from itertools import combinations, product

import numpy as np


def cells(dims, periodic, degree):
    for axes in combinations(range(len(dims)), degree):
        ranges = [range(n + int(i not in axes and i not in periodic)) for i, n in enumerate(dims)]
        for base in product(*ranges):
            yield base, axes


def faces(cell, dims, periodic):
    base, axes = cell
    for i in axes:
        sub = tuple(j for j in axes if j != i)
        yield base, sub
        other = list(base)
        other[i] += 1
        if i in periodic:
            other[i] %= dims[i]
        yield tuple(other), sub


def incidence(src, dst, dims, periodic):
    rows = {cell: i for i, cell in enumerate(src)}
    images = [0] * len(src)
    for j, cell in enumerate(dst):
        for face in faces(cell, dims, periodic):
            if face in rows:
                images[rows[face]] ^= 1 << j
    return images


def reduce_bits(value, pivots):
    while value:
        i = value.bit_length() - 1
        if i not in pivots:
            break
        value ^= pivots[i]
    return value


def echelon(columns):
    pivots = {}
    for column in columns:
        rem = reduce_bits(column, pivots)
        if rem:
            pivots[rem.bit_length() - 1] = rem
    return pivots


def cohomology(dims, periodic, keep, relative, degree):
    bases = [[c for c in cells(dims, periodic, k) if keep(c) and not relative(c)]
             for k in (degree - 1, degree, degree + 1)]
    before = echelon(incidence(bases[0], bases[1], dims, periodic))
    after = echelon(incidence(bases[1], bases[2], dims, periodic))
    return len(bases[1]) - len(before) - len(after)


def on_wall(cell, lo, hi):
    base, axes = cell
    return any(base[i] in (lo[i], hi[i]) for i in range(len(base)) if i not in axes)


def in_box(cell, lo, hi):
    base, axes = cell
    return all(lo[i] <= base[i] and base[i] + int(i in axes) <= hi[i] for i in range(len(base)))


def check_spatial_ports():
    dims = (2, 4, 4, 2)
    zeros = (0,) * 4

    def kept(cell):
        base, axes = cell
        if not on_wall(cell, zeros, dims):
            return False
        time_face = 3 not in axes and base[3] in (0, dims[3])
        open_prism = 0 in axes and all(i in axes or base[i] % 2 for i in (1, 2))
        return not (time_face and open_prism)

    assert cohomology(dims, set(), kept, lambda _: False, 1) == 0
    print("H1=0 on the separating surface with 16 touching prism ports.")


def check_time_collar():
    dims, per = (3, 3, 3, 2), {0, 1, 2}
    all_cells = lambda _: True

    def end(cell):
        return 3 not in cell[1] and cell[0][3] in (0, dims[3])

    def ribbons(cell):
        x, axes = cell
        return any(all(i == j or (i not in axes and x[i] == 0) for i in range(3))
                   for j in range(3))

    assert cohomology(dims, per, all_cells, end, 2) == 3
    assert cohomology(dims, per, all_cells, lambda c: end(c) or ribbons(c), 2) == 0
    edge_basis = [c for c in cells(dims, per, 1) if not end(c)]
    face_basis = [c for c in cells(dims, per, 2) if not end(c)]
    twist = [c for c in cells(dims, per, 1)
             if c[1] == (0,) and c[0][0] == 2 and c[0][3] == 0]
    rhs = 0
    for col in incidence(twist, face_basis, dims, per):
        rhs ^= col
    assert reduce_bits(rhs, echelon(incidence(edge_basis, face_basis, dims, per))) != 0
    print("Time collar: three relative classes, explicit winding obstruction, zero classes with ribbons.")


def check_box_switch():
    dims, per = (4,) * 4, set()
    lo, hi = (1,) * 4, (3,) * 4
    inner = lambda c: in_box(c, lo, hi) and on_wall(c, lo, hi)
    outer = lambda c: on_wall(c, (0,) * 4, dims)
    shell = lambda c: not in_box(c, lo, hi) or inner(c)
    is_side = lambda c: inner(c) or outer(c)
    assert cohomology(dims, per, shell, is_side, 2) == 0
    edges = [c for c in cells(dims, per, 1) if shell(c)]
    face_basis = [c for c in cells(dims, per, 2) if shell(c)]
    face_idx = {c: j for j, c in enumerate(face_basis)}
    cols = incidence(edges, face_basis, dims, per)
    rng = np.random.default_rng(17)
    vertex_sign = {v: rng.integers(2) for v in cells(dims, per, 0)}
    flips = {((1, 1, 1, 1), (0,)), ((0, 4, 4, 4), (0,))}
    eps = []
    for cell in edges:
        v, w = faces(cell, dims, per)
        eps.append(int(vertex_sign[v] ^ vertex_sign[w] ^ (cell in flips)))
    disagreement = 0
    inner_extension = 0
    for i, cell in enumerate(edges):
        if eps[i]:
            disagreement ^= cols[i]
            if inner(cell):
                inner_extension ^= cols[i]
    adjacent = {}
    for cube in cells(dims, per, 3):
        if not shell(cube):
            continue
        local = [face_idx[c] for c in faces(cube, dims, per) if disagreement & (1 << face_idx[c])]
        assert len(local) % 2 == 0
        for i in local:
            adjacent.setdefault(i, set()).update(local)
    selected = {i for i in adjacent if inner(face_basis[i])}
    active = list(selected)
    while active:
        new = adjacent[active.pop()] - selected
        selected.update(new)
        active.extend(new)
    assert selected and all(not outer(face_basis[i]) for i in selected)
    assert len(selected) < len(adjacent)
    component = sum(1 << i for i in selected)
    assert reduce_bits(component ^ inner_extension,
                       echelon([col for cell, col in zip(edges, cols) if not is_side(cell)])) == 0
    prices = rng.integers(-9, 10, len(face_basis))
    assert sum(prices[i] + (-1 if disagreement & (1 << i) else 1) * prices[i] for i in selected) == 0
    print("Box collar: relative primitive exists with exact inner signs and zero outer values.")


def diameter(kernel):
    log_kernel = np.log(kernel)
    return max(np.ptp(a - b) for a in log_kernel for b in log_kernel)


def check_wings():
    rng = np.random.default_rng(19)
    for _ in range(25):
        # A central law over paired ports and an additional sign, with
        # a completely unrestricted positive density before the wings.
        center = np.exp(rng.normal(size=(4, 3, 2)))
        left = np.exp(rng.normal(size=(4, 5)))
        right = np.exp(rng.normal(size=(3, 6)))
        first = center * left[:, 1, None, None] * right[None, :, 2, None]
        other = center * left[:, 4, None, None] * right[None, :, 5, None]
        first /= first.sum()
        other /= other.sum()
        bound = diameter(left) + diameter(right)
        assert np.ptp(np.log(first / other)) <= bound + 1e-12
        assert abs(first - other).sum() / 2 <= -np.expm1(-bound) + 1e-12
    print("All 25 central sign/port examples obey the two-wing TV comparison.")


if __name__ == "__main__":
    check_box_switch()
    check_time_collar()
    check_spatial_ports()
    check_wings()
