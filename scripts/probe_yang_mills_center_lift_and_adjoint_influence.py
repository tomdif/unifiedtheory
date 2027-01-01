"""Finite checks for the center-switch cochains and the adjoint-link response."""

from itertools import combinations, product
from math import cos, erf, exp, pi, sin, sqrt

import numpy as np
from scipy.special import ive, roots_legendre


def cells(side, degree):
    for axes in combinations(range(4), degree):
        lengths = [side if i in axes else side + 1 for i in range(4)]
        for base in product(*(range(length) for length in lengths)):
            yield base, axes


def on_boundary(cell, side):
    base, axes = cell
    return any(base[i] in (0, side) for i in range(4) if i not in axes)


def facets(cell):
    base, axes = cell
    for axis in axes:
        sub_axes = tuple(i for i in axes if i != axis)
        yield base, sub_axes
        shifted = list(base)
        shifted[axis] += 1
        yield tuple(shifted), sub_axes


def coboundary(basis_from, basis_to):
    indices = {cell: i for i, cell in enumerate(basis_from)}
    cols = [0] * len(basis_from)
    for j, cell in enumerate(basis_to):
        for face in facets(cell):
            if face in indices:
                cols[indices[face]] |= 1 << j
    return cols


def echelon(columns):
    basis = {}
    for x in columns:
        while x:
            pivot = x.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return tuple(basis.values())


def image_masks(basis):
    masks = [0]
    for column in basis:
        masks.extend([x ^ column for x in masks])
    return masks


def check_topology():
    for side in (1, 2, 3):
        for relative in (False, True):
            bases = [
                [cell for cell in cells(side, k) if not relative or not on_boundary(cell, side)]
                for k in range(4)
            ]
            ranks = [len(echelon(coboundary(bases[k], bases[k + 1]))) for k in range(3)]
            for degree in (1, 2):
                assert len(bases[degree]) == ranks[degree - 1] + ranks[degree]
    print("Absolute and relative H1 and H2 vanish on each of three finite four-balls.")


def check_component_deletion():
    edges, faces, cubes = [list(cells(1, k)) for k in (1, 2, 3)]
    columns = coboundary(edges, faces)
    masks = image_masks(echelon(columns))
    assert len(masks) == 2**17
    mask_set = set(masks)
    face_index = {face: i for i, face in enumerate(faces)}
    adjacent = [0] * len(faces)
    for cube in cubes:
        indices = [face_index[face] for face in facets(cube)]
        cube_mask = sum(1 << i for i in indices)
        for i in indices:
            adjacent[i] |= cube_mask

    # Exact enumeration of all face-sign arrays modulo vertex gauge.
    # Mixed signed host weights exercise the frustrated case as well.
    beta = 0.71
    host = np.random.default_rng(157).uniform(-1, 1, len(faces))
    masks_array = np.array(masks, dtype=np.int64)
    energy = np.zeros(len(masks))
    for i, coupling in enumerate(host):
        energy += coupling * (1 - 2 * ((masks_array >> i) & 1))
    probabilities = np.exp(beta * energy)
    probabilities /= probabilities.sum()
    probability = dict(zip(masks, probabilities))

    # The star of an edge is a closed, connected component in this box.
    component = columns[0]
    neighbors = 0
    for i in range(len(faces)):
        if component & (1 << i):
            neighbors |= adjacent[i]
    event = [mask for mask in masks if mask & neighbors == component]
    images = [mask ^ component for mask in event]
    assert len(event) > 1 and len(set(images)) == len(event)
    assert all(mask in mask_set for mask in images)
    cost = exp(-2 * beta * sum(host[i] for i in range(len(faces)) if component & (1 << i)))
    event_mass = sum(probability[mask] for mask in event)
    image_mass = sum(probability[mask] for mask in images)
    assert np.isclose(event_mass, cost * image_mass, rtol=2e-12, atol=0)
    assert event_mass <= min(1, cost) + 1e-14
    print(f"Frustrated sign deletion identity on {len(masks):,} box face arrays.")


def projected_density(beta, vector, theta, polar):
    length = np.linalg.norm(vector)
    concentration = beta * length
    # Haar on S^3 gives Z(k)=2 I_1(k)/k. The quotient averages the
    # densities at q and -q. Exponential scaling avoids overflow.
    log_z = concentration + np.log(2 * ive(1, concentration) / concentration)
    dot = vector[0] * np.cos(theta) + vector[1] * np.sin(theta) * polar
    arg = beta * dot
    return np.exp(np.logaddexp(arg, -arg) - np.log(2.0) - log_z)


def projected_tv(beta, s):
    # q=(cos(theta), sin(theta)*omega) on the positive hemisphere,
    # with omega uniform on S^2, so its first component is uniform.
    nodes, weights = roots_legendre(420)
    theta = (pi / 4 * (1 + nodes))[:, None]
    theta_weights = (weights * np.sin(theta[:, 0]) ** 2)[:, None]
    polar, polar_weights = roots_legendre(190)
    haar = theta_weights * (polar_weights / 2)
    shift = s / sqrt(beta)
    old = projected_density(beta, (6, 0), theta, polar)
    new = projected_density(beta, (5 + cos(shift), sin(shift)), theta, polar)
    assert abs(np.sum(haar * old) - 1) < 1e-9
    assert abs(np.sum(haar * new) - 1) < 1e-9
    return np.sum(haar * abs(new - old)) / 2


def check_exact_star_mixture():
    # A complex consisting of the six faces containing e has a private
    # edge on each face. Its exterior lifts give six independent signs
    # before weighting, so one can integrate their sum exactly.
    beta = 8
    angles = np.array([0.00, 0.05, -0.11, 0.09, 0.02, 0.16])
    staples = np.stack((np.cos(angles), np.sin(angles)), axis=1)
    points = np.stack((np.cos(angles + 0.22), np.sin(angles + 0.22)), axis=1)
    fields = np.array(list(product((-1, 1), repeat=6))) @ staples
    sign_sum = np.exp(beta * (points @ fields.T)).mean(axis=1)
    factorized = np.cosh(beta * (points @ staples.T)).prod(axis=1)
    assert np.allclose(sign_sum, factorized, rtol=2e-14)
    kappa = beta * np.linalg.norm(fields, axis=1)
    normalizers = 2 * ive(1, kappa) * np.exp(kappa) / kappa
    incoherent_fraction = normalizers[1:-1].sum() / normalizers.sum()
    assert incoherent_fraction < 1e-5
    print(f"Six-face free Wilson star: incoherent sign weight={incoherent_fraction:.3g}.")


def check_one_link_limit():
    for s in (1, 3):
        target = erf(abs(s) / (4 * sqrt(3)))
        values = [projected_tv(beta, s) for beta in (16, 64, 256, 1024, 4096)]
        assert abs(values[-1] - target) < 4e-4
        assert abs(values[-1] - target) < abs(values[0] - target)
        print(f"s={s}: final projected TV={values[-1]:.6f}, Gaussian limit={target:.6f}")


if __name__ == "__main__":
    check_topology()
    check_component_deletion()
    check_exact_star_mixture()
    check_one_link_limit()
