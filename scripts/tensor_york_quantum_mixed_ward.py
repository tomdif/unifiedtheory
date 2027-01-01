"""Quantum mixed normal-clock terms in an unreduced geometric regulator.

Two varying coordinate directions and a homogeneous third have a general
rotated anisotropic three-metric. The scalar springs and momenta are actual
oscillator matrices. Low-occupation matrix elements avoid the cutoff at the
top of each oscillator ladder. All clocks use signed linear combinations of
positive laboratory rates.
"""

from functools import reduce
from itertools import product

import numpy as np
from scipy import sparse as sp


def rods(y, shear):
    angle = 0.43
    rotation = np.array([[np.cos(angle), -np.sin(angle), 0],
                         [np.sin(angle), np.cos(angle), 0], [0, 0, 1]])
    eig = np.stack([np.exp(2 * shear), np.exp(-2 * shear), np.ones_like(shear)], axis=-1)
    metric = np.einsum("ac,...c,bc->...ab", rotation, eig, rotation)
    metric *= np.exp(4 * y)[..., None, None]
    volume = np.sqrt(np.linalg.det(metric))
    stiffness = volume[..., None, None] * np.linalg.inv(metric)
    return volume, stiffness


def peak(matrix):
    return np.max(abs(matrix.data), initial=0)


def quantum_test():
    # Each geometric site may jump in local log size or local traceless strain.
    # The four matter sites form a periodic 2 by 2 plaquette, spacing one.
    sites = list(product(range(2), repeat=2))
    neighbors = [[sites.index(((i + 1) % 2, j)), sites.index((i, (j + 1) % 2))]
                 for i, j in sites]
    levels = 5
    eye = sp.eye(levels, format="csr")
    ann = sp.diags(np.sqrt(np.arange(1, levels)), offsets=1, format="csr")
    def embed(op, site):
        return reduce(lambda a, b: sp.kron(a, b, format="csr"),
                      [op if j == site else eye for j in range(4)])

    x = [embed((ann + ann.T) / np.sqrt(2), i) for i in range(4)]
    p = [embed(1j * (ann.T - ann) / np.sqrt(2), i) for i in range(4)]
    grad = [[x[j] - x[i] for j in near] for i, near in enumerate(neighbors)]
    y = np.array([.11, -.073, .027, .081])
    shear = np.array([-.19, .10, .09, -.05])
    volume, spring = rods(y, shear)
    n = np.array([.74, .92, 1.21, 1.08])
    m = np.array([.90, 1.15, .78, 1.23])

    def hmat(profile, v, s):
        total = 0
        for i in range(4):
            energy = p[i] @ p[i] / v[i] + .49 * v[i] * (x[i] @ x[i])
            for a, b in product(range(2), repeat=2):
                energy += s[i, a, b] * (grad[i][a] @ grad[i][b])
            total += .5 * profile[i] * energy
        return total

    hn = hmat(n, volume, spring)
    hm = hmat(m, volume, spring)
    direct_matter = (hn @ hm - hm @ hn) / 1j
    # Compute the spatial readout independently from each clamped spring's
    # reversible force and the reciprocal inertia of the arriving site.
    shift = [0 * x[i] for i in range(4)]
    for r in range(4):
        for a, i in enumerate(neighbors[r]):
            tension = sum(spring[r, a, b] * grad[r][b] for b in range(2))
            shift[i] += (m[i] * n[r] - n[i] * m[r]) * tension / volume[i]
    readout = sum((p[i] @ shift[i] + shift[i] @ p[i]) / 2 for i in range(4))
    low = np.array([i for i, occ in enumerate(product(range(levels), repeat=4))
                    if sum(occ) <= 2])
    current_error = peak((direct_matter - readout)[low][:, low])
    current_scale = peak(readout[low][:, low])
    assert current_error < 3e-13 and current_scale > .2

    mixed_error = 0.
    transition_scales = []
    for r in range(4):
        for axis, base, coeff in (("volume", y, -1/96), ("shear", shear, 1/8)):
            moved = base.copy()
            step = .15
            moved[r] += step
            v2, s2 = rods(moved, shear) if axis == "volume" else rods(y, moved)
            # Symmetric observation of V^{-1/2}[p_s^2/8-p_y^2/96]V^{-1/2}.
            # The off-diagonal of the two-level momentum-square is -1/step^2.
            jump = -coeff / (step**2 * np.sqrt(volume[r] * v2[r]))
            d_n = hmat(n, v2, s2) - hn
            d_m = hmat(m, v2, s2) - hm
            cross = jump * (n[r] * d_m - m[r] * d_n)
            mixed_error = max(mixed_error, peak(cross))
            transition_scales.append(abs(jump) * peak(d_m))
    assert mixed_error < 2e-13 and min(transition_scales) > .1

    # Two positive reflection-symmetric weights on a single edge with identical
    # uniform-time energies. The midpoint product assigns a neighboring lapse
    # to part of the stiffness changed by a local conformal move.
    i, j = 0, neighbors[0][0]
    changed = y.copy()
    changed[i] += .15
    v2, s2 = rods(changed, shear)
    jump = 1 / (96 * .15**2 * np.sqrt(volume[i] * v2[i]))
    stretch2 = grad[i][0] @ grad[i][0]
    def bond(profile, s, midpoint):
        if midpoint:
            weight = (profile[i] + profile[j]) * (s[i, 0, 0] + s[j, 0, 0]) / 8
        else:
            weight = (profile[i] * s[i, 0, 0] + profile[j] * s[j, 0, 0]) / 4
        return weight * stretch2

    def mixed_bond(midpoint):
        return jump * (n[i] * (bond(m, s2, midpoint) - bond(m, spring, midpoint))
                       - m[i] * (bond(n, s2, midpoint) - bond(n, spring, midpoint)))

    paired = mixed_bond(False)
    midpoint = mixed_bond(True)
    expected = jump * (n[i] * m[j] - m[i] * n[j]) * (s2[i, 0, 0] - spring[i, 0, 0]) / 8
    pair = np.ravel_multi_index(tuple(int(r in (i, j)) for r in range(4)), (levels,) * 4)
    # <1_i,1_j|(x_j-x_i)^2|0>=-1. A metric-only term has zero here.
    assert peak(paired) < 1e-13 and peak(midpoint - expected * stretch2) < 1e-13
    assert abs(midpoint[pair, 0] + expected) < 1e-13 and abs(expected) > .002
    print(f"Direct matter current error {current_error:.3g}, signal {current_scale:.6f}")
    print(f"Mixed block error {mixed_error:.3g}, single-route signal "
          f"{min(transition_scales):.5f} to {max(transition_scales):.5f}")
    print(f"Vacuum to occupied pair, local geometry flip: paired {paired[pair,0]:.3g}, "
          f"midpoint {midpoint[pair,0]:.10f}")


def smooth_grid(size):
    a = 2 * np.pi / size
    x, y = np.meshgrid(a * np.arange(size), a * np.arange(size), indexing="ij")
    v, spring = rods(.13 * np.sin(x + y), .21 * np.cos(x - y))
    n = 1 + .19 * np.cos(x)
    m = 1 + .23 * np.sin(y)
    field = np.sin(x - 2*y)
    gradients = [(np.roll(field, -1, axis=b) - field) / a for b in range(2)]
    measured = np.zeros_like(field)
    for axis in range(2):
        tension = sum(spring[..., axis, b] * gradients[b] for b in range(2))
        measured += ((m * np.roll(n, 1, axis=axis) - n * np.roll(m, 1, axis=axis))
                     * np.roll(tension, 1, axis=axis) / (a * v))
    covector = np.stack([m * .19 * np.sin(x), n * .23 * np.cos(y)], axis=-1)
    dfield = np.cos(x - 2*y)[..., None] * np.array([1, -2])
    target = np.einsum("...a,...ab,...b->...", covector, spring[..., :2, :2], dfield) / v
    return np.max(abs(measured - target))


if __name__ == "__main__":
    quantum_test()
    errors = [smooth_grid(n) for n in (32, 64, 128, 256)]
    print("Smooth metric shift, maximum grid errors", np.array(errors))
    assert errors[-2] / errors[-1] > 1.95 and errors[-1] < .06
