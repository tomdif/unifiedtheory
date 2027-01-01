"""Compare the six moving-interval variations with a curvature integral at finite wavelength."""
from itertools import product

import numpy as np
from numpy.polynomial.legendre import leggauss

from tensor_triangle_observers import observers


def gauss_unit(order):
    nodes, weights = leggauss(order)
    return (nodes + 1) / 2, weights / 2


TRIANGLE = np.array([[1/np.sqrt(3), 0], [-.5/np.sqrt(3), .5], [-.5/np.sqrt(3), -.5]])
AREA = np.sqrt(3) / 4
MASS = 3 * AREA / 4


def curvature_nodes(order=14):
    """Positive quadrature, affine radial coordinates on each of four subtriangles."""
    nodes, weights = gauss_unit(order)
    s, t = np.meshgrid(nodes, nodes, indexing="ij")
    quadrature = np.outer(weights, weights) * s * AREA / 2
    mids = (TRIANGLE + np.roll(TRIANGLE, -1, axis=0)) / 2
    patches = [(mids[0], mids[1], mids[2], 1)]
    for i in range(3):
        patches.append((TRIANGLE[i], mids[i], mids[(i-1) % 3], s))
    positions, measures = [], []
    for a, b, c, weight in patches:
        boundary = b + t[..., None] * (c-b)
        positions.extend((a + s[..., None] * (boundary-a)).reshape(-1, 2))
        measures.extend((quadrature * weight).ravel())
    return np.array(positions), np.array(measures)


def segment(x, y, k, metric):
    edge = y - x
    phase = edge @ k
    strain = np.einsum("...i,ij,...j->...", edge, metric, edge)
    center_phase = np.exp(1j * ((x+y)/2 @ k))
    interval = strain * center_phase * np.sinc(phase/(2*np.pi))
    connection = 1j * (phase[..., None] * (edge @ metric) - strain[..., None] * k/2)
    midpoint_shift = connection * (center_phase * np.sinc(phase/(4*np.pi))**2 / 8)[..., None]
    return interval, midpoint_shift


def six_interval_turn(vertices, k, metric):
    end = np.roll(vertices, -1, axis=-2)
    outer, shift = segment(vertices, end, k, metric)
    mids = (vertices + end) / 2
    other = np.roll(mids, -1, axis=-2)
    inner, _ = segment(mids, other, k, metric)
    moving = 2*np.sum((other-mids)*(np.roll(shift, -1, axis=-2)-shift), axis=-1)
    return 4/np.sqrt(3) * np.sum(inner + moving - outer/4, axis=-1)


def angular_triangles(k):
    """Haar integral with the polar axis along k; azimuth enters the strain quadratically."""
    axis = k / np.linalg.norm(k)
    seed = np.eye(3)[np.argmin(abs(axis))]
    x_axis = np.cross(seed, axis)
    x_axis /= np.linalg.norm(x_axis)
    y_axis = np.cross(axis, x_axis)
    polar, weights = leggauss(14)
    azimuth = np.arange(5)*2*np.pi/5
    twist = np.arange(24)*2*np.pi/24
    z, az, spin = np.broadcast_arrays(polar[:, None, None], azimuth[None, :, None],
                                       twist[None, None, :])
    radial = np.cos(az)[..., None]*x_axis + np.sin(az)[..., None]*y_axis
    tangent = -np.sin(az)[..., None]*x_axis + np.cos(az)[..., None]*y_axis
    meridian = z[..., None]*radial - np.sqrt(1-z*z)[..., None]*axis
    first = np.cos(spin)[..., None]*meridian + np.sin(spin)[..., None]*tangent
    second = -np.sin(spin)[..., None]*meridian + np.cos(spin)[..., None]*tangent
    vertices = TRIANGLE[:, 0, None]*first[..., None, :] + TRIANGLE[:, 1, None]*second[..., None, :]
    return vertices, weights / (2*len(azimuth)*len(twist))


def multiplier(projected_length, pos, measure):
    v, weight = leggauss(20)
    radial = np.linalg.norm(pos, axis=1)
    return (measure @ np.cos(projected_length * radial[:, None] * v)
            @ (weight * (1+v*v))) * 3 / (8*MASS)


def einstein_symbol(covector, metric):
    minkowski = np.diag([-1., 1., 1., 1.])
    raised = minkowski @ covector
    trace = np.trace(minkowski @ metric)
    squared = raised @ covector
    first = np.outer(covector, metric @ raised)
    ricci = (squared*metric + trace*np.outer(covector, covector) - first - first.T)/2
    return ricci - minkowski*np.trace(minkowski @ ricci)/2


def check():
    pos, measure = curvature_nodes()
    assert abs(sum(measure) - MASS) < 2e-14
    assert abs(measure @ np.sum(pos**2, axis=1) / MASS - 1/16) < 2e-14
    rng = np.random.default_rng(814)
    plane = np.column_stack((TRIANGLE, np.zeros(3)))
    single_error = 0.
    for _ in range(24):
        k = rng.normal(size=3)*3
        metric = rng.normal(size=(3, 3))
        metric = (metric + metric.T)/2
        section = (k[0]**2*metric[1, 1] + k[1]**2*metric[0, 0]
                   - 2*k[0]*k[1]*metric[0, 1])/2
        integrated = section*(measure @ np.exp(1j*(pos @ k[:2])))
        single_error = max(single_error, abs(six_interval_turn(plane, k, metric)-integrated))
        shift = rng.normal(size=3)
        gauge = np.outer(k, shift) + np.outer(shift, k)
        assert abs(six_interval_turn(plane, k, gauge)) < 2e-13
    assert single_error < 5e-13

    frames, _ = observers()
    corners = np.array(list(product((-np.pi, np.pi), repeat=4)))
    largest = max(np.linalg.norm((corners @ frame)[:, 1:], axis=1).max() for frame in frames)
    assert abs(largest**2 - np.pi**2*(2+(47/23)**2)) < 1e-12
    bound = 1-largest**2/80
    assert bound > .23

    lab_k = np.array([-2.7, 2.1, -1.3, 1.8])
    metric = rng.normal(size=(4, 4))
    metric = (metric+metric.T)/2
    spatial = lab_k[1:]
    null_k = np.r_[-np.linalg.norm(spatial), spatial]
    a = np.cross(spatial, [0, 1, 0])
    a /= np.linalg.norm(a)
    b = np.cross(spatial/np.linalg.norm(spatial), a)
    plus = np.zeros((4, 4))
    plus[1:, 1:] = np.outer(a, a) - np.outer(b, b)
    cross = np.zeros((4, 4))
    cross[1:, 1:] = np.outer(a, b) + np.outer(b, a)
    max_error, individual_turns = 0., []
    for covector, strain in [(lab_k, metric), (null_k, plus), (null_k, cross)]:
        einstein = einstein_symbol(covector, strain)
        for frame in frames:
            k = (covector @ frame)[1:]
            spatial_strain = frame[:, 1:].T @ strain @ frame[:, 1:]
            vertices, weights = angular_triangles(k)
            turns = six_interval_turn(vertices, k, spatial_strain)
            signed = 3*np.sum(weights * turns.sum(axis=(1, 2))) / MASS
            response = multiplier(np.linalg.norm(k), pos, measure)
            u = frame[:, 0]
            max_error = max(max_error, abs(signed-response*(u @ einstein @ u)))
            if strain is plus:
                individual_turns.append(np.max(abs(turns)))
    assert max_error < 3e-11 and max(individual_turns) > .1
    print(f"Independent moving-midpoint / curvature integral discrepancy {single_error:.3g}")
    print(f"Ten-observer response discrepancy including both vacuum polarizations {max_error:.3g}")
    print(f"Largest single triangle turn on a vacuum polarization {max(individual_turns):.6f}")
    print(f"Full laboratory momentum box multiplier lower bound {bound:.8f}")


if __name__ == "__main__":
    check()
