#!/usr/bin/env python3
"""Check an explicit reducible field close to the noncommuting seam saddle.

Only the two varying coordinates are stored. The construction extends
exactly to the four-dimensional torus by transverse replication and
identity links. These are geometry checks, not mass-gap computations.
"""
import json
import math

import numpy as np

from probe_yang_mills_linearized_blocking import qinv, qmul


def rotate(q, v):
    pure = np.concatenate((np.zeros(v.shape[:-1] + (1,)), v), axis=-1)
    return qmul(qmul(q, pure), qinv(q))[..., 1:]


def configuration(n):
    x, y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    xx, yy = math.pi*x/n, math.pi*y/n
    section = np.stack((np.cos(yy), np.cos(xx),
                        np.sin(xx)*np.sin(yy)), axis=-1)
    section /= np.linalg.norm(section, axis=-1, keepdims=True)
    center = np.zeros((2, n, n, 4))
    center[..., 0] = 1
    center[0, -1, :, :] = [0, 1, 0, 0]
    center[1, :, -1, :] = [0, 0, 1, 0]
    corrected = np.empty_like(center)
    largest_error = 0.
    for axis in range(2):
        neighbor = np.roll(section, -1, axis=axis)
        transported = rotate(center[axis], neighbor)
        dot = np.sum(transported*section, axis=-1, keepdims=True)
        correction = np.concatenate((1+dot,
                                     np.cross(transported, section)), axis=-1)
        correction /= np.linalg.norm(correction, axis=-1, keepdims=True)
        corrected[axis] = qmul(correction, center[axis])
        error = np.linalg.norm(rotate(corrected[axis], neighbor)-section,
                               axis=-1).max()
        largest_error = max(largest_error, float(error))
    chord = float(np.linalg.norm(corrected-center, axis=-1).max())
    unit_error = float(np.abs(np.linalg.norm(corrected, axis=-1)-1).max())
    assert largest_error < 3e-14
    assert unit_error < 3e-14
    assert chord <= math.pi/(2*n) + 3e-14
    return section, center, corrected, dict(
        side=n, maximum_link_chord=chord,
        proved_upper_bound=math.pi/(2*n),
        covariantly_constant_section_error=largest_error,
        link_unit_error=unit_error,
        inside_radius_1_over_128=bool(chord < 1/128),
        inside_radius_1_over_256=bool(chord < 1/256))


def gauge_matrix(field):
    """Two-coordinate gauge map; used only for small-size rank checks."""
    n = field.shape[1]
    result = np.zeros((6*n*n, 3*n*n))
    basis = np.broadcast_to(np.eye(3), (n, n, 3, 3))
    for axis in range(2):
        # rotate() acts on vectors, so transpose to get matrix columns.
        rotations = rotate(field[axis, :, :, None, :], basis).swapaxes(-1, -2)
        for x in range(n):
            for y in range(n):
                tail = x*n+y
                head = ((x+1) % n)*n+y if axis == 0 else x*n+(y+1) % n
                row = 3*(axis*n*n+tail)
                result[row:row+3, 3*tail:3*tail+3] += np.eye(3)
                result[row:row+3, 3*head:3*head+3] -= rotations[x, y]
    return result


def rank_check(n):
    section, center, corrected, _ = configuration(n)
    d0, d1 = gauge_matrix(center), gauge_matrix(corrected)
    s0 = np.linalg.svd(d0, compute_uv=False)
    s1 = np.linalg.svd(d1, compute_uv=False)
    predicted = 2*math.sin(math.pi/(2*n))
    null_error = float(np.linalg.norm(d1@section.ravel()))
    assert abs(s0[-1]-predicted) < 3e-13
    assert s0[-1] > 1e-2
    assert s1[-1] < 3e-13
    assert s1[-2] > 1e-2
    assert null_error < 3e-13
    return dict(side=n, dimension='two varying coordinates',
                center_smallest_singular_value=float(s0[-1]),
                center_predicted_smallest_singular_value=predicted,
                corrected_smallest_singular_value=float(s1[-1]),
                corrected_next_singular_value=float(s1[-2]),
                corrected_null_vector_residual=null_error)


def main():
    rows = [configuration(n)[-1] for n in (4, 8, 16, 32, 64, 128, 256, 512)]
    ranks = [rank_check(n) for n in (4, 6, 8)]
    print(json.dumps(dict(
        status='passed', construction_checks=rows, rank_checks=ranks,
        four_dimensional_extension='transverse replication, identity links',
        analytic_distance_bound='pi/(2N)',
        analytic_continuous_stabilizer='exp(t n(x)), t real',
        horizontal_coercivity_proved=False, continuum_gap_proved=False,
        lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
