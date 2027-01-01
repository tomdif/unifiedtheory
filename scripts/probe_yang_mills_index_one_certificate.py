#!/usr/bin/env python3
"""Exact interval and integer residual certificate for a Wilson index-one saddle.

Floating eigensolvers propose rational eigenframes. All acceptance uses
integer interval endpoints, exact matrix products, and rational bounds.
Existence uses the analytical contraction argument documented separately.
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_reflection_certificate import qmul, qinv, normalize
from probe_yang_mills_stable_flux_holonomy import Interval as I, SCALE

ROOT = Path(__file__).resolve().parents[1]
ZERO, ONE = I.integer(0), I.integer(1)
FIELD_SCALE = 10**14
MATRIX_SCALE = 10**8
FRAME_SCALE = 10**8


def sum_i(values):
    total = ZERO
    for value in values:
        total = total+value
    return total


def imatmul(a, b):
    return [[sum_i(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return list(map(list, zip(*a)))


def cross(v):
    return [[ZERO, -v[2], v[1]], [v[2], ZERO, -v[0]], [-v[1], v[0], ZERO]]


def rotation(q):
    s, v = q[0], q[1:]
    scalar = s*s-sum_i(x*x for x in v)
    skew = cross(v)
    return [[(scalar if i == j else ZERO)+I.integer(2)*(v[i]*v[j]+s*skew[i][j])
             for j in range(3)] for i in range(3)]


def interval_geometry(integer_field):
    sites, edges, faces, targets, _ = lattice(4)
    field = [normalize([I.integer(int(x))/I.integer(FIELD_SCALE) for x in row])
             for row in integer_field]
    hessian, derivative = {}, {}
    force = [ZERO]*(3*len(edges))
    action, minimum_real = ZERO, SCALE
    identity = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]

    def add(matrix, key, value):
        matrix[key] = matrix.get(key, ZERO)+value

    for face in faces:
        a, b, c, d = [field[int(e)] for e in face]
        abc = qmul(qmul(a, b), qinv(c))
        hol = qmul(abc, qinv(d))
        action = action+(ONE-hol[0]); minimum_real = min(minimum_real, hol[0].lo)
        rotations = [identity, rotation(a),
                     [[-v for v in row] for row in rotation(abc)],
                     [[-v for v in row] for row in rotation(hol)]]
        skew = cross(hol[1:])
        for i in range(4):
            ri = transpose(rotations[i])
            for u in range(3):
                index = 3*int(face[i])+u
                force[index] = force[index]+sum_i(ri[u][k]*hol[k+1] for k in range(3))
            for j in range(4):
                sign = -1 if i < j else 1 if i > j else 0
                middle = [[(hol[0] if u == v else ZERO)+I.integer(sign)*skew[u][v]
                           for v in range(3)] for u in range(3)]
                block = imatmul(imatmul(ri, middle), rotations[j])
                for u in range(3):
                    for v in range(3):
                        add(hessian, (3*int(face[i])+u, 3*int(face[j])+v), block[u][v])
    for e, target in enumerate(targets):
        r = rotation(field[e])
        for i in range(3):
            add(derivative, (3*e+i, 3*(e//3)+i), ONE)
            for j in range(3):
                add(derivative, (3*e+i, 3*int(target)+j), -r[i][j])
    by_row, by_column = {}, {}
    for (i, j), value in derivative.items():
        by_row.setdefault(i, []).append((j, value))
        by_column.setdefault(j, []).append((i, value))
    augmented = dict(hessian)
    color = {}
    for entries in by_column.values():
        for i, a in entries:
            for j, b in entries:
                add(augmented, (i, j), a*b)
    for entries in by_row.values():
        for i, a in entries:
            for j, b in entries:
                add(color, (i, j), a*b)
    norm_squared = sum(max(abs(v.lo), abs(v.hi))**2 for v in force)
    assert norm_squared*10**22 < SCALE**2  # ||force||<10^-11.
    assert 10*action.hi < 43*SCALE
    assert 25*minimum_real > 24*SCALE
    return augmented, color, dict(force_norm_upper='1/100000000000',
        force_squared_upper_numerator=str(norm_squared),
        action_upper='43/10', minimum_plaquette_real_lower='24/25',
        action_interval=[str(action.lo), str(action.hi)])


def sqrt_upper(value, scale=10**14):
    assert value >= 0
    numerator = value.numerator*scale*scale
    denominator = value.denominator
    root = math.isqrt(numerator//denominator)
    if root*root*denominator < numerator:
        root += 1
    return F(root, scale)


def spectral_certificate(entries, dimension, operator_bound, label, proposed=None):
    # Intersect two valid enclosures of the same symmetric entry.
    symmetric = {}
    for (i, j), a in entries.items():
        b = entries[j, i]
        value = I(max(a.lo, b.lo), min(a.hi, b.hi))
        assert value.lo <= value.hi
        symmetric[i, j] = value
    rounded = np.zeros((dimension, dimension), dtype=np.int64)
    row_error = [0]*dimension
    for (i, j), value in symmetric.items():
        integer = ((value.lo+value.hi)*MATRIX_SCALE+SCALE)//(2*SCALE)
        rounded[i, j] = integer
        error = max(abs(value.lo*MATRIX_SCALE-integer*SCALE),
                    abs(value.hi*MATRIX_SCALE-integer*SCALE))
        row_error[i] += error
    approximation_error = F(max(row_error), SCALE*MATRIX_SCALE)
    assert np.array_equal(rounded, rounded.T)
    if proposed is None:
        with threadpool_limits(limits=1):
            eigen, vectors = eigh(rounded.astype(float)/MATRIX_SCALE)
        q = np.rint(vectors*FRAME_SCALE).astype(np.int64)
        diagonal = np.rint(eigen*MATRIX_SCALE).astype(np.int64)
    else:
        q = np.array(proposed['integer_frame'], dtype=np.int64)
        diagonal = np.array(proposed['integer_eigenvalues'], dtype=np.int64)
        assert q.shape == (dimension, dimension) and diagonal.shape == (dimension,)
    # Explicit absolute-sum bounds ensure every int64 accumulation is exact.
    limit = np.iinfo(np.int64).max
    maximum_q = int(np.max(abs(q)))
    assert maximum_q*int(np.max(np.sum(abs(rounded), axis=1))) < limit//2
    assert maximum_q*int(np.max(abs(diagonal))) < limit//2
    assert maximum_q*int(np.max(np.sum(abs(q), axis=0))) < limit//2
    gram = q.T@q-FRAME_SCALE**2*np.eye(dimension, dtype=np.int64)
    gram_error = F(int(np.max(np.sum(abs(gram), axis=1))), FRAME_SCALE**2)
    assert gram_error < F(1, 100)
    residual = rounded@q-q*diagonal[None, :]
    residual_squared = sum(int(x)**2 for x in residual.ravel())
    residual_bound = sqrt_upper(F(residual_squared, (MATRIX_SCALE*FRAME_SCALE)**2))
    diagonal_norm = F(int(np.max(abs(diagonal))), MATRIX_SCALE)
    # Polar(Q) is orthogonal, ||Polar(Q)-Q||<=||Q^TQ-I||.
    spectral_error = residual_bound+2*approximation_error+(F(operator_bound)+diagonal_norm)*gram_error
    lower = [F(int(x), MATRIX_SCALE)-spectral_error for x in diagonal]
    upper = [F(int(x), MATRIX_SCALE)+spectral_error for x in diagonal]
    if label == 'augmented':
        assert lower[0] > -1 and upper[0] < -F(1, 2)
        assert min(lower[1:]) > F(1, 2048)
        assert -upper[0] > F(1, 2048)
    else:
        assert min(lower) > F(1, 2)
    return dict(label=label, dimension=dimension, operator_norm_bound=operator_bound,
        matrix_scale=MATRIX_SCALE, frame_scale=FRAME_SCALE,
        integer_frame=q.tolist(), integer_eigenvalues=diagonal.tolist(),
        matrix_rounding_error=str(approximation_error), gram_error=str(gram_error),
        eigenframe_residual_bound=str(residual_bound), spectral_error=str(spectral_error),
        first_lower=str(lower[0]), first_upper=str(upper[0]),
        second_lower=str(lower[1]))


def contraction_checks():
    residual, inverse, lipschitz, radius = F(1, 10**11), F(4096), F(192), F(1, 10**7)
    assert F(2048)/(1-F(2048)*residual) < inverse
    assert inverse*lipschitz*radius < 1
    assert inverse*residual+inverse*lipschitz*radius*radius/2 < radius
    assert 8*radius < F(1, 2)  # D(U)^T D0 remains invertible.
    assert 112*radius < F(1, 2048)  # Preserve augmented Hessian inertia.
    assert F(24, 25)-2*radius > F(19, 20)
    assert F(43, 10)+residual*radius+8*radius*radius < F(431, 100)
    return dict(residual_upper=str(residual), inverse_derivative_upper=str(inverse),
        derivative_lipschitz_upper=str(lipschitz), coordinate_radius=str(radius),
        contraction_factor_upper=str(inverse*lipschitz*radius),
        image_radius_upper=str(inverse*residual+inverse*lipschitz*radius*radius/2),
        static_4d_negative_eigenvalue_range=['-1', '-1/2'],
        four_dimensional_morse_index=1)


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    output = ROOT/'tmp/ym-index-one-exact-certificate.json'
    if args.verify_only:
        saved = json.loads(output.read_text())
        integer_field = np.array(saved['integer_field'], dtype=np.int64)
    else:
        raw = np.load(ROOT/'tmp/ym-index-one-search-1.npy')
        integer_field = np.rint(raw*FIELD_SCALE).astype(np.int64)
        saved = None
    augmented, color, geometric = interval_geometry(integer_field)
    print(json.dumps(dict(stage='interval_geometry', **geometric)), flush=True)
    hcert = spectral_certificate(augmented, 576, 28, 'augmented',
                                 None if saved is None else saved['augmented_certificate'])
    print(json.dumps(dict(stage='augmented_spectrum', error=hcert['spectral_error'],
                          second_lower=hcert['second_lower'])), flush=True)
    dcert = spectral_certificate(color, 192, 12, 'color',
                                 None if saved is None else saved['color_certificate'])
    contraction = contraction_checks()
    radius = F(contraction['coordinate_radius'])
    assert F(hcert['first_lower'])-112*radius > -1
    assert F(hcert['first_upper'])+112*radius < -F(1, 2)
    data = dict(status='PASS', field_scale=FIELD_SCALE, interval_scale=str(SCALE),
        integer_field=integer_field.tolist(), geometric_certificate=geometric,
        augmented_certificate=hcert, color_certificate=dcert,
        contraction_certificate=contraction,
        exact_critical_existence='analytical contraction consequence',
        exact_morse_index='analytical inertia consequence: one',
        physical_mass_gap_proved=False, global_auxiliary_gap_proved=False,
        lean_formalized=False)
    if not args.verify_only:
        output.write_text(json.dumps(data, indent=2)+'\n')
    else:
        assert hcert == saved['augmented_certificate'] and dcert == saved['color_certificate']
        assert geometric == saved['geometric_certificate'] and contraction == saved['contraction_certificate']
    print(json.dumps(dict(status='PASS', verify_only=args.verify_only,
        coordinate_radius=contraction['coordinate_radius'], spectral_error=hcert['spectral_error'],
        exact_interval_and_integer_acceptance=True, physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
