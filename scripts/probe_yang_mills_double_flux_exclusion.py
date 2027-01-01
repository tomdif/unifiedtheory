#!/usr/bin/env python3
"""Exact magnetic polynomial and full Wilson double-flux diagnostics.

The polynomial and rational margins use exact arithmetic. Quaternion jets
independently test the full Hessian decomposition. The neighborhood and
eigenstate estimates are analytical; no Wilson eigenstate or mass is computed.
"""
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_soft_holonomy_confinement import plane_matrix

ROOT = Path(__file__).resolve().parents[1]
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, c):
    return tuple(c*x for x in a)


def multiply(a, b):
    """Z[r]/(r^4+1), with r=exp(i*pi/4)."""
    c = [0]*4
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i+j) % 4] += x*y*(-1 if i+j >= 4 else 1)
    return tuple(c)


def phase(j):
    j %= 8
    c = [0]*4
    c[j % 4] = 1 if j < 4 else -1
    return tuple(c)


def real_pair(a):
    assert a[2] == 0 and a[3] == -a[1]
    return F(a[0]), F(a[1])  # a+b sqrt(2)


def sign(pair):
    a, b = pair
    if a == 0:
        return (b > 0)-(b < 0)
    if b == 0 or (a > 0) == (b > 0):
        return (a > 0)-(a < 0)
    d = a*a-2*b*b
    assert d != 0  # sqrt(2) is irrational and both entries are rational.
    return ((a > 0)-(a < 0))*((d > 0)-(d < 0))


def poly_add(a, b):
    c = [ZERO]*max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] = add(c[i], x)
    for i, x in enumerate(b):
        c[i] = add(c[i], x)
    return c


def poly_multiply(a, b):
    c = [ZERO]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = add(c[i+j], multiply(x, y))
    return c


def exact_polynomial():
    # Normal order U^a V^b, with UV=r VU. Only multiples of8 have
    # nonzero trace in the irreducible8-dimensional representation.
    words, traces = {(0, 0): ONE}, [ZERO]
    central_records = []
    for length in range(1, 9):
        following = defaultdict(lambda: ZERO)
        for (a, b), coefficient in words.items():
            for da, db in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                key = a+da, b+db
                term = multiply(coefficient, phase(-b*da))
                following[key] = add(following[key], term)
        words = following
        traces.append(scale(words.get((0, 0), ZERO), 8))
        central = {key: value for key, value in words.items()
                   if key != (0, 0) and key[0] % 8 == key[1] % 8 == 0
                   and value != ZERO}
        if length < 8:
            assert not central
        else:
            assert central == {key: ONE for key in ((8, 0), (-8, 0), (0, 8), (0, -8))}
        central_records.append({str(k): list(v) for k, v in central.items()})
    coefficients = [ONE]
    for k in range(1, 9):
        value = ZERO
        for j in range(1, k+1):
            value = add(value, multiply(coefficients[k-j], traces[j]))
        assert all(x % k == 0 for x in value)
        coefficients.append(tuple(-x//k for x in value))
    expected = [ONE, ZERO, (-16, 0, 0, 0), ZERO, (72, -8, 0, 8),
                ZERO, (-96, 32, 0, -32), ZERO, (4, 0, 0, 0)]
    assert coefficients == expected

    # Independent exact determinant of tI-H at zero torons, by subset
    # expansion in a polynomial ring. This does not use Newton identities.
    h = [[ZERO for _ in range(8)] for _ in range(8)]
    for x, y in itertools.product(range(2), range(4)):
        i = 4*x+y
        for j, value in ((4*(1-x)+y, ONE if x == 0 else phase(-2*y)),
                         (4*x+(y+1) % 4, ONE if x == 0 else phase(1))):
            h[i][j] = add(h[i][j], value)
            # Conjugate r^k by sending k to-k, including the reduced signs.
            conjugate = ZERO
            for k, component in enumerate(value):
                conjugate = add(conjugate, scale(phase(-k), component))
            h[j][i] = add(h[j][i], conjugate)
    matrix = [[([scale(h[i][j], -1), ONE] if i == j
                else [scale(h[i][j], -1)]) for j in range(8)] for i in range(8)]
    determinants = {0: [ONE]}
    for row in range(8):
        following = {}
        for mask, value in determinants.items():
            for column in range(8):
                if mask & (1 << column):
                    continue
                inversions = bin(mask >> (column+1)).count('1')
                term = poly_multiply(value, matrix[row][column])
                if inversions % 2:
                    term = [scale(c, -1) for c in term]
                new_mask = mask | (1 << column)
                following[new_mask] = poly_add(following.get(new_mask, [ZERO]), term)
        determinants = following
    determinant = list(reversed(determinants[255]))
    at_zero = coefficients.copy()
    at_zero[-1] = add(at_zero[-1], (-4, 0, 0, 0))
    assert determinant == at_zero

    def evaluate(t):
        value = ZERO
        for coefficient in coefficients:
            value = add(scale(value, t), coefficient)
        return real_pair(value)

    p3 = evaluate(F(3))
    p_low = evaluate(F(13, 4))
    p_high = evaluate(F(33, 10))
    assert sign((p3[0]+4, p3[1])) == -1
    assert sign((p_low[0]+4, p_low[1])) == -1
    assert sign((p_high[0]-4, p_high[1])) == 1
    # P'(t)/(8t), in s=t^2-9, has these positive coefficients.
    derivative = [(F(57), F(-28)), (F(63), F(-4)), (F(15), F(0)), (F(1), F(0))]
    assert all(sign(c) == 1 for c in derivative)
    return dict(coefficients_descending_Qsqrt2=[[str(a), str(b)] for a, b in map(real_pair, coefficients)],
                exact_independent_determinant_matches=True,
                central_word_records=central_records,
                polynomial_at_3=list(map(str, p3)),
                polynomial_at_13_over_4=list(map(str, p_low)),
                polynomial_at_33_over_10=list(map(str, p_high)),
                derivative_shifted_coefficients_ascending=[[str(a), str(b)] for a, b in derivative],
                scalar_low_band_bounds=['7/10', '3/4'],
                other_scalar_bands_lower='1')


def inherited_margin_audit():
    paths = [ROOT/'tmp/ym-toron-rho-margin-diagnostic.json',
             ROOT/'tmp/ym-full-toron-spectrum-diagnostic.json']
    low, old = [json.loads(p.read_text()) for p in paths]
    assert low['status'] == old['status'] == 'PASS'
    assert len(low['certificates']) == 1024
    previous = old['exact_uniform_certificate']
    assert len(previous['exact_grid_records']) == 256
    # These are dependencies, not newly regenerated interval factorizations.
    pi_upper = F(22, 7)
    assert F(56, 5)+2*F(28, 5)**2/F(71, 80) < 82
    lower = F(27, 32)-82*(pi_upper/256)**2/4
    upper = F(55, 64)+F(56, 5)*(pi_upper/128)**2/4
    assert lower > F(21, 25) and upper < F(87, 100)
    negative_margin = F(21, 25)-F(3, 4)
    bottom_bound = F(87, 100)-F(7, 10)
    reversal = 16*negative_margin-bottom_bound
    radius = F(1, 4096)
    local = reversal-17*96*radius
    assert negative_margin == F(9, 100) and bottom_bound == F(17, 100)
    assert reversal == F(127, 100) and local == F(2789, 3200)
    assert local > F(4, 5)
    assert 1/(F(2, 5)*5) == F(1, 2)
    return dict(dependencies=[dict(path=str(p.relative_to(ROOT)), sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
                prior_interval_factorizations_regenerated=False,
                rho_bounds=[str(lower), str(upper)],
                negative_real_dimension=16, negative_eigenvalue_bounds=['-17/100', '-9/100'],
                on_family_reversal_margin=str(reversal), local_radius=str(radius),
                local_reversal_margin=str(local), retained_local_margin='4/5')


def plane(a, b, orientation=1):
    k, d = plane_matrix(orientation*a, orientation*b)
    if orientation == -1:
        k, d = k.conj(), d.conj()
    return k, d, d.conj().T@d


def field(angles, signs=(1, 1)):
    sites, edges, faces, _ = geometry(4)
    result = np.zeros((len(edges), 4))
    theta = math.pi/8
    for x in sites:
        for mu in range(4):
            a, b = (0, 1) if mu < 2 else (2, 3)
            phi = (-4*theta*x[b] if x[a] == 3 else 0) if mu == a else theta*x[a]
            result[edges[x, mu]] = qexp(np.array([0., 0., signs[mu//2]*phi+angles[mu]]))
    return sites, edges, faces, result


def hessian_value(w, k0, d0, l0, k1, d1, l1):
    z0 = w[:2].reshape(32, 16)
    z1 = w[2:].transpose(0, 2, 1).reshape(32, 16)
    first = np.vdot(z0, k0@z0+z0@l1.T).real
    second = np.vdot(z1, k1@z1+z1@l0.T).real
    divergence = d0.conj().T@z0+(d1.conj().T@z1).T
    return float(first+second-np.vdot(divergence, divergence).real)


def tangent(sites, edges, w):
    result = np.zeros((len(edges), 3))
    for x in sites:
        a, b = 4*x[0]+x[1], 4*x[2]+x[3]
        for mu in range(4):
            result[edges[x, mu], :2] = [w[mu, a, b].real, w[mu, a, b].imag]
    return result


def floating_checks():
    rng = np.random.default_rng(2026111539)
    cases = [(np.zeros(4), (1, 1)), (np.full(4, math.pi/8), (1, 1)),
             (np.full(4, math.pi/16), (1, 1))]
    cases += [(rng.uniform(-math.pi, math.pi, 4), signs)
              for signs in itertools.product((-1, 1), repeat=2) for _ in range(3)]
    records = []
    def p(t):
        return t**8-16*t**6+(72-8*math.sqrt(2))*t**4+(-96+32*math.sqrt(2))*t**2+4
    for angles, signs in cases:
        sites, edges, faces, values = field(angles, signs)
        hol, _, force = gradients(values, faces)
        action = float(np.sum(1-hol[:, 0]))
        assert np.max(np.abs(force)) < 2e-13
        assert abs(action-512*(1-math.cos(math.pi/8))) < 5e-12
        k0, d0, l0 = plane(*angles[:2], signs[0])
        k1, d1, l1 = plane(*angles[2:], signs[1])
        es0, vs0 = np.linalg.eigh(l0); es1, vs1 = np.linalg.eigh(l1)
        ek0, vk0 = np.linalg.eigh(k0); ek1, vk1 = np.linalg.eigh(k1)
        assert np.all(es0[:2] > .7) and np.all(es0[:2] < .75)
        assert np.all(es1[:2] > .7) and np.all(es1[:2] < .75)
        assert min(es0[2], es1[2]) > 1
        spectral = np.concatenate(((ek0[:, None]+es1).ravel(), (es0[:, None]+ek1).ravel()))
        negative = spectral[spectral < 0]
        assert len(negative) == 8 and np.min(negative) > -.17 and np.max(negative) < -.09
        poly_error = max(abs(p(4-es0[0])-2*math.cos(16*angles[0])-2*math.cos(16*angles[1])),
                         abs(p(4-es1[0])-2*math.cos(16*angles[2])-2*math.cos(16*angles[3])))
        assert poly_error < 2e-10
        jet_error, full_color_error = 0., 0.
        for _ in range(3):
            w = rng.normal(size=(4, 16, 16))+1j*rng.normal(size=(4, 16, 16))
            w /= np.linalg.norm(w)
            exact = hessian_value(w, k0, d0, l0, k1, d1, l1)
            actual = -float(word_jet(values, faces, tangent(sites, edges, w))[2][:, 0].sum())
            jet_error = max(jet_error, abs(actual-exact))
            full_tangent = tangent(sites, edges, w)
            neutral = rng.normal(size=len(edges)); neutral /= np.linalg.norm(neutral)
            full_tangent[:, 2] = neutral
            curl = neutral[faces]@np.array([1, 1, -1, -1])
            prediction = exact+float(np.sum(hol[:, 0]*curl*curl))
            full_actual = -float(word_jet(values, faces, full_tangent)[2][:, 0].sum())
            full_color_error = max(full_color_error, abs(full_actual-prediction))
        assert max(jet_error, full_color_error) < 2e-12
        gauge_seed = rng.normal(size=(16, 16))+1j*rng.normal(size=(16, 16))
        gauge_vector = np.stack((d0[:16]@gauge_seed, d0[16:]@gauge_seed,
                                 gauge_seed@d1[:16].T, gauge_seed@d1[16:].T))
        gauge_vector /= np.linalg.norm(gauge_vector)
        gauge_jet = -float(word_jet(values, faces, tangent(sites, edges, gauge_vector))[2][:, 0].sum())
        assert abs(gauge_jet) < 2e-12
        vectors, expected_negative = [], []
        for sector in (0, 1):
            for a, b in itertools.product(range(2), repeat=2):
                w = np.zeros((4, 16, 16), complex)
                if sector == 0:
                    w[:2] = vk0[:, a].reshape(2, 16, 1)*vs1[:, b][None, None, :]
                    expected_negative.append(float(ek0[a]+es1[b]))
                else:
                    w[2:] = vs0[:, b][None, :, None]*vk1[:, a].reshape(2, 1, 16)
                    expected_negative.append(float(es0[b]+ek1[a]))
                vectors.append(w)
        frame = np.array([tangent(sites, edges, c*w).ravel()
                          for w in vectors for c in (1, 1j)])
        gram_error = float(np.linalg.norm(frame@frame.T-np.eye(16)))
        assert gram_error < 2e-12
        diagonal = [-float(word_jet(values, faces, v.reshape(-1, 3))[2][:, 0].sum()) for v in frame]
        negative_jet_error = float(np.max(abs(np.array(diagonal)-np.repeat(expected_negative, 2))))
        assert negative_jet_error < 2e-12
        # Polarization checks include cross terms, not just negative diagonals.
        combo = rng.normal(size=16); combo /= np.linalg.norm(combo)
        actual = -float(word_jet(values, faces, (combo@frame).reshape(-1, 3))[2][:, 0].sum())
        assert abs(actual-np.dot(combo*combo, diagonal)) < 2e-12
        records.append(dict(angles=angles.tolist(), flux_signs=list(signs), action=action,
                            maximum_force=float(np.max(np.abs(force))),
                            scalar_low_band=[float(es0[0]), float(es1[0])],
                            negative_eigenvalues_complex=negative.tolist(),
                            polynomial_error=poly_error, full_hessian_jet_error=jet_error,
                            charged_neutral_decomposition_error=full_color_error,
                            gauge_null_jet_error=abs(gauge_jet),
                            negative_frame_gram_error=gram_error, negative_frame_jet_error=negative_jet_error))
    return records


def main():
    polynomial = exact_polynomial()
    margins = inherited_margin_audit()
    rows = floating_checks()
    result = dict(status='PASS', exact_polynomial=polynomial, rational_margins=margins,
                  full_wilson_checks=rows, actual_wilson_eigenstate_computed=False,
                  gauge_covering_constant_computed=False, global_auxiliary_gap_proved=False,
                  physical_mass_gap_proved=False, volume_uniformity_proved=False, lean_verified=False)
    path = ROOT/'tmp/ym-double-flux-exclusion-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_magnetic_polynomial_verified=True,
                          exact_independent_determinant_verified=True, full_wilson_cases=len(rows),
                          negative_real_directions=16, negative_eigenvalue_bounds=['-17/100', '-9/100'],
                          maximum_hessian_jet_error=max(r['full_hessian_jet_error'] for r in rows),
                          output=str(path)), indent=2))


if __name__ == '__main__':
    main()
