#!/usr/bin/env python3
"""Structural checks for actual scalar-state escape from the stable flux tube.

The proof uses exact action/rank identities and an analytical weighted path
inequality. This script does not construct a low eigenstate, numerically
estimate the geometric cap constants, or compute a physical mass.
"""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_stable_flux_holonomy import full_field

ROOT = Path(__file__).resolve().parents[1]
N = 4
VOLUME = N**4
THETA = math.pi/8
C, S = math.cos(THETA), math.sin(THETA)
EPSILON = 1/1024
SITES, EDGES, FACES, BASE = full_field(THETA)
SITE_INDEX = {x: i for i, x in enumerate(SITES)}
MU = np.array([mu for (x, mu), e in EDGES.items()])
assert all(e == i for i, ((x, mu), e) in enumerate(EDGES.items()))
SHEET0 = np.array([e for (x, mu), e in EDGES.items() if x[1] == 0 and mu == 0])
SHEET1 = np.array([e for (x, mu), e in EDGES.items() if x[1] == 0 and mu == 1])
BASE_VERTEX = (1, 1, 0, 0)
K_UNIT = np.array([0., 0., 0., 1.])
ONE = np.array([1., 0., 0., 0.])


def phase_shift(field, delta):
    tangent = np.zeros((len(field), 3))
    tangent[:, 2] = np.asarray(delta)[MU]
    return qmul(field, qexp(tangent))


def center(delta):
    return phase_shift(BASE, delta)


def critical_move(field, t):
    return phase_shift(field, [0., 0., -t, -t])


def u_value(v):
    return math.atan(S/(2*C)*math.sin(2*v))


def sheet_move(field, v):
    tangent = np.zeros((len(field), 3))
    tangent[SHEET0, 1] = u_value(v)
    tangent[SHEET1, 0] = v
    return qmul(qexp(tangent), field)


def descend(field, v):
    return sheet_move(critical_move(field, THETA), v)


def action_data(field):
    hol, _, force = gradients(field, FACES)
    return float(np.sum(1-hol[:, 0])), hol, force


def sheet_formula(delta, v):
    u = u_value(v)
    return 64*(2*C*(1-math.cos(u))
               -math.sin(THETA-delta[0])*(math.sin(u)*math.cos(delta[0])*math.sin(2*v)
                   +2*math.cos(u)*math.sin(delta[0])*math.sin(v)**2)
               +2*(math.sin(delta[2])**2+math.sin(delta[3])**2)
                   *(math.sin(u)**2+math.sin(v)**2))


def product(values):
    result = ONE.copy()
    for value in values:
        result = qmul(result, value)
    return result


def winding(field, mu):
    x = list(BASE_VERTEX)
    factors = []
    for _ in range(N):
        factors.append(field[EDGES[tuple(x), mu]])
        x[mu] = (x[mu]+1) % N
    value = product(factors)
    derivative = np.zeros(4)
    for pos in range(N):
        terms = factors.copy()
        terms[pos] = qmul(terms[pos], K_UNIT)
        derivative += product(terms)
    return value, derivative


def rank_observables(field, hol):
    plaquette = hol[6*SITE_INDEX[BASE_VERTEX]]
    values, derivatives = [], []
    for mu in range(4):
        value, derivative = winding(field, mu)
        def extract(q):
            return q[0]+1j*(plaquette[0]*q[0]-qmul(plaquette, q)[0])/S
        values.append(extract(value))
        derivatives.append(extract(derivative))
    return np.array(values), np.array(derivatives), plaquette


def expected_rank(delta, t=None, v=None):
    angles = np.array([-math.pi/2, math.pi/2, math.pi/2, math.pi/2])+4*np.asarray(delta)
    if t is not None:
        angles[2:] -= 4*t
    if v is not None:
        angles[2:] -= math.pi/2
    result = np.exp(1j*angles)
    if v is not None:
        result[1] *= math.cos(v)
    return result


def center_and_path_checks():
    rng = np.random.default_rng(2026111592)
    deltas = [np.zeros(4)]
    deltas += [EPSILON*np.array(signs) for signs in itertools.product((-1, 1), repeat=4)]
    deltas += list(rng.uniform(-EPSILON, EPSILON, size=(3, 4)))
    critical_rows, descent_rows = [], []
    for delta in deltas:
        field = center(delta)
        s0, hol0, force0 = action_data(field)
        assert abs(s0-256*(1-C)) < 3e-12
        assert np.linalg.norm(force0, axis=1).max() < 2e-14
        for t in (0., THETA/2, THETA):
            moved = critical_move(field, t)
            value, hol, force = action_data(moved)
            z, dz, p = rank_observables(moved, hol)
            wanted = expected_rank(delta, t=t)
            value_error = float(np.max(abs(z-wanted)))
            derivative_error = float(np.max(abs(dz-4j*wanted)))
            assert abs(value-s0) < 3e-12
            assert np.linalg.norm(force, axis=1).max() < 2e-14
            assert value_error < 2e-14 and derivative_error < 5e-14
            assert np.linalg.norm(p-np.array([C, 0., 0., S])) < 2e-14
            critical_rows.append(dict(delta=delta.tolist(), t=t,
                                      action_error=abs(value-s0),
                                      maximum_force=float(np.linalg.norm(force, axis=1).max()),
                                      rank_value_error=value_error, rank_derivative_error=derivative_error))
        for v in (0., .03, .23, math.pi/4):
            moved = descend(field, v)
            value, hol, _ = action_data(moved)
            actual = value-s0
            exact = sheet_formula(delta, v)
            z, dz, p = rank_observables(moved, hol)
            wanted = expected_rank(delta, v=v)
            value_error = float(np.max(abs(z-wanted)))
            derivative_error = float(np.max(abs(dz-4j*wanted)))
            assert abs(actual-exact) < 3e-12
            assert actual <= -2*v*v+3e-12
            assert value_error < 2e-14 and derivative_error < 5e-14
            assert np.linalg.norm(p-np.array([C, 0., 0., S])) < 2e-14
            assert np.min(abs(dz)) >= 2*math.sqrt(2)-2e-14
            descent_rows.append(dict(delta=delta.tolist(), v=v, action_change=actual,
                                     formula_error=abs(actual-exact),
                                     rank_value_error=value_error, rank_derivative_error=derivative_error,
                                     descent_margin=-2*v*v-actual))

    # Stress the exact formula away from the box used in the theorem.
    stress_rows = []
    for delta in rng.uniform(-.25, .25, size=(4, 4)):
        field = center(delta)
        s0 = action_data(field)[0]
        for v in (.11, .47, math.pi/4):
            value = action_data(descend(field, v))[0]-s0
            error = abs(value-sheet_formula(delta, v))
            assert error < 3e-12
            stress_rows.append(dict(delta=delta.tolist(), v=v, formula_error=error,
                                    negative_descent_asserted=False))
    return critical_rows, descent_rows, stress_rows


def hessian_checks():
    rng = np.random.default_rng(2026111593)
    rows = []
    for _ in range(8):
        delta = rng.uniform(-EPSILON, EPSILON, size=4)
        field = center(delta)
        tangent = rng.normal(size=(len(field), 3))
        tangent /= np.linalg.norm(tangent)
        h0 = float(-word_jet(BASE, FACES, tangent)[2][:, 0].sum())
        h1 = float(-word_jet(field, FACES, tangent)[2][:, 0].sum())
        bound = 72*float(np.max(abs(delta)))
        assert abs(h1-h0) <= bound+2e-13
        # Independent local four-factor jets for a mixed3x3 Hessian block.
        face = FACES[rng.integers(len(FACES))]
        pos = rng.choice(4, size=2, replace=False)
        def mixed(f):
            result = np.zeros((3, 3))
            for a, b in itertools.product(range(3), repeat=2):
                e = np.zeros((4, 3)); e[pos[0], a] = 1.; e[pos[1], b] = 1.
                hp = -word_jet(f[face], np.array([[0, 1, 2, 3]]), e)[2][0, 0]
                e[pos[1], b] = -1.
                hm = -word_jet(f[face], np.array([[0, 1, 2, 3]]), e)[2][0, 0]
                result[a, b] = (hp-hm)/4
            return result
        block_difference = float(np.linalg.norm(mixed(field)-mixed(BASE), 2))
        assert block_difference <= 4*float(np.max(abs(delta)))+2e-13
        rows.append(dict(delta=delta.tolist(), quadratic_difference=abs(h1-h0),
                         proved_operator_bound=bound, mixed_block_difference=block_difference))
    return rows


def gauge_transform(field, gauges):
    result = np.empty_like(field)
    for (x, mu), edge in EDGES.items():
        y = list(x); y[mu] = (y[mu]+1) % N
        result[edge] = qmul(qmul(gauges[SITE_INDEX[x]], field[edge]),
                            qinv(gauges[SITE_INDEX[tuple(y)]]))
    return result


def gauge_checks():
    rng = np.random.default_rng(2026111594)
    rows = []
    for v in (0., .15, math.pi/4):
        for _ in range(2):
            delta = rng.uniform(-EPSILON, EPSILON, size=4)
            field = descend(center(delta), v)
            action, hol, force = action_data(field)
            z = rank_observables(field, hol)[0]
            gauges = qexp(rng.normal(size=(VOLUME, 3)))
            transformed = gauge_transform(field, gauges)
            a2, h2, f2 = action_data(transformed)
            z2 = rank_observables(transformed, h2)[0]
            error = max(abs(a2-action), float(np.max(abs(z2-z))),
                        abs(float(np.sum(force*force)-np.sum(f2*f2))))
            assert error < 3e-11
            rows.append(dict(v=v, maximum_invariant_error=error))
    return rows


def full_neighborhood_checks():
    rng = np.random.default_rng(2026111595)
    rows = []
    for radius in (1e-4, .002, .01):
        for _ in range(2):
            delta = rng.uniform(-EPSILON, EPSILON, size=4)
            ref = center(delta)
            tangent = rng.normal(size=(len(ref), 3))
            tangent *= radius/np.linalg.norm(tangent)
            field = qmul(qexp(tangent), ref)
            s0 = action_data(field)[0]
            for kind, time in [('critical', THETA/3), ('critical', THETA),
                               ('descent', .02), ('descent', .15), ('descent', math.pi/4)]:
                move = critical_move if kind == 'critical' else descend
                moved, moved_ref = move(field, time), move(ref, time)
                value = action_data(moved)[0]-s0
                if kind == 'critical':
                    bound = 24*radius**2
                    intermediate = bound
                else:
                    intermediate = -2*time**2+24*math.sqrt(80)*time*radius+24*radius**2
                    bound = -time**2+11544*radius**2
                assert value <= intermediate+3e-12
                assert intermediate <= bound+3e-12
                isometry_error = float(np.max(abs(np.sum(field*ref, axis=1)
                                                  -np.sum(moved*moved_ref, axis=1))))
                assert isometry_error < 4e-15
                rows.append(dict(radius=radius, kind=kind, time=time,
                                 actual_action_difference=value, sharper_bound=intermediate,
                                 used_action_difference_bound=bound, isometry_error=isometry_error))
    return rows


def constants_and_reference():
    eps = Fraction(1, 1024)
    stability = Fraction(1, 4)-72*eps
    error = 192*eps+320*eps**2
    assert stability == Fraction(23, 128)
    assert error == Fraction(3077, 16384) and error < 1
    assert 24**2*80//4+24 == 11544
    reference = ROOT/'tmp/ym-stable-flux-holonomy-diagnostic.json'
    data = json.loads(reference.read_text())
    cert = data['exact_hessian_certificate']
    assert data['status'] == 'passed'
    assert cert['interval_LDL_all_pivots_strictly_positive']
    assert len(cert['pivot_lower_numerators']) == 64
    assert all(int(x) > 0 for x in cert['pivot_lower_numerators'])
    return dict(stability_margin=str(stability), descent_error_coefficient=str(error),
                density_comparison_coefficient=11544,
                critical_family_dimension=3*VOLUME+3,
                normal_dimension=12*VOLUME-(3*VOLUME+3),
                reference_certificate=str(reference), reference_certificate_recomputed=False,
                all_reference_pivot_lower_bounds_positive=True,
                geometric_cap_constants_numerically_estimated=False)


def main():
    constants = constants_and_reference()
    critical, descent_rows, stress = center_and_path_checks()
    hess = hessian_checks()
    gauges = gauge_checks()
    neighborhoods = full_neighborhood_checks()
    data = dict(status='PASS', constants=constants, critical=critical,
                descent=descent_rows, formula_stress=stress, hessian=hess,
                gauges=gauges, neighborhoods=neighborhoods,
                low_eigenstate_computed=False, gradient_weight_bound_proved=False,
                physical_mass_gap_proved=False, lean_verified=False)
    destination = ROOT/'tmp/ym-flux-state-transport-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', critical_cases=len(critical),
                          descent_cases=len(descent_rows), formula_stress_cases=len(stress),
                          hessian_cases=len(hess), gauge_cases=len(gauges),
                          neighborhood_cases=len(neighborhoods),
                          maximum_sheet_formula_error=max(x['formula_error'] for x in descent_rows+stress),
                          maximum_rank_derivative_error=max(x['rank_derivative_error'] for x in critical+descent_rows),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
