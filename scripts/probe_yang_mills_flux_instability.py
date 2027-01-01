#!/usr/bin/env python3
"""Audit collective escape from the original periodic SU2 flux background.

Two-dimensional arrays below represent fields constant in directions 2,3;
their full four-dimensional Wilson action is N^2 times the 01-face sum.
The all-volume instability and Haar-transport probability bounds are written
analytic arguments, not numerical eigenvalue certificates or Wilson samples.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_flux_prediction import circle
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def background(n):
    x, y = np.indices((n, n))
    theta = 2*math.pi/n**2
    angles = np.stack([np.where(x == n-1, -theta*n*y, 0.), theta*x], axis=-1)
    return circle(angles), angles


def faces(u):
    edges = np.stack([u[..., 0, :], np.roll(u[..., 1, :], -1, axis=0),
                      np.roll(u[..., 0, :], -1, axis=1), u[..., 1, :]], axis=-2)
    return face_value(edges)


def action(u):
    n = len(u)
    return float(n*n*.5*np.sum((faces(u)-ONE)**2))


def move(u, charged, time):
    imaginary = np.stack([charged.real, charged.imag, np.zeros_like(charged.real)], axis=-1)
    return qmul(qexp(time*imaginary), u)


def wide_direction(n):
    assert n % 2 == 0
    x, raw_y = np.indices((n, n))
    y = (raw_y+n//2) % n-n//2
    f = np.cos(math.pi*y/n)
    f[y == -n//2] = 0.
    theta = 2*math.pi/n**2
    z = f*np.exp(-2j*theta*x*y)
    return np.stack([1j*z, z], axis=-1)


def charged_quadratic(angles, charged):
    n = len(angles)
    theta = 2*math.pi/n**2
    a0, a1 = charged[..., 0], charged[..., 1]
    b = [a0, np.exp(2j*angles[..., 0])*np.roll(a1, -1, axis=0),
         -np.exp(2j*(theta+angles[..., 1]))*np.roll(a0, -1, axis=1),
         -np.exp(2j*theta)*a1]
    q = math.cos(theta)*np.abs(sum(b))**2
    for i, j in itertools.combinations(range(4), 2):
        q += 2*math.sin(theta)*np.imag(np.conj(b[i])*b[j])
    return float(q.sum())


def quaternion_second_derivative(u, charged):
    """Differentiate the four original oriented link factors directly."""
    a = np.stack([np.zeros_like(charged.real), charged.real, charged.imag,
                  np.zeros_like(charged.real)], axis=-1)
    raw = [u[..., 0, :], np.roll(u[..., 1, :], -1, axis=0),
           np.roll(u[..., 0, :], -1, axis=1), u[..., 1, :]]
    tangent = [a[..., 0, :], np.roll(a[..., 1, :], -1, axis=0),
               np.roll(a[..., 0, :], -1, axis=1), a[..., 1, :]]
    base, first, second = [], [], []
    for index, (value, velocity) in enumerate(zip(raw, tangent)):
        base.append(value if index < 2 else qinv(value))
        first.append(qmul(velocity, value) if index < 2 else qmul(qinv(value), -velocity))
        second.append(-np.sum(velocity**2, axis=-1)[..., None]*base[-1])

    def product(values):
        return qmul(qmul(qmul(values[0], values[1]), values[2]), values[3])

    result = np.zeros_like(base[0])
    for i in range(4):
        values = base.copy()
        values[i] = second[i]
        result += product(values)
    for i, j in itertools.combinations(range(4), 2):
        values = base.copy()
        values[i], values[j] = first[i], first[j]
        result += 2*product(values)
    return float(-result[..., 0].sum())


def sheet_checks():
    rows = []
    for n in [4, 8, 16, 32, 64]:
        u, _ = background(n)
        theta = 2*math.pi/n**2
        c, s = math.cos(theta), math.sin(theta)
        starting = action(u)
        choices = [(0., b) for b in [0., .1, .4, math.pi/4]]
        choices += [(math.atan(.5*math.tan(theta)*math.sin(2*b)), b)
                    for b in [.1, .4, math.pi/4]]
        choices += [(.03, -.2), (-.05, .3)]
        for horizontal, vertical in choices:
            a = np.zeros((n, n, 2), dtype=complex)
            a[:, 0, 0], a[:, 0, 1] = 1j*horizontal, vertical
            actual = action(move(u, a, 1.))-starting
            expected = n**3*(4*c*math.sin(horizontal/2)**2
                              -s*math.sin(horizontal)*math.sin(2*vertical))
            error = abs(actual-expected)
            assert error < 3e-10
            rows.append(dict(period=n, horizontal_angle=horizontal, vertical_angle=vertical,
                             action_difference=actual, exact_formula_value=expected, error=error))
    return rows


def wide_checks():
    rows = []
    for n in [8, 12, 16, 24, 32, 64, 128, 256]:
        u, angles = background(n)
        a = wide_direction(n)
        theta = 2*math.pi/n**2
        c, s = math.cos(theta), math.sin(theta)
        y = (np.arange(n)+n//2) % n-n//2
        f = np.cos(math.pi*y/n)
        f[y == -n//2] = 0.
        total = n*np.sum(f*f)
        aa = n*np.sum(f*f*np.cos(2*theta*y))
        cc = n*np.sum(f*np.roll(f, 1))
        formula = 2*c*(2*total-aa-cc)-2*s*(aa+cc+total)
        exact = charged_quadratic(angles, a)
        norm = float(np.sum(abs(a)**2))
        assert abs(norm-n*n) < 1e-9
        assert abs(cc/total-math.cos(math.pi/n)) < 2e-15
        variance = float(np.sum(y*y*f*f)/np.sum(f*f))
        assert variance <= n*n/12
        assert abs(formula-exact) < 2e-9
        ratio = exact/norm
        assert ratio < -5/n**2
        derivative_error = None
        if n <= 32:
            derivative_error = abs(quaternion_second_derivative(u, a)-exact)
            assert derivative_error < 2e-11
        initial = action(u)
        previous = initial
        curve = []
        for fraction in [.25, .5, .75, 1.]:
            time = fraction/(4*n)
            value = action(move(u, a, time))
            negative = action(move(u, a, -time))
            bound = -2.5*n*n*time*time+(32/3)*n**4*time**4
            assert value < previous
            assert value-initial <= bound+3e-9
            assert abs(value-negative) < 3e-9
            previous = value
            curve.append(dict(time=time, action_decrease=initial-value,
                              guaranteed_action_decrease=-bound, even_symmetry_error=abs(value-negative)))
        assert curve[-1]['action_decrease'] >= 11/96
        rows.append(dict(period=n, norm_squared_2d=norm, norm_squared_full_4d=n**4,
                         quadratic_2d=exact, scalar_formula_error=abs(formula-exact),
                         independent_quaternion_derivative_error=derivative_error,
                         hessian_rayleigh_quotient=ratio, period_squared_times_rayleigh=n*n*ratio,
                         weighted_coordinate_variance=variance, finite_escape_curve=curve))
    return rows


def large_period_scalar_checks():
    rows = []
    for n in [2048, 4096, 8192]:
        theta = 2*math.pi/n**2
        y = np.arange(-n//2, n//2)
        f2 = np.cos(math.pi*y/n)**2
        # Stable defects avoid subtracting nearly equal extensive sums.
        da = float(np.sum(f2*2*np.sin(theta*y)**2)/np.sum(f2))
        dc = 2*math.sin(math.pi/(2*n))**2
        ratio = (math.cos(theta)+math.sin(theta))*(da+dc)-3*math.sin(theta)
        assert n*n*ratio < -5
        rows.append(dict(period=n, period_squared_times_rayleigh=n*n*ratio,
                         actual_4d_field_array_allocated=False,
                         evaluated_exact_one_dimensional_reduction=True))
    return rows


def gauge_checks():
    rng = np.random.default_rng(2026111361)
    rows = []
    for n in [4, 8, 12]:
        _, angles = background(n)
        trial = wide_direction(n)
        for _ in range(4):
            omega = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
            gauge = np.stack([omega-np.exp(2j*angles[..., axis])*np.roll(omega, -1, axis=axis)
                              for axis in range(2)], axis=-1)
            pure = charged_quadratic(angles, gauge)
            mixed = (charged_quadratic(angles, trial+gauge)-charged_quadratic(angles, trial-gauge))/4
            assert abs(pure) < 2e-10 and abs(mixed) < 2e-10
            rows.append(dict(period=n, pure_gauge_quadratic=abs(pure), gauge_mixed_form=abs(mixed)))
    return rows


def mixed_difference_checks():
    rng = np.random.default_rng(2026111362)
    rows = []
    for _ in range(64):
        u = qexp(rng.normal(size=(4, 3)))
        epsilon = float(rng.uniform(.001, .2))
        directions = rng.normal(size=(4, 3))
        directions /= np.linalg.norm(directions, axis=-1)[:, None]
        v = qmul(qexp(epsilon*directions), u)
        rotations = qexp(rng.uniform(.001, .2)*rng.normal(size=(4, 3)))
        def difference(field):
            return float(face_value(qmul(rotations, field))[0]-face_value(field)[0])
        actual = abs(difference(u)-difference(v))
        distance = float(np.linalg.norm(u-v, axis=-1).max())
        bound = 4*distance*float(np.linalg.norm(rotations-ONE, axis=-1).sum())
        assert actual <= bound+2e-14
        rows.append(dict(mixed_difference=actual, exact_telescoping_bound=bound))
    return rows


def lift_checks():
    n = 4
    u, _ = background(n)
    a = wide_direction(n)
    rows = []
    for time in [0., 1/(4*n), .1]:
        moved = move(u, a, time)
        full = np.broadcast_to(ONE, (n, n, n, n, 4, 4)).copy()
        full[..., :2, :] = moved[:, :, None, None, :, :]
        total, transverse = 0., 0.
        for i, j in itertools.combinations(range(4), 2):
            links = np.stack([full[..., i, :], np.roll(full[..., j, :], -1, axis=i),
                              np.roll(full[..., i, :], -1, axis=j), full[..., j, :]], axis=-2)
            contribution = float(.5*np.sum((face_value(links)-ONE)**2))
            total += contribution
            if (i, j) != (0, 1):
                transverse += contribution
        assert abs(total-action(moved)) < 2e-12 and transverse < 2e-25
        rows.append(dict(period=n, time=time, full_4d_action=total,
                         reduction_error=abs(total-action(moved)), other_face_action=transverse))
    return rows


def rational_budgets():
    # pi in (3,22/7), N>=8 imply theta<1/10.
    assert Fraction(44, 7*64) < Fraction(1, 10)
    positive = Fraction(11, 5)*Fraction(242, 21)
    negative = Fraction(599, 50)*3
    rayleigh = (negative-positive)/2
    assert rayleigh == Fraction(11117, 2100) and rayleigh > 5
    drop = Fraction(5, 2*16)-Fraction(32, 3*256)
    derivative = -5+Fraction(128, 3*16)
    perturbation_cost = Fraction(96, 4*512)
    remainder = drop-perturbation_cost
    assert drop == Fraction(11, 96) and derivative == -Fraction(7, 3)
    assert remainder == Fraction(13, 192) and remainder > Fraction(1, 16)
    return dict(even_period_onset=8, certified_negative_rayleigh_coefficient=str(rayleigh),
                used_negative_rayleigh_coefficient=5, fourth_derivative_bound_per_01_face=256,
                escape_time='1/(4*N)', guaranteed_action_drop=str(drop),
                upper_derivative_coefficient=str(derivative),
                full_action_difference_lipschitz_bound='96*t*N^4*epsilon',
                fixed_gauge_neighborhood_radius='1/(512*N^3)',
                guaranteed_action_gain_in_neighborhood=str(remainder),
                wilson_probability_bound='exp(-beta/16)')


def main():
    record = dict(status='collective_flux_instability_checks_passed',
                  exact_sheet_curves=sheet_checks(), wide_collective_modes=wide_checks(),
                  large_period_scalar_modes=large_period_scalar_checks(), gauge_null_checks=gauge_checks(),
                  mixed_transport_differences=mixed_difference_checks(), full_4d_lifts=lift_checks(),
                  rational_budgets=rational_budgets(),
                  original_wilson_collective_instability_analytic=True,
                  volume_uniform_finite_action_escape_analytic=True,
                  original_wilson_escape_event_probability_bound_analytic=True,
                  fixed_gauge_flux_neighborhood_probability_bound_analytic=True,
                  complete_gauge_orbit_neighborhood_probability_bounded=False,
                  all_retained_backgrounds_probability_bounded=False,
                  full_wilson_measure_sampled=False, new_statements_lean_verified=False,
                  evolved_law_estimate_proved=False, physical_spectral_gap_proved=False, mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_flux_instability.py',
             'scripts/probe_yang_mills_flux_prediction.py',
             'data/yang_mills_flux_prediction_diagnostic.json',
             'scripts/probe_yang_mills_star_exterior.py',
             'data/yang_mills_star_exterior_diagnostic.json',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'external/yang_mills/SU2QuaternionBridge.lean']
    upstream = ['YM/Wilson/Law.lean', 'YM/Lattice/Path.lean', 'YM/Lattice/Faces.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_flux_instability_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    groups = ['exact_sheet_curves', 'wide_collective_modes', 'large_period_scalar_modes',
              'gauge_null_checks', 'mixed_transport_differences', 'full_4d_lifts']
    print(json.dumps(dict(status=record['status'], cases={k: len(record[k]) for k in groups},
                          mass_gap_proved=False, new_statements_lean_verified=False)))


if __name__ == '__main__':
    main()
