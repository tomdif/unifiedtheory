#!/usr/bin/env python3
"""Check nonflat Ward identities and exact Wilson Hessian obstructions.

Quaternion second jets are evaluated directly. These are pointwise geometric
calculations, not sampling, Poincare counterexamples, or a mass-gap result.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
ZERO = (0, 0, 0, 0)
PLANES = list(itertools.combinations(range(4), 2))


def adj(q, v):
    pure = np.concatenate([np.zeros(v.shape[:-1]+(1,)), v], axis=-1)
    return qmul(qmul(q, pure), qinv(q))[..., 1:]


def jet(q, h):
    pure = np.concatenate([np.zeros(h.shape[:-1]+(1,)), h], axis=-1)
    return q, qmul(pure, q), -np.sum(h*h, axis=-1, keepdims=True)*q


def mul(a, b):
    return (qmul(a[0], b[0]),
            qmul(a[1], b[0])+qmul(a[0], b[1]),
            qmul(a[2], b[0])+2*qmul(a[1], b[1])+qmul(a[0], b[2]))


def inv(a):
    return tuple(qinv(x) for x in a)


def shift(x, axis, sign=1):
    y = list(x)
    y[axis] += sign
    return tuple(y)


def face(base, mu, nu, get):
    return mul(mul(mul(get((base, mu)), get((shift(base, mu), nu))),
                   inv(get((shift(base, nu), mu)))), inv(get((base, nu))))


def local_energy(get):
    p = (-1, 0, 0, 0)
    q = shift(p, 2)
    first = face(p, 0, 1, get)
    transport = get((p, 2))
    second = mul(mul(transport, face(q, 0, 1, get)), inv(transport))
    diff = [x-y for x, y in zip(first, second)]
    return (float(diff[0]@diff[0]), 2*float(diff[0]@diff[1]),
            2*float(diff[1]@diff[1]+diff[0]@diff[2]))


def local_obstruction():
    a, b = ZERO, shift(ZERO, 1)
    edge = (a, 1)
    phi = {a: np.array([1., 0., 0.]), b: np.array([0., 1., 0.])}
    get_phi = lambda x: phi.get(x, np.zeros(3))
    touched_links = {(x, mu) for v in phi for mu in range(4)
                     for x in [v, shift(v, mu, -1)]}
    touched_faces = set()
    for x, mu in touched_links:
        for nu in range(4):
            if mu != nu:
                lo, hi = sorted((mu, nu))
                touched_faces.add((x, lo, hi))
                touched_faces.add((shift(x, nu, -1), lo, hi))
    rows = []
    for theta in [.2, .1, .02, .005, -.2, -.1, -.02, -.005]:
        value = qexp(np.array([0., 0., theta]))

        def link(e):
            return value if e == edge else ONE

        def velocity(e):
            x, mu = e
            return get_phi(x)-adj(link(e), get_phi(shift(x, mu)))

        def get(e):
            return jet(link(e), velocity(e))

        energy, first, second = local_energy(get)
        exact = 4*math.sin(theta)*math.cos(2*theta)
        curvature_norm_sq = math.fsum(float(v[1]@v[1])
                                     for f in touched_faces for v in [face(*f, get)])
        curvature_exact = 12*math.sin(theta)**2
        sum_h = np.zeros((4, 3))
        for e in touched_links:
            sum_h[e[1]] += velocity(e)
        harmonic_sq = float(np.sum(sum_h**2))/32**4
        assert abs(energy-2*(1-math.cos(theta))) < 2e-15
        assert abs(first) < 2e-15
        assert abs(second-exact) < 2e-14
        assert abs(curvature_norm_sq-curvature_exact) < 2e-14
        assert abs(harmonic_sq-4*math.sin(theta)**2/32**4) < 2e-20
        rows.append(dict(theta=theta, side=32, hessian=second, exact_hessian=exact,
                         linearized_curvature_squared=curvature_norm_sq,
                         exact_linearized_curvature_squared=curvature_exact,
                         hessian_to_curvature_ratio=second/curvature_norm_sq,
                         harmonic_squared=harmonic_sq, pure_gauge_direction=True,
                         actual_selected_activity_not_identified=True))
    return rows


def ward_and_affine_checks():
    rng = np.random.default_rng(2026111441)
    rows, affine_rows = [], []
    for trial in range(12):
        field, phi = {}, {}

        def link(e):
            if e not in field:
                field[e] = qexp(rng.normal(size=3))
            return field[e]

        def gauge(x):
            if x not in phi:
                phi[x] = rng.normal(size=3)
            return phi[x]

        def get(e):
            x, mu = e
            u = link(e)
            return jet(u, gauge(x)-adj(u, gauge(shift(x, mu))))

        _, first, hessian = local_energy(get)

        def acceleration_test(e):
            x, mu = e
            u = link(e)
            bracket = 2*np.cross(gauge(x), adj(u, gauge(shift(x, mu))))
            return jet(u, bracket)

        _, ward, _ = local_energy(acceleration_test)
        assert abs(first) < 2e-12 and abs(hessian-ward) < 2e-11
        rows.append(dict(trial=trial, orbit_first_derivative=first,
                         hessian=hessian, ward_gradient_term=ward,
                         identity_error=abs(hessian-ward)))
        constant = rng.normal(size=(4, 3))
        linear = rng.normal(size=(4, 4, 3))

        def affine(e):
            x, mu = e
            return jet(ONE, constant[mu]+np.einsum('i,ij->j', x, linear[mu]))

        zero, one, two = local_energy(affine)
        assert abs(zero)+abs(one)+abs(two) < 1e-25
        affine_rows.append(dict(trial=trial, value=zero, first=one, second=two,
                                affine_flat_hessian_zero=True))
    return rows, affine_rows


def wilson_profile(side, angle):
    """An exact four-dimensional field stored by its spectator coordinate."""
    sigma = np.cos(2*np.pi*np.arange(side)/side)
    field = np.broadcast_to(ONE, (side, 4, 4)).copy()
    field[:, 0] = qexp(np.array([angle, 0., 0.]))
    field[:, 1] = qexp(np.array([0., angle, 0.]))
    direction = np.zeros((side, 4, 3))
    direction[:, 0, 0] = sigma
    direction[:, 1, 1] = -sigma
    jets = jet(field, direction)

    def at(mu, displaced_axis=None):
        selected = tuple(v[:, mu] for v in jets)
        return tuple(np.roll(v, -1, axis=0) for v in selected) if displaced_axis == 2 else selected

    second, curvature_squared, chord = 0., 0., 0.
    for mu, nu in PLANES:
        hol = mul(mul(mul(at(mu), at(nu, mu)), inv(at(mu, nu))), inv(at(nu)))
        second -= float(hol[2][:, 0].sum())
        curvature_squared += float(np.sum(hol[1]**2))
        chord = max(chord, float(np.linalg.norm(hol[0]-ONE, axis=-1).max()))
    horizontal = np.zeros((side, 3))
    for mu in range(4):
        back_u, back_h = field[:, mu], direction[:, mu]
        if mu == 2:
            back_u, back_h = np.roll(back_u, 1, axis=0), np.roll(back_h, 1, axis=0)
        horizontal += direction[:, mu]-adj(qinv(back_u), back_h)
    norm_sq = float(np.sum(direction**2))
    lap = 4*math.sin(math.pi/side)**2
    sin_sq = math.sin(angle)**2
    rayleigh = second/norm_sq
    exact_rayleigh = lap-4*sin_sq
    curvature_rayleigh = curvature_squared/norm_sq
    exact_curvature = lap+4*sin_sq**2
    assert abs(rayleigh-exact_rayleigh) < 3e-15
    assert abs(curvature_rayleigh-exact_curvature) < 3e-15
    assert abs(chord-2*sin_sq) < 3e-15
    assert float(abs(horizontal).max()) < 1e-15
    assert float(abs(direction.mean(axis=0)).max()) < 1e-14
    return dict(side=side, angle=angle, plaquette_chord=chord,
                strict_healthy_threshold=4*sin_sq, hessian_rayleigh=rayleigh,
                exact_hessian_rayleigh=exact_rayleigh,
                curvature_rayleigh=curvature_rayleigh,
                exact_curvature_rayleigh=exact_curvature,
                hessian_to_curvature_ratio=rayleigh/curvature_rayleigh,
                zero_spatial_mean=True, gauge_horizontal=True,
                negative_second_variation=rayleigh < 0,
                stored_spectator_slices=side, omitted_identical_multiplicity=side**3,
                exact_bare_wilson_action=True, probability_estimate=False)


def main():
    local = local_obstruction()
    ward, affine = ward_and_affine_checks()
    wilson = [wilson_profile(side, angle) for side in [16, 32, 64, 128]
              for angle in [.3, .15, .08]]
    scaling = [wilson_profile(math.ceil(8/math.sin(angle)**2), angle)
               for angle in [.2, .1, .05, .025]]
    assert all(row['negative_second_variation'] for row in scaling)
    assert abs(scaling[-1]['hessian_to_curvature_ratio']) > 1000
    local_paths = ['scripts/probe_yang_mills_nonflat_hessian.py',
                   'scripts/probe_yang_mills_linearized_blocking.py',
                   'scripts/probe_yang_mills_regular_hessian.py']
    upstream = ['YM/Gauge/MatrixGroup.lean', 'YM/Lattice/Faces.lean',
                'YM/RG/Masks.lean', 'YM/RG/Activities.lean',
                'YM/RG/History.lean', 'YM/Wilson/Law.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='nonflat_hessian_obstruction_checks_passed',
                  nonflat_ward_checks=ward, affine_payload_checks=affine,
                  regular_payload_obstructions=local, wilson_horizontal_checks=wilson,
                  wilson_small_angle_scaling=scaling,
                  source_sha256={p: sha(ROOT/p) for p in local_paths},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  nonflat_ward_identity_with_gradient_term_analytic=True,
                  regular_activity_per_link_gradient_bound_analytic=True,
                  all_direction_curvature_only_extension_disproved_for_regular_format=True,
                  all_healthy_wilson_convexity_disproved_on_horizontal_zero_mean_directions=True,
                  uniform_negative_hessian_control_by_linearized_curvature_disproved_for_bare_wilson=True,
                  actual_selected_regular_activity_counterexample=False,
                  restricted_energy_poincare_disproved=False,
                  gauge_quotient_poincare_disproved=False,
                  uniform_selected_restricted_poincare_proved=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_nonflat_hessian_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], ward_cases=len(ward), affine_cases=len(affine),
                          payload_cases=len(local), wilson_cases=len(wilson), scaling_cases=len(scaling),
                          largest_negative_curvature_ratio=scaling[-1]['hessian_to_curvature_ratio'],
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
