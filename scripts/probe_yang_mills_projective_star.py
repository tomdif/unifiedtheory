#!/usr/bin/env python3
"""Diagnostics for exact SU(2) collective fibers, not a physical mass gap.

Ritz values below are upper estimates. The lower bounds are analytic
ground-state comparisons in ProjectiveStarFiberGap.txt.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import eigh
from scipy.special import roots_jacobi

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_stable_flux_holonomy import full_field

ROOT = Path(__file__).resolve().parents[1]


def exact_comparisons():
    x, k = sp.symbols('x k', positive=True)
    z = sp.symbols('z', nonnegative=True)
    s = 1-x*x
    # Log derivatives avoid radicals in the exact rational calculations.
    ld1 = 1/x-x/s-2*k*x/(1+k*x*x)
    ratio1 = -s*(sp.diff(ld1, x)+ld1**2)+(3*x-2*k*x*s)*ld1+2/s
    target1 = 4+(2*k*(k*x*x)**2-2*k*k*x*x+4*k-4*k*x*x+4)/(1+k*x*x)**2
    assert sp.cancel(ratio1-target1) == 0
    sos1 = ((k-z)*(2*(z-sp.Rational(1, 2))**2+sp.Rational(7, 2))
            +2*(z-sp.Rational(2, 3))**2*(z+sp.Rational(1, 3))+sp.Rational(100, 27))
    assert sp.expand(sos1-(2*k*z*z-2*k*z+4*k-4*z+4)) == 0

    c = sp.Rational(2, 3)
    ld0 = 1/x-4*c*k*x/(1+c*k*x*x)
    ratio0 = (-s*(sp.diff(ld0, x)+ld0**2)+(5*x-2*k*x*s)*ld0
              +3-2*k+6*k*x*x)
    zz = c*k*x*x
    target0 = sp.Rational(23, 6)+(4*k*(zz-1)**2+(7*zz-5)**2/6)/(1+zz)**2
    assert sp.cancel(ratio0-target0) == 0

    t, m, n = sp.symbols('t m n', positive=True)
    # Angular lower bound, valid also at m=0 or n=0 by continuity.
    assert sp.cancel(m*m/t+n*n/(1-t)-(m+n)**2
                     -(m*(1-t)-n*t)**2/(t*(1-t))) == 0
    # Exact constants in the local perturbation argument.
    assert 24*16/2 == 192
    assert 48**2/24+2*192 == 480
    assert sp.Rational(4, 3)*480 == 640
    return dict(l1_lower=4, radial_lower='23/6', paired_lower=4,
                identities='exact rational symbolic identities',
                near_flat_chord_coefficient=640)


def ritz(values, derivatives, weights, radial_coefficient, angular=None,
         center=False):
    if center:
        values = values-(weights@values)[None, :]
    mass = values.T@(weights[:, None]*values)
    energy = derivatives.T@((weights*radial_coefficient)[:, None]*derivatives)
    if angular is not None:
        energy += values.T@((weights*angular)[:, None]*values)
    result = eigh(energy, mass, eigvals_only=True)
    assert np.isfinite(result).all()
    return float(result[0])


def axial_ritz():
    x, base = roots_jacobi(320, .5, .5)
    s = 1-x*x
    rows = []
    for k in (0., 1., 8., 32., 128.):
        weights = base*np.exp(k*(x*x-1))
        weights /= weights.sum()
        scale = max(1., k)
        y = scale*s
        dy = -2*scale*x
        for ell in (0, 1, 2):
            powers = range(1, 5) if ell == 0 else range(4)
            p = np.column_stack([y**j for j in powers])
            dp = np.column_stack([np.zeros_like(y) if j == 0 else j*y**(j-1)*dy
                                  for j in powers])
            if ell == 0:
                val, der, angular = p, dp, None
            elif ell == 1:
                pref = x*np.sqrt(s)
                dpref = (1-2*x*x)/np.sqrt(s)
                val, der = pref[:, None]*p, dpref[:, None]*p+pref[:, None]*dp
                angular = 2/s
            else:
                val, der = s[:, None]*p, (-2*x)[:, None]*p+s[:, None]*dp
                angular = 6/s
            lowest = ritz(val, der, weights, s, angular, center=(ell == 0))
            analytic = 23/6 if ell == 0 else (4 if ell == 1 else 6)
            assert lowest >= analytic-1e-8
            rows.append(dict(k=k, sector=ell, lowest_ritz_upper_estimate=lowest,
                             proved_sector_lower_bound=analytic))
    return rows


def paired_ritz():
    x, w = np.polynomial.legendre.leggauss(320)
    t, base = (x+1)/2, w/2
    rows = []
    for k in (0., 1., 16., 128.):
        weights = base*np.exp(-k*t)
        weights /= weights.sum()
        for m, n in ((0, 0), (2, 0), (0, 2), (1, 1)):
            powers = range(1, 5) if m == n == 0 else range(4)
            scale = max(1., k)
            y = scale*t
            p = np.column_stack([y**j for j in powers])
            dp = np.column_stack([np.zeros_like(y) if j == 0 else j*scale*y**(j-1)
                                  for j in powers])
            pref = t**(m/2)*(1-t)**(n/2)
            ld = m/(2*t)-n/(2*(1-t))
            val = pref[:, None]*p
            der = pref[:, None]*(dp+ld[:, None]*p)
            angular = m*m/t+n*n/(1-t)
            lowest = ritz(val, der, weights, 4*t*(1-t), angular,
                          center=(m == n == 0))
            lower = 8 if m == n == 0 else 4
            assert lowest >= lower-1e-8
            rows.append(dict(k=k, modes=[m, n], lowest_ritz_upper_estimate=lowest,
                             proved_sector_lower_bound=lower))
    return rows


def quadratic_matrix(evaluate):
    basis = np.eye(4)
    diagonal = np.array([evaluate(q) for q in basis])
    a = np.diag(diagonal)
    for i, j in itertools.combinations(range(4), 2):
        a[i, j] = a[j, i] = evaluate((basis[i]+basis[j])/math.sqrt(2))-(diagonal[i]+diagonal[j])/2
    return a


def orbit_data(field, selected, faces):
    def moved(q):
        v = field.copy()
        v[selected] = qmul(v[selected], q)
        return v
    def evaluate(q):
        return float(np.sum(1-gradients(moved(q), faces)[0][:, 0]))
    return moved, evaluate


def star_checks():
    rng = np.random.default_rng(2026111571)
    rows = []
    cases = [((4, 4, 4, 4), (0, 0, 0, 0)),
             ((6, 6, 6, 6), (3, 1, 5, 2)),
             ((4, 6, 4, 6), (3, 5, 1, 4))]
    for sides, vertex in cases:
        sites, edges, faces, _ = lattice(sides)
        selected = np.zeros(len(edges), dtype=bool)
        for mu in range(4):
            selected[edges[vertex, mu]] = True
            y = list(vertex)
            y[mu] = (y[mu]-1) % sides[mu]
            selected[edges[tuple(y), mu]] = True
        touched = faces[np.any(selected[faces], axis=1)]
        assert int(selected.sum()) == 8 and len(touched) == 24
        assert np.all(selected[touched].sum(axis=1) == 2)
        patch = np.unique(touched)
        reference = qexp(rng.normal(size=(len(edges), 3)))
        reference[patch] = [1., 0., 0., 0.]
        moved0, eval0 = orbit_data(reference, selected, touched)
        a0 = quadratic_matrix(eval0)
        assert np.max(np.abs(a0-np.diag([0., 24., 24., 24.]))) < 3e-14
        probe = qexp(np.array([.31, -.23, .47]))
        hol0 = gradients(moved0(probe), touched)[0][:, 0]
        assert np.sum(np.abs(hol0-1) < 1e-12) == 12
        assert np.sum(np.abs(hol0-qmul(probe, probe)[0]) < 1e-12) == 12
        for trial in range(3):
            tangent = np.zeros((len(edges), 3))
            raw = rng.normal(size=(len(patch), 3))
            raw /= np.linalg.norm(raw, axis=1)[:, None]
            tangent[patch] = raw
            def first(q):
                force = gradients(moved0(q), touched)[2]
                return float(np.sum(force*tangent))
            first_matrix = quadratic_matrix(first)
            assert abs(first_matrix[0, 0]) < 2e-13
            assert np.max(np.abs(first_matrix[1:, 1:])) < 2e-13
            assert np.linalg.norm(first_matrix[0, 1:]) <= 48+1e-12
            for r in (.001, .01, .1, .4):
                field = reference.copy()
                field[patch] = qexp(r*tangent[patch])
                moved, evaluate = orbit_data(field, selected, touched)
                a = quadratic_matrix(evaluate)
                remainder = float(np.linalg.norm(a-a0-r*first_matrix, ord=2))
                assert remainder <= 192*r*r+1e-11
                spectrum = np.linalg.eigvalsh(a)
                width = float(spectrum[3]-spectrum[1])
                assert width <= 480*r*r+1e-11
                error = 0.
                parity_error = 0.
                for _ in range(6):
                    q = rng.normal(size=4)
                    q /= np.linalg.norm(q)
                    error = max(error, abs(evaluate(q)-q@a@q))
                    parity_error = max(parity_error, abs(evaluate(q)-evaluate(-q)))
                assert error < 2e-12 and parity_error < 2e-12
                p = qexp(rng.normal(size=3))
                _, eval_rebased = orbit_data(moved(p), selected, touched)
                rebased = quadratic_matrix(eval_rebased)
                rebase_error = float(np.max(np.abs(np.linalg.eigvalsh(rebased)-spectrum)))
                assert rebase_error < 2e-12
                delta = 2*math.sin(r/2)
                assert width <= 640*delta*delta+1e-11
                rows.append(dict(sides=sides, vertex=vertex, trial=trial, r=r,
                                 touched_links=len(patch), quadratic_fit_error=error,
                                 parity_error=parity_error, rebase_error=rebase_error,
                                 remainder_over_r_squared=remainder/(r*r),
                                 upper_triplet_width_over_r_squared=width/(r*r),
                                 actual_triplet_width=width))
    return rows


def abelian_direction_checks():
    rng = np.random.default_rng(2026111572)
    rows = []
    for angle in (0., .11, math.pi/8):
        sites, edges, faces, field = full_field(angle)
        for mu in (0, 2, 3):
            selected = np.array([axis == mu for _, axis in edges])
            touched = faces[np.any(selected[faces], axis=1)]
            assert np.all(selected[touched].sum(axis=1) == 2)
            _, evaluate = orbit_data(field, selected, touched)
            a = quadratic_matrix(evaluate)
            spectrum = np.linalg.eigvalsh(a)
            splitting = max(abs(spectrum[1]-spectrum[0]), abs(spectrum[3]-spectrum[2]))
            assert splitting < 3e-12
            error = 0.
            for _ in range(5):
                q = rng.normal(size=4)
                q /= np.linalg.norm(q)
                error = max(error, abs(evaluate(q)-q@a@q))
            assert error < 3e-12
            rows.append(dict(spectator_link_angle=angle, direction=mu,
                             links=int(selected.sum()), paired_splitting=splitting,
                             quadratic_fit_error=error))
    return rows


def full_fiber_response_checks():
    sites, edges, faces, _ = lattice((4, 4, 4, 4))
    center = np.zeros((len(edges), 4))
    for (x, mu), e in edges.items():
        center[e, 0] = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
    assert np.max(np.abs(gradients(center, faces)[2])) == 0
    vertex = (1, 0, 0, 0)
    selected = np.zeros(len(edges), dtype=bool)
    for mu in range(4):
        selected[edges[vertex, mu]] = True
        y = list(vertex)
        y[mu] = (y[mu]-1) % 4
        selected[edges[tuple(y), mu]] = True
    touched = faces[np.any(selected[faces], axis=1)]
    planes = list(itertools.combinations(range(4), 2))
    p0 = 6*sites.index((0, 0, 0, 0))+planes.index((0, 2))
    e, f = edges[(0, 1, 0, 0), 0], edges[(1, 0, 0, 3), 1]
    assert not selected[e] and not selected[f]
    assert e not in faces[p0] and f not in faces[p0]
    assert not np.any(np.any(faces == e, axis=1) & np.any(faces == f, axis=1))
    e_faces = faces[np.any(faces == e, axis=1)]
    # Exact degree-four cubature, not random Monte Carlo. Coordinate
    # sign symmetry kills odd moments; the diagonal and cross fourth
    # moments below are the S3 Haar values.
    points = np.vstack([np.eye(4), -np.eye(4),
                        np.array(list(itertools.product([-.5, .5], repeat=4)))])
    rational = [[sp.Rational(float(v)) for v in q] for q in points]
    for i in range(4):
        assert sum(q[i]**2 for q in rational)/24 == sp.Rational(1, 4)
        assert sum(q[i]**4 for q in rational)/24 == sp.Rational(1, 8)
        for j in range(i):
            assert sum(q[i]**2*q[j]**2 for q in rational)/24 == sp.Rational(1, 24)
    rng = np.random.default_rng(2026111573)
    rows = []
    for beta in (1., 16., 256., 4096., 65536.):
        t = beta**(-.75)
        field = center.copy()
        field[[e, f]] = qmul(field[[e, f]], qexp(np.array([0., 0., -t])))
        force = gradients(field, faces)[2]
        maximum_force = float(np.linalg.norm(force, axis=1).max())
        assert maximum_force <= 2*t+1e-14
        assert np.max(np.abs(force[[e, f]])) < 2e-14
        moved, evaluate = orbit_data(field, selected, touched)
        a = quadratic_matrix(evaluate)
        flat_error = float(np.linalg.norm(a-np.trace(a)*np.eye(4)/4, ord=2))
        assert flat_error < 1e-12
        values, scores = [], []
        for q in points:
            v = moved(q)
            values.append(gradients(v, faces[p0:p0+1])[0][0, 0])
            scores.append(gradients(v, e_faces)[2][e, 2])
        values, scores = np.array(values), np.array(scores)
        f_exact = 2*points[:, 0]**2-1
        score_prediction = -math.sin(t)*f_exact-math.cos(t)*2*points[:, 0]*points[:, 3]
        assert np.max(np.abs(values-f_exact)) < 1e-13
        assert np.ptp(scores-score_prediction) < 1e-12
        response = -beta*(np.mean(values*scores)-np.mean(values)*np.mean(scores))
        exact = beta*math.sin(t)/4
        assert abs(response-exact) < 2e-10
        assert exact >= beta**.25/8
        random_error = 0.
        score_constant = float(np.mean(scores-score_prediction))
        for _ in range(12):
            q = rng.normal(size=4)
            q /= np.linalg.norm(q)
            v = moved(q)
            observed = gradients(v, faces[p0:p0+1])[0][0, 0]
            score = gradients(v, e_faces)[2][e, 2]
            prediction = -math.sin(t)*(2*q[0]**2-1)-math.cos(t)*2*q[0]*q[3]
            random_error = max(random_error, abs(observed-(2*q[0]**2-1)),
                               abs(score-prediction-score_constant),
                               abs(evaluate(q)-np.trace(a)/4))
        assert random_error < 1e-12
        rows.append(dict(beta=beta, t=t, fiber_even_gap_exact=8,
                         flat_matrix_error=flat_error, full_quaternion_identity_error=random_error,
                         maximum_force=maximum_force,
                         beta_times_maximum_force_squared=beta*maximum_force**2,
                         exact_exterior_response=exact, cubature_response=response))
    return dict(cubature='exact S3 moments through degree four, 24 points', cases=rows)


def main():
    result = dict(
        status='PASS', physical_mass_gap_proved=False,
        global_auxiliary_gap_proved=False, auxiliary_window_extended=False,
        lean_verified=False, exact=exact_comparisons(),
        axial_ritz_upper_estimates=axial_ritz(),
        paired_ritz_upper_estimates=paired_ritz(),
        actual_local_stars=star_checks(),
        actual_abelian_direction_fibers=abelian_direction_checks(),
        full_fiber_response_obstruction=full_fiber_response_checks(),
        thermal_patch=dict(delta='1/sqrt(640 beta), provided delta<=1',
                           unit_s3_gap_lower=23/(6*math.e),
                           induced_eight_link_metric_gap_lower=23/(48*math.e)))
    path = ROOT/'tmp/ym-projective-star-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(path),
                          star_cases=len(result['actual_local_stars']),
                          axial_ritz_cases=len(result['axial_ritz_upper_estimates']),
                          paired_ritz_cases=len(result['paired_ritz_upper_estimates']),
                          abelian_cases=len(result['actual_abelian_direction_fibers']),
                          response_cases=len(result['full_fiber_response_obstruction']['cases']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
