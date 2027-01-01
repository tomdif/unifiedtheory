#!/usr/bin/env python3
"""Diagnostics for the conditional Hardy/inverse-staple proof.

The uniform inequalities are proved in LowStateStapleSmallBall.txt.
These checks are algebra and conditional quadratures, not a simulation
of low Wilson eigenstates or a computation of the physical mass gap.
"""
import json
import math
from pathlib import Path

import numpy as np
import sympy as s

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_low_state_transport import quadrature
from probe_yang_mills_neutral_alignment import staple_parts


ONE = np.array([1., 0., 0., 0.])


def symbolic_checks():
    u, c = s.symbols('u c', positive=True)
    p = s.symbols('p', real=True)
    v = (u+c)**(-p)
    av = (-(2*u-u*u)*s.diff(v, u, 2)+3*(u-1)*s.diff(v, u))/v
    expected = p*((1-2*p)*(1+c)*u+3*c+(2-p)*c*c)/(u+c)**2
    assert s.simplify(av+p*(2-p)-expected) == 0
    p0 = s.Rational(1, 4)
    assert 1/(2*p0*(1-2*p0)) == 4
    assert (2-p0)/(2*(1-2*p0)) == s.Rational(7, 4)

    # Uniform moving-radius potential bound, proved using two z intervals.
    r, z = s.symbols('r z', real=True)
    w2 = (r-1)**2+r*z
    assert s.expand(w2-(r-1+z/2)**2-(z-z*z/4)) == 0
    assert s.expand(w2-1-r*r-r*(z-2)) == 0
    # For 0<z<=2, min_r w2=z-z^2/4, hence excess <=1/2.
    assert s.simplify(1/(z-z*z/4)-1/z-1/(4-z)) == 0
    # For 2<=z<=4, min_{r>=0} w2=1, hence excess <=3/4.
    assert 1-s.Rational(1, 4) == s.Rational(3, 4)

    beta, y = s.symbols('beta y', positive=True)
    a = s.Rational(3, 4)
    h = s.sqrt(y)/(beta-a*s.sqrt(y))
    second = beta*(3*a*s.sqrt(y)-beta)/(4*y**s.Rational(3,2)*(beta-a*s.sqrt(y))**3)
    assert s.simplify(s.diff(h, y, 2)-second) == 0
    assert 3*a/(3+a) < 1  # negative curvature before the cap at 1/3
    ball_constant = s.Rational(60,17)*beta+36*beta+s.Rational(5,2)
    diagonal_constant = s.Rational(60,18)*beta+36*beta+s.Rational(5,2)
    assert ball_constant == s.Rational(672,17)*beta+s.Rational(5,2)
    assert diagonal_constant == s.Rational(118,3)*beta+s.Rational(5,2)
    threshold = s.expand(s.Rational(225,16)*diagonal_constant)
    assert threshold == s.Rational(4425,8)*beta+s.Rational(1125,32)
    bootstrap_p = s.Rational(1,3)
    absorption = 1-s.Rational(72,17)*bootstrap_p**2
    assert absorption == s.Rational(9,17)
    assert 2+2*bootstrap_p == s.Rational(8,3)
    delta = s.symbols('delta', positive=True)
    scaling = s.expand(s.Rational(4,3)-(2+delta)*s.Rational(2,3))
    assert scaling == -2*delta/3
    return dict(regularized_Hardy_identity=True, Haar_derivative_constant=4,
                Haar_norm_constant='7/4', uniform_radial_potential_excess='3/4',
                inverse_second_moment_constant=str(ball_constant),
                diagonal_inverse_second_moment_constant=str(diagonal_constant),
                capped_inverse_gap_concavity=True,
                eigenform_bootstrap_absorption=str(absorption),
                higher_inverse_moment='(17/9)*B_beta^(4/3) at exponent 8/3',
                local_cutoff_beta_exponent=str(scaling),
                improvement_condition='beta^2 > (4425/8)*beta + 1125/32')


def polynomial(points, rng):
    linear = rng.normal(size=4)
    matrix = rng.normal(size=(4,4))
    matrix = (matrix+matrix.T)/2
    value = rng.normal()+points@linear+np.einsum('ni,ij,nj->n', points, matrix, points)
    ambient = linear+2*points@matrix
    gradient = ambient-np.sum(ambient*points, axis=1)[:,None]*points
    return value, gradient


def fiber_checks():
    rng = np.random.default_rng(2026111516)
    tilt_rows, hardy_rows, cap_rows, potential_rows = [], [], [], []
    for k in [0., .05, .5, 2., 8., 32., 128.]:
        peak = qexp(rng.normal(size=3))
        points, weights, *_ = quadrature(k, peak)
        x = points@peak
        grad_x = peak-x[:,None]*points
        for trial in range(4):
            value, gradient = polynomial(points, rng)
            value2 = value*value
            norm2 = float(weights@value2)
            energy = float(weights@np.sum(gradient*gradient, axis=1))
            transformed = gradient+(k/2)*value[:,None]*grad_x
            lhs = float(weights@np.sum(transformed*transformed, axis=1))
            rhs = energy+(3*k/2)*float(weights@(x*value2))
            rhs -= (k*k/4)*float(weights@((1-x*x)*value2))
            error = abs(lhs-rhs)/(1+abs(lhs)+abs(rhs))
            assert error < 2e-12
            assert lhs <= energy+1.5*k*norm2+1e-10
            tilt_rows.append(dict(kappa=k, trial=trial, transform_error=error))

            # These indicator integrals are diagnostics, not certified quadrature bounds.
            for pole in [peak, -peak, qexp(rng.normal(size=3))]:
                chord2 = np.sum((points-pole)**2, axis=1)
                for radius in [.1, .25, .5]:
                    mass = float(weights@(value2*(chord2<=radius*radius)))
                    upper = radius*radius*(4*energy+(6*k+1.75)*norm2)
                    assert mass <= upper+1e-10
                    cap_rows.append(dict(kappa=k, trial=trial, radius=radius,
                                         sampled_mass=mass/norm2, upper=upper/norm2))

        # Choose the Hardy pole opposite the quadrature axis: the rational
        # regularizer then has no unresolved angular singularity.
        points0, weights0, *_ = quadrature(0., peak)
        x0 = points0@peak
        value0, gradient0 = polynomial(points0, rng)
        energy0 = float(weights0@np.sum(gradient0*gradient0, axis=1))
        for regularizer in [.01, .1, 1.]:
            denominator = 1+x0+regularizer
            p0 = .25
            av = -p0*(p0+1)*(1-x0*x0)/denominator**2-3*p0*x0/denominator
            grad_log_v = -p0*(peak-x0[:,None]*points0)/denominator[:,None]
            completed = gradient0-value0[:,None]*grad_log_v
            left = energy0-float(weights0@(av*value0*value0))
            right = float(weights0@np.sum(completed*completed, axis=1))
            error = abs(left-right)/(1+abs(left)+abs(right))
            assert error < 3e-12
            hardy_rows.append(dict(regularizer=regularizer, square_identity_error=error))

    for radius in [0., .01, .25, .9, 1., 1.01, 2., 5.]:
        pole = qexp(rng.normal(size=3))
        for _ in range(100):
            q = qexp(rng.normal(size=3))
            z = float(np.sum((q-pole)**2))
            w2 = float(np.sum((q-radius*pole)**2))
            upper = 1/z+.75
            assert 1/w2 <= upper+1e-12
            potential_rows.append(dict(radius=radius, margin=upper-1/w2))
    return dict(tilt_transform=tilt_rows, smooth_Hardy_squares=hardy_rows,
                cap_diagnostics=cap_rows, radial_potential_diagnostics=potential_rows,
                cap_quadrature_is_rigorous_certificate=False)


def wilson_geometry_checks():
    rng = np.random.default_rng(2026111517)
    rows = []
    for n in [4, 6]:
        sites, edges, faces, _ = geometry(n)
        target = edges[(0,0,0,0),0]
        touching = faces[np.any(faces==target, axis=1)]
        neighbors = np.array([v for v in np.unique(touching) if v != target])
        assert len(neighbors) == 18 and len(touching) == 6
        for centered in [False, True]:
            if centered:
                field = np.zeros((len(edges),4))
                for (x,mu), index in edges.items():
                    field[index,0] = (-1.)**(x[mu]*sum(x[j] for j in range(4) if j != mu))
            else:
                field = qexp(.7*rng.normal(size=(len(edges),3)))
            base_parts = staple_parts(field, touching, target)
            if centered:
                assert np.linalg.norm(base_parts.sum(axis=0)) < 1e-14
            for component in [target, int(neighbors[0]), edges[(2,2,2,2),3]]:
                eligible = [int(f) for f in neighbors if f != component]
                assert len(eligible) == (17 if component in neighbors else 18)
                # Check every eligible conditional fiber, not just one choice.
                max_error = 0.
                staple_gradient_square = 0.
                total0 = base_parts.sum(axis=0)
                normalized0 = total0/math.sqrt(float(total0@total0)+1e-4)
                for changed in eligible:
                    affected = np.flatnonzero(np.any(touching==changed,axis=1))
                    assert len(affected) == 1
                    row = int(affected[0])
                    exterior = base_parts.sum(axis=0)-base_parts[row]
                    rotation = np.zeros((4,4))
                    old = field[changed].copy()
                    for axis in range(4):
                        field[changed] = np.eye(4)[axis]
                        parts = staple_parts(field, touching, target)
                        rotation[:,axis] = parts[row]
                        assert np.max(abs(np.delete(parts-base_parts,row,axis=0))) < 2e-14
                    assert np.max(abs(rotation.T@rotation-np.eye(4))) < 2e-14
                    ambient_w = rotation.T@normalized0
                    tangent_w = ambient_w-float(ambient_w@old)*old
                    staple_gradient_square += float(tangent_w@tangent_w)
                    assert float(tangent_w@tangent_w) <= 1+1e-13
                    for q in [old, qexp(rng.normal(size=3)), qexp(rng.normal(size=3))]:
                        field[changed] = q
                        total = staple_parts(field, touching, target).sum(axis=0)
                        error = float(np.max(abs(total-exterior-rotation@q)))
                        max_error = max(max_error,error)
                        assert error < 3e-14
                        r = np.linalg.norm(exterior)
                        if r > 1e-12:
                            pole = -exterior/r
                            z = float(np.sum((rotation@q-pole)**2))
                            w2 = float(total@total)
                            assert abs(w2-((r-1)**2+r*z)) < 1e-12
                            if w2 > 1e-20 and z > 1e-20:
                                assert 1/w2 <= 1/z+.75+1e-10
                    field[changed] = old
                    if centered:
                        assert abs(np.linalg.norm(exterior)-1) < 1e-14
                rows.append(dict(side=n, central_balanced=centered,
                                 component=component, eligible_neighbors=len(eligible),
                                 regularized_staple_partial_gradient_square=staple_gradient_square,
                                 maximum_affine_staple_error=max_error))
                assert staple_gradient_square <= 18+1e-12
    return rows


def comparison_checks():
    rows=[]
    rng=np.random.default_rng(2026111518)
    for beta in [1., 10., 100., 1000., 30000., 1e6]:
        b = (118/3)*beta+2.5
        new = 1/max(3., beta/math.sqrt(b)-.75)
        linear = min(1/3, 1.25*math.sqrt(b)/beta)
        old = min(1/3, 4*math.sqrt(192*beta+3.5)/beta)
        assert new <= linear+1e-15 <= old+1e-15
        # Opposite comparisons remain consistent with an arbitrarily small
        # candidate gradient gap; these are numbers, not computed eigenvalues.
        assert 1/new < 18*beta
        for epsilon in [2., .1, 1e-6, 1e-12]:
            candidate_gamma = epsilon/(epsilon+18*beta)
            assert candidate_gamma <= new*epsilon
            assert candidate_gamma <= epsilon/3
        # Jensen's bound on random finite probability laws for Y=w^-2.
        for _ in range(100):
            y = np.exp(rng.uniform(-4, 2*math.log(beta)+3, size=12))
            weights = rng.random(12); weights /= weights.sum()
            values = 1/np.maximum(3., beta/np.sqrt(y)-.75)
            averaged_bound = 1/max(3., beta/math.sqrt(float(weights@y))-.75)
            assert float(weights@values) <= averaged_bound+1e-13
        rows.append(dict(beta=beta, inverse_second_moment_bound=b,
                         original_comparison=old, improved_comparison=new,
                         implied_gap_multiplier=1/new,
                         reverse_comparison_nonclosure_verified=True))
    return rows


def main():
    result = dict(status='passed', symbolic=symbolic_checks(),
                  conditional=fiber_checks(), actual_Wilson_geometry=wilson_geometry_checks(),
                  comparisons=comparison_checks(),
                  low_oneform_inverse_second_moment_proof='analytical_in_companion_note',
                  exact_eigenform_inverse_8_over_3_moment_proof='analytical_in_companion_note',
                  fixed_finite_target_cutoff_cost_proof='analytical_in_companion_note',
                  higher_moment_for_component_dependent_targets_claimed=False,
                  global_heatbath_lower_gap_proved=False,
                  low_Wilson_eigenstates_sampled=False, physical_mass_gap_proved=False,
                  lean_verified=False)
    root = Path(__file__).resolve().parents[1]
    path = root/'tmp/ym-staple-small-ball-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], diagnostic=str(path),
                         fiber_transform_checks=len(result['conditional']['tilt_transform']),
                         smooth_Hardy_checks=len(result['conditional']['smooth_Hardy_squares']),
                         Wilson_geometry_cases=len(result['actual_Wilson_geometry']),
                         comparison_rows=result['comparisons']),indent=2))


if __name__ == '__main__':
    main()
