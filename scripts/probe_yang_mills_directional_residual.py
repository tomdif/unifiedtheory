#!/usr/bin/env python3
"""Check zero directional excess with nonzero original predictor curvature.

The explicit field is periodic, noncommuting, and arbitrarily near identity.
This refutes a deterministic comparison in the stated common coordinates;
it is not a counterexample to a Wilson-weighted bound or to a mass gap.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_prediction_quadratic import exp_jet, normalized_jet_mean, jet_product
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_kernel import bilinear_kernel
from probe_yang_mills_compact_zero_mode import bingham_energy

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def sign_pattern(x, period):
    return np.where(np.asarray(x) % period < period//2, 1, -1)


def field(period, amplitude):
    links = np.broadcast_to(ONE, (period, 4, 4)).copy()
    signs = sign_pattern(np.arange(period), period)
    links[:, 1] = qexp(amplitude*signs[:, None]*np.array([1., 0., 0.]))
    links[:, 2] = qexp(amplitude*signs[:, None]*np.array([0., 1., 0.]))
    return links


def faces(links):
    loops = []
    for i, j in itertools.combinations(range(4), 2):
        shifted_j = np.roll(links[:, j], -1, axis=0) if i == 0 else links[:, j]
        shifted_i = np.roll(links[:, i], -1, axis=0) if j == 0 else links[:, i]
        loops.append(qmul(qmul(qmul(links[:, i], shifted_j), qinv(shifted_i)), qinv(links[:, j])))
    return np.array(loops)


def normalized_directional_energy(links, axis, rotation):
    varied = links.copy(); varied[:, axis] = qmul(varied[:, axis], rotation)
    energy = np.sum((faces(varied)-ONE)**2, axis=-1)/2
    return float(sum(energy[k].sum() for k, face in enumerate(itertools.combinations(range(4), 2))
                     if axis in face))


def exact_matrices(period, amplitude):
    # Matrices are divided by f^3, the number of identical transverse sites.
    u, v = np.sin(amplitude)**2, np.cos(amplitude)**2
    low, high = 4*u+2*period*u*u, 4*u+2*period*u*v
    return np.array([np.diag([8*u, 2*period*u, 2*period*u, (4*period-8)*u]),
                     np.diag([low, high, low, high]),
                     np.diag([low, low, high, high]),
                     np.diag([0., 2*period*u, 2*period*u, 4*period*u])])


def residual_checks():
    rng = np.random.default_rng(2026111342)
    records = []
    cases = list(itertools.product([6, 18, 30], [.02, .1, .3, .6]))+[(3060, .1)]
    for period, amplitude in cases:
        links = field(period, amplitude)
        expected = exact_matrices(period, amplitude)
        matrices = []
        for axis in range(4):
            matrix = np.diag([normalized_directional_energy(links, axis, q) for q in np.eye(4)])
            for i, j in itertools.combinations(range(4), 2):
                value = normalized_directional_energy(links, axis, (np.eye(4)[i]+np.eye(4)[j])/np.sqrt(2))
                matrix[i, j] = matrix[j, i] = value-(matrix[i, i]+matrix[j, j])/2
            matrices.append(matrix)
        matrices = np.array(matrices)
        error = float(np.max(np.abs(matrices-expected)))
        assert error < 2e-10
        minima = np.linalg.eigvalsh(matrices)[:, 0]
        actual = matrices[:, 0, 0]
        excess = float((actual-minima).sum()/2)
        assert abs(excess) < 2e-10
        total = float(np.sum((faces(links)-ONE)**2)/2)
        target_total = 8*np.sin(amplitude)**2+2*period*np.sin(amplitude)**4
        assert abs(total-target_total) < 2e-10
        mean = faces(links)[3, :, 1:].mean(axis=0)  # face (1,2)
        target_mean = np.array([0., 0., .5*np.sin(2*amplitude)**2])
        assert np.max(np.abs(mean-target_mean)) < 2e-13
        # The diagonal formulas give q=1 a global minimum, not just stationarity.
        random_gap_min = float('inf')
        for axis in range(4):
            for _ in range(4):
                q = rng.normal(size=4); q /= np.linalg.norm(q)
                value = normalized_directional_energy(links, axis, q)
                assert abs(value-q@expected[axis]@q) < 2e-10
                random_gap_min = min(random_gap_min, value-expected[axis, 0, 0])
        records.append(dict(period=period, amplitude=amplitude, normalized_by_transverse_sites=period**3,
                            matrix_error=error, normalized_excess=excess,
                            normalized_action=total, conditional_minima=minima.tolist(),
                            mean_fine_face_12=mean.tolist(), random_gap_min=random_gap_min))
    return records


def four_dimensional_check():
    period, amplitude = 6, .13
    small = field(period, amplitude)
    full = np.broadcast_to(small[:, None, None, None], (period,)*4+(4, 4)).copy()
    energy = 0.
    for i, j in itertools.combinations(range(4), 2):
        loop = qmul(qmul(qmul(full[..., i, :], np.roll(full[..., j, :], -1, axis=i)),
                          qinv(np.roll(full[..., i, :], -1, axis=j))), qinv(full[..., j, :]))
        energy += np.sum((loop-ONE)**2)/2
    reduced = np.sum((faces(small)-ONE)**2)/2*period**3
    assert abs(energy-reduced) < 2e-11
    return dict(period=period, full_four_dimensional_action=float(energy),
                reduced_action=float(reduced), error=float(abs(energy-reduced)))


def predictor_checks():
    length, depth, radius = 3, 4, 21
    locations, weights = roll_marginal(length, depth)
    integer_weights = np.rint(weights*81).astype(int)
    assert integer_weights.tolist() == [1, 4, 10, 16, 19, 16, 10, 4, 1]
    records = []
    for period in [18, 30, 3060]:
        coarse = period//length
        signs = sign_pattern(length*np.arange(coarse)[:, None]+locations, period)
        numerator = signs@integer_weights
        mean_square = Fraction(int(numerator@numerator), 81**2*coarse)
        assert mean_square == 1-Fraction(5360, 2187*coarse)
        coefficient = 2*length**2*mean_square
        first = exp_jet(length*signs[..., None]*np.array([1., 0., 0.]))
        second = exp_jet(length*signs[..., None]*np.array([0., 1., 0.]))
        u, v = normalized_jet_mean(weights, first), normalized_jet_mean(weights, second)
        raw = jet_product([u, v, qinv(u), qinv(v)])[:, 2, 1:]
        target = np.zeros_like(raw); target[:, 2] = 2*length**2*(numerator/81)**2
        error = float(np.max(np.abs(raw-target)))
        assert error < 2e-13
        assert abs(raw[:, 2].mean()-float(coefficient)) < 2e-13
        # Original frame response: eta(Y)=c(Y0)(Y1 e1+Y2 e2), with
        # c=(patch-average sigma + sigma(x0+Y0))/2. Center and roll means vanish.
        indices = np.array(list(itertools.product(range(len(locations)), repeat=4)))
        points, mass = locations[indices], np.prod(weights[indices], axis=1)
        max_bond = 0.
        for origin in [0, length, period//2, period//2-length]:
            def eta(x):
                patch_mean = np.mean(sign_pattern(x+np.arange(-radius, radius+1), period))
                scale = (patch_mean+sign_pattern(x+points[:, 0], period))/2
                return scale[:, None]*np.c_[points[:, 1], points[:, 2], np.zeros(len(points))]
            source = eta(origin)
            for axis in range(4):
                target_eta = eta(origin+length) if axis == 0 else source
                segment = np.zeros_like(source)
                if axis in (1, 2):
                    segment[:, axis-1] = length*sign_pattern(origin+points[:, 0], period)
                bond = mass@(np.cross(source+target_eta, segment)-np.cross(source, target_eta))
                max_bond = max(max_bond, float(np.max(np.abs(bond))))
        assert max_bond < 2e-13
        records.append(dict(fine_period=period, coarse_period=coarse,
                            exact_smoothed_sign_square=str(mean_square),
                            exact_mean_original_predictor_quadratic_coefficient=str(coefficient),
                            numeric_coefficient=float(coefficient), raw_jet_error=error,
                            direct_original_frame_bond_error=max_bond,
                            patch_buffer_satisfied=100*(radius+1)<=period))
    kernel_errors = []
    for p0, q0 in [(0., 0.), (.27, -.43), (np.pi/9, -np.pi/9), (0., .31)]:
        bond, curvature, _ = bilinear_kernel(np.array([p0, 0., 0., 0.]),
                                             np.array([q0, 0., 0., 0.]), length, depth)
        error = float(max(np.max(np.abs(bond[:, 1, 2])), np.max(np.abs(curvature[:, 1, 2]))))
        assert error < 2e-12
        kernel_errors.append(error)
    return dict(block_length=length, depth=depth, radius=radius,
                real_space_cases=records, separate_fourier_kernel_errors=kernel_errors,
                selected_frame_taylor_application_lean_verified=False,
                all_history_fits_checked=False)


def profiled_checks():
    rng = np.random.default_rng(2026111343)
    rows = []
    for period, amplitude in [(6, .1), (18, .3), (30, .6), (3060, .1)]:
        links = field(period, amplitude)
        signs = sign_pattern(np.arange(period), period)
        u = np.sin(amplitude)**2
        errors = []
        for axis in [1, 2]:
            diagonal = [0., 4+2*period*u, 4., 4+2*period*u] if axis == 1 else [0., 4., 4+2*period*u, 4+2*period*u]
            matrix = np.diag(diagonal)
            for _ in range(8):
                q = rng.normal(size=4); q /= np.linalg.norm(q)
                varied = links.copy()
                varied[:, axis] = np.where(signs[:, None]>0, q, qinv(q))
                energy = np.sum((faces(varied)-ONE)**2, axis=-1)/2
                value = sum(energy[k].sum() for k, face in enumerate(itertools.combinations(range(4), 2)) if axis in face)
                errors.append(abs(value-q@matrix@q))
        assert max(errors) < 2e-10
        residual = 4*u+2*period*u*u
        full_action = 8*u+2*period*u*u
        assert full_action <= 2*residual+1e-13
        rows.append(dict(period=period, amplitude=amplitude,
                         normalized_profiled_excess=residual,
                         normalized_full_action=full_action,
                         matrix_error=max(errors)))

    # Arbitrary fixed signs on a genuine four-dimensional lattice, including
    # neighbor edges carrying opposite exponents. This verifies that all
    # direction-i plaquette terms remain quadratic in the common quaternion.
    period = 2
    base = rng.normal(size=(period,)*4+(4, 4))
    base /= np.linalg.norm(base, axis=-1)[..., None]
    base[0, 0, 0, 0] = ONE
    rotations = rng.normal(size=(4, 4)); rotations /= np.linalg.norm(rotations, axis=1)[:, None]
    signs = rng.choice([-1, 1], size=(period,)*4+(4,))
    signs[0, 0, 0, 0] = 1
    generic = []
    for axis in range(4):
        def energy(q):
            g = rotations.copy(); g[axis] = q
            powers = np.where(signs[..., None]>0, g, qinv(g))
            varied = qmul(base, powers)
            value = 0.
            for i, j in itertools.combinations(range(4), 2):
                if axis not in (i, j):
                    continue
                loop = qmul(qmul(qmul(varied[..., i, :], np.roll(varied[..., j, :], -1, axis=i)),
                                  qinv(np.roll(varied[..., i, :], -1, axis=j))), qinv(varied[..., j, :]))
                value += np.sum(1-loop[..., 0])
            return float(value)
        matrix = np.diag([energy(e) for e in np.eye(4)])
        for i, j in itertools.combinations(range(4), 2):
            mixed = energy((np.eye(4)[i]+np.eye(4)[j])/np.sqrt(2))
            matrix[i, j] = matrix[j, i] = mixed-(matrix[i, i]+matrix[j, j])/2
        eigenvalues = np.linalg.eigvalsh(matrix)
        assert eigenvalues[0] >= -1e-12
        error = 0.
        for _ in range(12):
            q = rng.normal(size=4); q /= np.linalg.norm(q)
            error = max(error, abs(energy(q)-q@matrix@q))
        assert error < 2e-11
        conditional = []
        for beta in [1., 10., 100.]:
            excess = bingham_energy(beta*(eigenvalues[1:]-eigenvalues[0]))
            assert excess <= 3+1e-9
            conditional.append(dict(beta=beta, beta_times_mean_excess=excess))
        generic.append(dict(direction=axis, eigenvalues=eigenvalues.tolist(),
                            matrix_error=error, conditional_checks=conditional))
    return dict(matching_profile_cases=rows, arbitrary_four_dimensional_signs=generic)


def rational_certificate():
    """Ordered quaternion arithmetic over Q, without unit-vector square roots."""
    zero, one = Fraction(0), Fraction(1)
    identity = (one, zero, zero, zero)
    basis = [tuple(Fraction(i == j) for i in range(4)) for j in range(4)]

    def mul(a, b):
        ar, ax, ay, az = a; br, bx, by, bz = b
        return (ar*br-ax*bx-ay*by-az*bz, ar*bx+ax*br+ay*bz-az*by,
                ar*by-ax*bz+ay*br+az*bx, ar*bz+ax*by-ay*bx+az*br)

    def conjugate(a):
        return (a[0], -a[1], -a[2], -a[3])

    records = []
    for period, parameter in itertools.product([6, 18, 3060], [Fraction(1, 10), Fraction(1, 100)]):
        cosine = (1-parameter**2)/(1+parameter**2)
        sine = 2*parameter/(1+parameter**2)
        assert cosine**2+sine**2 == 1
        u = sine**2
        low, high = 4*u+2*period*u*u, 4*u+2*period*u*(1-u)
        expected = [[8*u, 2*period*u, 2*period*u, (4*period-8)*u],
                    [low, high, low, high], [low, low, high, high],
                    [zero, 2*period*u, 2*period*u, 4*period*u]]

        def energy(axis, q):
            norm2 = sum(x*x for x in q)
            total = zero
            for current_sign, next_sign, multiplicity in [(1, 1, period//2-1),
                                                          (-1, -1, period//2-1),
                                                          (1, -1, 1), (-1, 1, 1)]:
                def links(sign):
                    out = [identity, (cosine, sign*sine, zero, zero),
                           (cosine, zero, sign*sine, zero), identity]
                    out[axis] = mul(out[axis], q)
                    return out
                first, following = links(current_sign), links(next_sign)
                for i, j in itertools.combinations(range(4), 2):
                    if axis not in (i, j):
                        continue
                    shifted_j = following[j] if i == 0 else first[j]
                    shifted_i = following[i] if j == 0 else first[i]
                    loop = mul(mul(mul(first[i], shifted_j), conjugate(shifted_i)), conjugate(first[j]))
                    # Homogeneous extension to nonunit q: replace the constant
                    # plaquette term 1 with |q|^2, retaining conjugation.
                    total += multiplicity*(norm2-loop[0])
            return total

        for axis in range(4):
            diagonal = [energy(axis, q) for q in basis]
            assert diagonal == expected[axis]
            assert min(diagonal) == diagonal[0]
            for i, j in itertools.combinations(range(4), 2):
                summed = tuple(a+b for a, b in zip(basis[i], basis[j]))
                assert energy(axis, summed)-diagonal[i]-diagonal[j] == 0
        action = 8*u+2*period*u*u
        assert sum(row[0] for row in expected)/2 == action and action > 0
        mean_curvature = 2*sine**2*cosine**2
        assert mean_curvature > 0
        loop_pair = []
        for sign in [-1, 1]:
            first, second = (cosine, sign*sine, zero, zero), (cosine, zero, sign*sine, zero)
            loop_pair.append(mul(mul(mul(first, second), conjugate(first)), conjugate(second)))
        assert tuple((a+b)/2 for a, b in zip(loop_pair[0][1:], loop_pair[1][1:])) == (zero, zero, mean_curvature)
        records.append(dict(period=period, tangent_half_angle=str(parameter),
                            sine=str(sine), cosine=str(cosine),
                            diagonal_entries=[[str(v) for v in row] for row in expected],
                            all_off_diagonal_entries_exactly_zero=True,
                            directional_excess_exactly_zero=True,
                            normalized_action=str(action), mean_face_12_color_3=str(mean_curvature)))
    return records


def main():
    paths = ['scripts/probe_yang_mills_directional_residual.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_compact_zero_mode.py']
    report = dict(status='directional_residual_predictor_witness_checks_passed',
                  directional=residual_checks(), full_lattice=four_dimensional_check(),
                  predictor=predictor_checks(),
                  profiles=profiled_checks(),
                  rational_certificate=rational_certificate(),
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  deterministic_excess_only_predictor_comparison_refuted_analytically=True,
                  fixed_profile_wilson_excess_bound_is_analytic_not_lean=True,
                  finite_catalog_selection_bound_is_analytic_not_lean=True,
                  wilson_weighted_predictor_bound_refuted=False,
                  actual_law_residual_control_proved=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_directional_residual_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], directional_cases=len(report['directional']),
                         matrix_error=max(x['matrix_error'] for x in report['directional']),
                         full_lattice=report['full_lattice'], predictor=report['predictor'],
                         profile_cases=len(report['profiles']['matching_profile_cases']),
                         arbitrary_profile_matrices=len(report['profiles']['arbitrary_four_dimensional_signs']),
                         exact_rational_cases=len(report['rational_certificate']),
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
