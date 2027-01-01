#!/usr/bin/env python3
"""Check a near-zero-mode obstruction to a flat-background Gaussian extension.

Uses original frame kernels, a direct quaternion Wilson plaquette, and
shifted-grid sums with the nearest mode removed. No actual-law variance
divergence, conditional Poincare theorem, or mass-gap proof is asserted.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_quadratic_kernel import bilinear_kernel, FACES
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_raw_quadratic import raw_pair, direct_jets

ROOT = Path(__file__).resolve().parents[1]


def kernel_checks():
    length, depth, radius, period = 3, 4, 21, 3060
    theta = np.pi/6
    q = np.array([0., theta, 0., 0.])
    locations, weights = roll_marginal(length, depth)
    wprime = float(np.real(weights@(1j*locations*np.exp(1j*theta*locations))))
    wprime_exact = -(40+24*np.sqrt(3))/81
    assert abs(wprime-wprime_exact) < 2e-15
    c = (80+48*np.sqrt(3))/27
    residue = (99328+57344*np.sqrt(3))/729
    full_residue = (104320+60224*np.sqrt(3))/729
    assert abs(2*c*c/(2-np.sqrt(3))-residue) < 3e-13
    records = []
    for epsilon in [0., .01, .001]+[1/(period*2**j) for j in range(8)]:
        p = np.array([epsilon, 0., 0., 0.])
        bond, curvature, _ = bilinear_kernel(p, q, length, depth)
        box = float(np.mean(np.cos(epsilon*np.arange(-radius, radius+1))))
        roll = float(weights@np.cos(epsilon*locations))
        factor = (box+roll)/2
        expected_bond = 1j*c*factor
        expected_curl = (1j-1)*expected_bond
        observed_bond = bond[2, 1, 2]
        observed_curl = curvature[FACES.index((1, 2)), 1, 2]
        raw = raw_pair(p, q, length, depth, 1, 2)[0]
        wtheta = ((1+np.sqrt(3))/3)**4
        expected_raw = 18j*roll*wtheta
        assert abs(raw-expected_raw) < 2e-13
        full = raw+observed_curl
        error = float(max(abs(expected_bond-observed_bond), abs(expected_curl-observed_curl)))
        assert error < 2e-12
        assert factor >= 1-(235/6)*epsilon**2-1e-14
        row = dict(epsilon=epsilon, box_characteristic=box, roll_characteristic=roll,
                   factor=factor, kernel_error=error,
                   bond_coefficient=[float(observed_bond.real), float(observed_bond.imag)],
                   curl_coefficient=[float(observed_curl.real), float(observed_curl.imag)],
                   raw_coefficient=[float(raw.real), float(raw.imag)],
                   recentered_full_coefficient=[float(full.real), float(full.imag)])
        if epsilon:
            weight = abs(observed_curl)**2/(4*np.sin(epsilon/2)**2*(2-np.sqrt(3)))
            scaled = float(epsilon**2*weight)
            assert abs(scaled-residue*factor**2*epsilon**2/(4*np.sin(epsilon/2)**2)) < 1e-11
            row.update(curl_squared_over_two_laplacians=float(weight),
                       epsilon_squared_times_weight=scaled,
                       epsilon_squared_times_full_weight=float(epsilon**2*abs(full)**2/
                           (4*np.sin(epsilon/2)**2*(2-np.sqrt(3)))),
                       covariance_symbol_single_pair_lower_at_beta_one=float(weight/(length**4*period**4)))
        records.append(row)
    assert abs(records[-1]['epsilon_squared_times_weight']-residue) < 2e-6
    assert abs(records[-1]['epsilon_squared_times_full_weight']-full_residue) < 2e-6
    raw_jet_checks = []
    for epsilon in [0., 1/period]:
        p = np.array([epsilon, 0., 0., 0.])
        observed, _, samples = direct_jets(p, q, length, depth, 1, 2)
        error = float(abs(observed-raw_pair(p, q, length, depth, 1, 2)[0]))
        assert error < 2e-12
        raw_jet_checks.append(dict(epsilon=epsilon, roll_samples=samples, error=error))
    return dict(block_length=length, depth=depth, radius=radius,
                compatible_fine_period=period, coarse_period=period//length,
                patch_buffer_100_R_plus_one_le_period=100*(radius+1)<=period,
                all_history_fits_checked=False,
                exact_residue='(99328+57344*sqrt(3))/729',
                numeric_residue=residue,
                exact_recentered_full_residue='(104320+60224*sqrt(3))/729',
                numeric_recentered_full_residue=full_residue,
                direct_raw_jet_checks=raw_jet_checks, checks=records)


def wilson_checks():
    records = []
    for epsilon, amplitude in itertools.product([.02, .1, .4, 1.], [.01, .05, .2]):
        h = qexp(np.array([0., 0., epsilon/2]))
        u = qexp(np.array([amplitude, 0., 0.]))
        loop = qmul(qmul(qmul(h, u), qinv(h)), qinv(u))
        # Chord form avoids subtracting two nearly equal real coordinates.
        action = float(np.sum((loop-np.array([1., 0., 0., 0.]))**2)/2)
        exact = float(2*np.sin(epsilon/2)**2*np.sin(amplitude)**2)
        error = abs(action-exact)
        assert error < 1e-15
        records.append(dict(epsilon=epsilon, amplitude=amplitude,
                            direct_wilson_plaquette_action=action,
                            closed_form_action=exact, error=error))
    return records


def retained_pair_checks():
    records = []
    length, depth = 3, 4
    locations, weights = roll_marginal(length, depth)
    # For independent standard real color planes X,Y, det(X,Y)=X^T M Y.
    form = np.array([[0., 1.], [-1., 0.]])
    wick_factor = float(np.trace(form@form.T))
    assert wick_factor == 2
    for epsilon in [0., .01, .001, .0001, .00001]:
        p = np.array([epsilon, 0., 0., 0.])
        q = -p
        raw = raw_pair(p, q, length, depth, 1, 2)[0]
        _, frame, _ = bilinear_kernel(p, q, length, depth)
        assert np.max(np.abs(frame)) == 0
        roll = float(weights@np.cos(epsilon*locations))
        expected = 18*roll**2
        assert abs(raw-expected) < 2e-13
        observed, _, samples = direct_jets(p, q, length, depth, 1, 2)
        error = float(abs(observed-expected))
        assert error < 2e-12
        row = dict(epsilon=epsilon, raw_coefficient=float(raw.real),
                   frame_curl_norm=float(np.linalg.norm(frame)),
                   direct_jet_error=error, roll_samples=samples)
        if epsilon:
            pole = wick_factor*abs(raw)**2/(4*np.sin(epsilon/2)**2)**2
            row.update(variance_weight=float(pole), epsilon_fourth_times_weight=float(epsilon**4*pole))
        records.append(row)
    assert abs(records[-1]['epsilon_fourth_times_weight']-648) < 2e-6
    return dict(real_space_wick_factor=wick_factor, exact_residue=648, checks=records)


def shifted_grid_checks():
    records = []
    geometries = [(3, 1), (3, 2), (3, 4), (3, 8), (5, 3), (7, 4)]
    offsets = [np.zeros(4), np.array([1e-6, 0, 0, 0]),
               np.array([.49, 0, 0, 0]), np.array([.5, -.5, .5, -.5]),
               np.array([.13, -.27, .41, -.09])]
    for length, coarse_period in geometries:
        period = length*coarse_period
        delta = 2*np.pi/coarse_period
        integers = np.rint(np.fft.fftfreq(period)*period).astype(int)
        grid = np.stack(np.meshgrid(*([integers]*4), indexing='ij'), axis=-1).reshape(-1, 4)
        keep = np.any(grid != 0, axis=1)
        for offset in offsets:
            points = delta*(grid+offset)
            points = (points+np.pi*length) % (2*np.pi*length)-np.pi*length
            norm2 = np.sum(points**2, axis=1)
            low = keep & (norm2<=1)
            high = keep & (norm2>1)
            low_l1 = float(delta**4*np.sum(1/norm2[low]))
            high_g = (1+np.abs(points[high, 0]))**(-2)/norm2[high]
            high_l2_squared = float(delta**4*np.sum(high_g**2))
            high_sup = float(np.max(high_g)) if len(high_g) else 0.
            assert np.min(np.sqrt(norm2[keep])) >= delta/2-2e-13
            assert low_l1 < 100 and high_l2_squared < 100 and high_sup <= 1
            records.append(dict(block_length=length, coarse_period=coarse_period,
                                cell_offset=offset.tolist(), retained_modes=int(keep.sum()),
                                minimum_retained_radius=float(np.min(np.sqrt(norm2[keep]))),
                                low_singular_l1=low_l1, high_g_l2_squared=high_l2_squared,
                                high_g_sup=high_sup))
    return records


def main():
    paths = ['scripts/probe_yang_mills_flat_holonomy.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_raw_quadratic.py',
             'scripts/probe_yang_mills_prediction_quadratic.py']
    report = dict(status='flat_holonomy_gaussian_extension_checks_passed',
                  kernel=kernel_checks(), wilson_plaquettes=wilson_checks(),
                  retained_pairs=retained_pair_checks(),
                  shifted_grids=shifted_grid_checks(),
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  uniform_all_flat_background_quadratic_gaussian_bound_refuted_analytically=True,
                  nearest_modes_removed_bound_is_analytic_not_lean=True,
                  actual_wilson_variance_divergence_claimed=False,
                  actual_nonlinear_predictor_bound_refuted=False,
                  conditional_actual_law_poincare_proved=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_flat_holonomy_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], kernel_cases=len(report['kernel']['checks']),
                         maximum_kernel_error=max(x['kernel_error'] for x in report['kernel']['checks']),
                         epsilon_squared_residue=report['kernel']['numeric_residue'],
                         epsilon_squared_full_residue=report['kernel']['numeric_recentered_full_residue'],
                         maximum_raw_jet_error=max(x['error'] for x in report['kernel']['direct_raw_jet_checks']),
                         smallest_epsilon=report['kernel']['checks'][-1]['epsilon'],
                         wilson_cases=len(report['wilson_plaquettes']),
                         maximum_wilson_error=max(x['error'] for x in report['wilson_plaquettes']),
                         retained_pair_cases=len(report['retained_pairs']['checks']),
                         maximum_retained_pair_jet_error=max(x['direct_jet_error'] for x in report['retained_pairs']['checks']),
                         shifted_grids=len(report['shifted_grids']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
