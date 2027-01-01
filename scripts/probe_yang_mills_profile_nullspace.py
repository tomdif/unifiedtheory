#!/usr/bin/env python3
"""Test the finite-profile obstruction using exact rational blind fields.

Profiles and fields depend on two transverse coordinates; omitted directions
are counted explicitly. Nullspaces and asymptotic coefficients are rational.
This is not a Wilson-law counterexample or a mass-gap proof.
"""
from __future__ import annotations

from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_quadratic_kernel import bilinear_kernel
from probe_yang_mills_prediction_quadratic import exp_jet, normalized_jet_mean, jet_product
from probe_yang_mills_predictor_branch import roll_marginal

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])
FACES = list(itertools.combinations(range(4), 2))


def nullspace(rows, columns):
    a = [[F(x) for x in row] for row in rows]
    pivots, lead = [], 0
    for col in range(columns):
        selected = next((r for r in range(lead, len(a)) if a[r][col]), None)
        if selected is None:
            continue
        a[lead], a[selected] = a[selected], a[lead]
        divisor = a[lead][col]
        a[lead] = [x/divisor for x in a[lead]]
        for r in range(len(a)):
            if r != lead and a[r][col]:
                factor = a[r][col]
                a[r] = [x-factor*y for x, y in zip(a[r], a[lead])]
        pivots.append(col); lead += 1
        if lead == len(a):
            break
    vectors = []
    for free in range(columns):
        if free in pivots:
            continue
        v = [F(0)]*columns; v[free] = F(1)
        for r, col in enumerate(pivots):
            v[col] = -a[r][free]
        vectors.append(v)
    return vectors, len(pivots)


def odd_basis(coarse):
    pairs = []
    for x in itertools.product(range(coarse), repeat=2):
        opposite = tuple((-v) % coarse for v in x)
        if x < opposite:
            pairs.append((x, opposite))
    basis = []
    for x, opposite in pairs:
        b = np.zeros((coarse, coarse), dtype=int); b[x] = 1; b[opposite] = -1
        basis.append(b)
    assert len(basis) == (coarse**2-4)//2
    return np.array(basis)


def lift(b):
    coarse = len(b); period = 3*coarse
    block = ((np.arange(period)+1)//3) % coarse
    return b[block[:, None], block[None, :]]


def derivative(a, axis):
    return np.roll(a, -1, axis=axis)-a


def roll_coarse(b):
    out = b.copy()
    for axis in range(2):
        out = (5*np.roll(out, 1, axis=axis)+17*out+5*np.roll(out, -1, axis=axis))/27
    return out


def make_case(coarse, catalog_size, seed):
    rng = np.random.default_rng(seed)
    period = 3*coarse
    basis = odd_basis(coarse)
    fine_basis = np.array([lift(b) for b in basis])
    profiles = rng.choice([-1, 1], size=(catalog_size, period, period, 4))
    profiles[:, 0, 0, :] = 1
    rows = []
    for profile in profiles:
        for direction in [1, 2]:
            rows.append([int(sum(np.sum(derivative(a, j)*derivative(profile[..., direction], j))
                                 for j in [0, 1])) for a in fine_basis])
    vectors, rank = nullspace(rows, len(basis))
    assert vectors
    # Choose one exact rational null vector; normalize without breaking its equations.
    vector = vectors[0]
    b = np.zeros((coarse, coarse), dtype=object)
    b[:] = F(0)
    for coefficient, base in zip(vector, basis):
        b += coefficient*base
    maximum = max(abs(x) for x in b.flat)
    b /= maximum
    a = lift(b)
    assert a[0, 0] == 0 and max(abs(x) for x in a.flat) == 1
    assert all(a[i, j] == -a[-i % period, -j % period] for i, j in itertools.product(range(period), repeat=2))
    for profile in profiles:
        for direction in [1, 2]:
            assert sum(np.sum(derivative(a, j)*derivative(profile[..., direction], j)) for j in [0, 1]) == 0
    h = roll_coarse(b)
    mean_q2 = F(18)*sum(x*x for x in h.flat)/(coarse**2)
    energy_q2 = F(36)*sum(x**4 for x in h.flat)  # total coarse energy divided by f^2
    assert mean_q2 > 0 and energy_q2 > 0
    exact_residues = []
    for profile in profiles:
        residue = F(0)
        details = []
        for direction in [1, 2]:
            eps = profile[..., direction]
            cuts = int(sum(np.count_nonzero(derivative(eps, j)) for j in [0, 1]))
            assert cuts > 0
            cubic = -sum(np.sum(derivative(eps, j)*derivative(a, j)**3) for j in [0, 1])/F(12)
            cubic += 2*np.sum(eps*a**3)
            residue += cubic*cubic/(4*cuts)
            details.append(dict(direction=direction, cuts=cuts, cubic_off_diagonal=str(cubic)))
        exact_residues.append(dict(sixth_order_excess=str(residue), details=details))
    return profiles, a, b, h, dict(coarse_period=coarse, fine_period=period,
        catalog_size=catalog_size, odd_coarse_dimension=len(basis), exact_constraint_rank=rank,
        rational_coarse_field=[[str(x) for x in row] for row in b],
        profile_sha256=hashlib.sha256(profiles.tobytes()).hexdigest(), seed=seed,
        exact_constraints_vanish=True, exact_mean_predictor_quadratic=str(mean_q2),
        exact_fourth_order_curvature_energy=str(energy_q2), exact_profile_residues=exact_residues)


def field(a, amplitude):
    out = np.broadcast_to(ONE, a.shape+(4, 4)).copy()
    out[..., 1, :] = qexp(amplitude*a[..., None]*np.array([1., 0., 0.]))
    out[..., 2, :] = qexp(amplitude*a[..., None]*np.array([0., 1., 0.]))
    return out


def shift(a, physical_axis):
    if physical_axis == 0:
        return np.roll(a, -1, axis=0)
    if physical_axis == 3:
        return np.roll(a, -1, axis=1)
    return a


def energy(links, profile, direction, q):
    varied = links.copy()
    power = np.where(profile[..., direction, None]>0, q, qinv(q))
    varied[..., direction, :] = qmul(varied[..., direction, :], power)
    value = 0.
    for i, j in FACES:
        if direction not in (i, j):
            continue
        loop = qmul(qmul(qmul(varied[..., i, :], shift(varied[..., j, :], i)),
                          qinv(shift(varied[..., i, :], j))), qinv(varied[..., j, :]))
        value += np.sum((loop-ONE)**2)/2
    return float(value)


def matrix(links, profile, direction):
    basis = np.eye(4)
    m = np.diag([energy(links, profile, direction, q) for q in basis])
    for i, j in itertools.combinations(range(4), 2):
        value = energy(links, profile, direction, (basis[i]+basis[j])/np.sqrt(2))
        m[i, j] = m[j, i] = value-(m[i, i]+m[j, j])/2
    return m


def coefficient_checks(profiles, a_exact, b_exact, h_exact, report):
    a = np.asarray(a_exact, dtype=float)
    h = np.asarray(h_exact, dtype=float)
    coarse, period = len(b_exact), len(a)
    locations, marginal = roll_marginal(3, 4)
    shifts = np.array(list(itertools.product(locations, repeat=2)))
    weights = np.array([marginal[i]*marginal[j] for i, j in itertools.product(range(len(locations)), repeat=2)])
    origins = 3*np.array(list(itertools.product(range(coarse), repeat=2)))
    samples = (origins[:, None, :]+shifts[None, :, :]) % period
    values = a[samples[..., 0], samples[..., 1]]
    assert np.max(np.abs(values@weights-h.ravel())) < 1e-14
    first = normalized_jet_mean(weights, exp_jet(3*values[..., None]*np.array([1., 0., 0.])))
    second = normalized_jet_mean(weights, exp_jet(3*values[..., None]*np.array([0., 1., 0.])))
    raw = jet_product([first, second, qinv(first), qinv(second)])[:, 2, 3]
    jet_error = float(np.max(np.abs(raw-18*h.ravel()**2)))
    assert jet_error < 2e-13
    records = []
    for amplitude in [.2, .1, .05, .025]:
        links = field(a, amplitude)
        residuals, off_diagonal_errors = [], []
        for r, profile in enumerate(profiles):
            excess = 0.
            for direction in range(4):
                m = matrix(links, profile, direction)
                bottom = np.linalg.eigvalsh(m)[0]
                excess += (m[0, 0]-bottom)/2
                if direction in [1, 2]:
                    eps = profile[..., direction]
                    expected = sum(np.sum(derivative(eps, j)*np.sin(amplitude*derivative(a, j))) for j in [0, 1])/2
                    expected += 2*np.sum(eps*np.sin(amplitude*a)**3*np.cos(amplitude*a))
                    off_diagonal_errors.append(abs(m[0, direction]-expected))
                else:
                    off_diagonal_errors.append(float(np.max(np.abs(m[0, 1:]))))
            assert excess > -2e-11
            residuals.append(max(0., float(excess)))
        assert max(off_diagonal_errors) < 2e-10
        qenergy = float(F(report['exact_fourth_order_curvature_energy']))*amplitude**4
        records.append(dict(amplitude=amplitude, normalized_profile_excesses=residuals,
                            maximum_excess=max(residuals), excess_over_amplitude_six=max(residuals)/amplitude**6,
                            normalized_predictor_quadratic_energy=qenergy,
                            curvature_energy_over_maximum_excess=qenergy/max(residuals),
                            exact_gradient_formula_error=max(off_diagonal_errors)))
    expected_max = max(float(F(x['sixth_order_excess'])) for x in report['exact_profile_residues'])
    assert expected_max > 0
    relative = abs(records[-1]['excess_over_amplitude_six']/expected_max-1)
    assert relative < .02
    assert records[-1]['curvature_energy_over_maximum_excess'] > 50*records[0]['curvature_energy_over_maximum_excess']
    return dict(raw_roll_jet_error=jet_error, exact_sixth_order_maximum=expected_max,
                last_sixth_order_relative_error=relative, scaling=records)


def nonlinear_gradient(profiles, a, basis=None):
    """Exact conditional first rows, and their Jacobian in coarse odd coordinates."""
    values, rows = [], []
    for profile in profiles:
        for direction in [1, 2]:
            eps = profile[..., direction]
            value = sum(np.sum(derivative(eps, j)*np.sin(derivative(a, j))) for j in [0, 1])/2
            value += 2*np.sum(eps*np.sin(a)**3*np.cos(a))
            values.append(value)
            if basis is not None:
                row = sum(np.sum(derivative(eps, j)[None]*np.cos(derivative(a, j))[None]
                                  *derivative(basis, j+1), axis=(1, 2)) for j in [0, 1])/2
                row += 2*np.sum(eps[None]*(3*np.sin(a)**2*np.cos(a)**2-np.sin(a)**4)[None]
                                *basis, axis=(1, 2))
                rows.append(row)
    return np.array(values), np.array(rows)


def nonlinear_zero_checks(profiles, b_exact):
    """Numerical IFT continuation only; exact existence is a separate topological argument."""
    basis = odd_basis(len(b_exact))
    fine_basis = np.array([lift(b) for b in basis], dtype=float)
    b = np.asarray(b_exact, dtype=float)
    z = np.sum(basis*b[None], axis=(1, 2))/2
    _, linear = nonlinear_gradient(profiles, np.zeros_like(fine_basis[0]), fine_basis)
    assert np.linalg.matrix_rank(linear) == len(linear)
    row_space, _ = np.linalg.qr(linear.T, mode='reduced')
    assert np.max(np.abs(linear@z)) < 1e-12
    records = []
    for amplitude in [.05, .025, .0125]:
        initial = amplitude*z
        x = initial.copy()
        for step in range(10):
            a = np.einsum('k,kij->ij', x, fine_basis)
            value, jacobian = nonlinear_gradient(profiles, a, fine_basis)
            if np.max(np.abs(value)) < 5e-13:
                break
            x -= row_space@np.linalg.solve(jacobian@row_space, value)
        a = np.einsum('k,kij->ij', x, fine_basis)
        value, _ = nonlinear_gradient(profiles, a)
        opposite, _ = nonlinear_gradient(profiles, -a)
        assert np.max(np.abs(value)) < 1e-12
        assert np.max(np.abs(value+opposite)) < 1e-14
        # The fixed nullspace component prevents convergence to the zero field.
        assert np.linalg.norm(x-row_space@(row_space.T@x)-initial) < 1e-12
        links = field(a, 1.)
        max_excess, max_off_diagonal, minimum_block_gap = 0., 0., float('inf')
        for profile in profiles:
            excess = 0.
            for direction in range(4):
                m = matrix(links, profile, direction)
                excess += (m[0, 0]-np.linalg.eigvalsh(m)[0])/2
                max_off_diagonal = max(max_off_diagonal, float(np.max(np.abs(m[0, 1:]))))
                minimum_block_gap = min(minimum_block_gap, float(np.linalg.eigvalsh(m[1:, 1:]-m[0, 0]*np.eye(3))[0]))
            max_excess = max(max_excess, abs(float(excess)))
        assert max_excess < 2e-10 and max_off_diagonal < 2e-10 and minimum_block_gap > 0
        corrected = np.einsum('k,kij->ij', x, basis)
        mean_q2 = float(18*np.mean(roll_coarse(corrected)**2))
        lower_bound = float(18*(7/27)**4*np.mean(corrected**2))
        assert mean_q2 >= lower_bound > 0
        records.append(dict(amplitude=amplitude, iterations=step,
                            coarse_field=corrected.tolist(), maximum_gradient_residual=float(np.max(np.abs(value))),
                            direct_matrix_excess_error=max_excess, direct_matrix_off_diagonal_error=max_off_diagonal,
                            minimum_imaginary_block_gap=minimum_block_gap,
                            correction_norm=float(np.linalg.norm(x-initial)),
                            mean_predictor_quadratic=mean_q2, quantitative_positive_lower_bound=lower_bound,
                            numerical_root_is_not_an_exact_certificate=True))
    return records


def direct_frame_checks(a_exact):
    """Use original route permutations and all four original roll coordinates."""
    a = np.asarray(a_exact, dtype=float); period = len(a)
    locations, marginal = roll_marginal(3, 4)
    indices = np.array(list(itertools.product(range(len(locations)), repeat=4)))
    points, mass = locations[indices], np.prod(marginal[indices], axis=1)
    patch = np.arange(-21, 22)

    def frame(origin):
        x0 = (origin[0]+points[:, 0]) % period
        x3 = (origin[1]+points[:, 3]) % period
        z0 = (origin[0]+patch) % period
        z3 = (origin[1]+patch) % period
        averages = {(False, False): a[x0, x3],
                    (True, False): np.mean(a[z0[None, :], x3[:, None]], axis=1),
                    (False, True): np.mean(a[x0[:, None], z3[None, :]], axis=1),
                    (True, True): np.full(len(points), np.mean(a[z0[:, None], z3[None, :]]))}
        route_scales = []
        for active in [1, 2]:
            scale = sum(averages[(order.index(0)<order.index(active), order.index(3)<order.index(active))]
                        for order in itertools.permutations(range(4)))/24
            route_scales.append(scale)
        assert np.max(np.abs(route_scales[0]-route_scales[1])) < 1e-14
        closed = averages[(False, False)]/3+(averages[(True, False)]+averages[(False, True)])/6+averages[(True, True)]/3
        error = float(np.max(np.abs(route_scales[0]-closed)))
        eta = np.c_[route_scales[0]*points[:, 1], route_scales[1]*points[:, 2], np.zeros(len(points))]
        return eta, error

    maximum_bond, maximum_formula, maximum_mean = 0., 0., 0.
    for origin in [(0, 0), (3, 3), (period//2, 0)]:
        source, error = frame(origin)
        maximum_formula = max(maximum_formula, error)
        maximum_mean = max(maximum_mean, float(np.max(np.abs(mass@source))))
        for axis in range(4):
            end = (origin[0]+3*(axis==0), origin[1]+3*(axis==3))
            target, error = frame(end)
            maximum_formula = max(maximum_formula, error)
            segment = np.zeros_like(source)
            if axis in [1, 2]:
                segment[:, axis-1] = 3*a[(origin[0]+points[:, 0]) % period, (origin[1]+points[:, 3]) % period]
            bond = mass@(np.cross(source+target, segment)-np.cross(source, target))
            maximum_bond = max(maximum_bond, float(np.max(np.abs(bond))))
    assert max(maximum_bond, maximum_formula, maximum_mean) < 1e-12
    return dict(original_route_formula_error=maximum_formula, maximum_frame_bond=maximum_bond,
                maximum_first_recentering=maximum_mean, roll_samples=len(points), route_orders=24)


def full_dimensional_checks():
    """Check unrestricted 4D profiles and the degenerate, longitudinal case."""
    period, coarse = 12, 4
    rng = np.random.default_rng(2026111347)
    basis = odd_basis(coarse)
    b = np.einsum('k,kij->ij', rng.normal(size=len(basis)), basis)
    b *= .1/np.max(np.abs(b))
    small = lift(b)
    a = np.broadcast_to(small[:, None, None, :], (period,)*4)
    links = field(a, 1.)
    longitudinal = np.empty((period,)*4+(4,), dtype=int)
    for direction in range(4):
        signs = rng.choice([-1, 1], size=period); signs[0] = 1
        shape = [1]*4; shape[direction] = period
        longitudinal[..., direction] = signs.reshape(shape)
    arbitrary = rng.choice([-1, 1], size=(period,)*4+(4,))
    arbitrary[0, 0, 0, 0] = 1
    profiles = [np.ones_like(arbitrary), longitudinal, arbitrary]

    def full_energy(profile, direction, q):
        varied = links.copy()
        varied[..., direction, :] = qmul(varied[..., direction, :],
            np.where(profile[..., direction, None]>0, q, qinv(q)))
        out = 0.
        for i, j in FACES:
            if direction in (i, j):
                loop = qmul(qmul(qmul(varied[..., i, :], np.roll(varied[..., j, :], -1, axis=i)),
                                   qinv(np.roll(varied[..., i, :], -1, axis=j))), qinv(varied[..., j, :]))
                out += np.sum((loop-ONE)**2)/2
        return out

    records = []
    for name, profile in zip(['uniform', 'longitudinal', 'unrestricted_four_dimensional'], profiles):
        directions = []
        for direction in range(4):
            qbasis = np.eye(4)
            m = np.diag([full_energy(profile, direction, q) for q in qbasis])
            for i, j in itertools.combinations(range(4), 2):
                m[i, j] = m[j, i] = full_energy(profile, direction, (qbasis[i]+qbasis[j])/np.sqrt(2))-(m[i, i]+m[j, j])/2
            expected = np.zeros(3)
            if direction in [1, 2]:
                eps = profile[..., direction]
                expected[direction-1] = sum(np.sum(derivative(eps, j)*np.sin(derivative(a, j))) for j in [0, 3])/2
                expected[direction-1] += 2*np.sum(eps*np.sin(a)**3*np.cos(a))
            error = float(np.max(np.abs(m[0, 1:]-expected)))
            excess = float(m[0, 0]-np.linalg.eigvalsh(m)[0])
            assert error < 1e-9
            if name != 'unrestricted_four_dimensional':
                assert abs(excess) < 1e-9
            cuts = sum(np.count_nonzero(derivative(profile[..., direction], j)) for j in range(4) if j != direction)
            directions.append(dict(direction=direction, transverse_cuts=int(cuts), gradient_formula_error=error,
                                   conditional_excess=excess))
        records.append(dict(profile=name, directions=directions))
    return records


def main():
    cases = []
    for coarse, count, seed in [(4, 2, 2026111344), (6, 5, 2026111345), (8, 8, 2026111346)]:
        profiles, a, b, h, report = make_case(coarse, count, seed)
        report['checks'] = coefficient_checks(profiles, a, b, h, report)
        report['nonlinear_zero_checks'] = nonlinear_zero_checks(profiles, b)
        report['direct_original_frame_checks'] = direct_frame_checks(a)
        report['periodic_extension'] = dict(fine_period=6120, coarse_period=2040,
            repetition_factor=6120//(3*coarse), patch_buffer_satisfied=2200<=6120,
            predictor_mean_unchanged=True, all_history_fits_checked=False)
        cases.append(report)
    kernel_errors = []
    for p, q in [(np.array([.27, 0, 0, .31]), np.array([-.43, 0, 0, .13])),
                 (np.zeros(4), np.array([.19, 0, 0, -.37]))]:
        bond, curvature, _ = bilinear_kernel(p, q, 3, 4)
        error = float(max(np.max(np.abs(bond[:, 1, 2])), np.max(np.abs(curvature[:, 1, 2]))))
        assert error < 1e-12
        kernel_errors.append(error)
    paths = ['scripts/probe_yang_mills_profile_nullspace.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_predictor_branch.py']
    result = dict(status='finite_profile_nullspace_obstruction_checks_passed', cases=cases,
                  full_dimensional_profile_checks=full_dimensional_checks(),
                  original_frame_kernel_errors=kernel_errors,
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  universal_catalog_lower_bound_is_analytic_not_lean=True,
                  exact_blind_field_existence_uses_borsuk_ulam=True,
                  topological_reference='https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/11/borsuk.pdf',
                  exact_zero_existence_numerically_certified=False,
                  actual_wilson_weighted_predictor_bound_refuted=False,
                  actual_law_covariance_closure_proved=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_profile_nullspace_diagnostic.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], cases=[dict(coarse=c['coarse_period'], profiles=c['catalog_size'],
        dimension=c['odd_coarse_dimension'], rank=c['exact_constraint_rank'],
        raw_jet_error=c['checks']['raw_roll_jet_error'], sixth_relative_error=c['checks']['last_sixth_order_relative_error'],
        ratio_growth=c['checks']['scaling'][-1]['curvature_energy_over_maximum_excess']/c['checks']['scaling'][0]['curvature_energy_over_maximum_excess']) for c in cases],
        original_frame_kernel_errors=kernel_errors, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
