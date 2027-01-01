#!/usr/bin/env python3
"""Check ingredients of the shape bounds for the original canonical lift.

These are diagnostic comparisons, not a mass-gap certificate. Small transport
arrays test the general frame Hessian calculation; they are not valid RG
patches. The nonlinear original flow and a Selected history are not computed.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_volume_growth import original_symbol

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def low_alias_checks():
    rows = []
    with mp.workdps(110):
        modes = [[0]*4, [mp.pi]*4, list(map(mp.mpf, ['.2', '-.7', '.5', '1.1']))]
        for length, depth, mode in itertools.product([3, 5, 11], [4, 9, 16, 32, 64], modes):
            radius = (depth+3)*length
            q = [x/length for x in mode]
            box = [mp.sin((2*radius+1)*x/2)/((2*radius+1)*mp.sin(x/2)) if x else mp.mpf(1) for x in q]
            roll = [(mp.sin(length*x/2)/(length*mp.sin(x/2)))**depth if x else mp.mpf(1) for x in q]
            w = mp.fprod(roll)
            df = mp.matrix([mp.expm1(1j*x) for x in q])
            dc = mp.matrix([mp.expm1(1j*x) for x in mode])
            frame = mp.matrix(1, 4)
            for axis in range(4):
                before_axes = [j for j in range(4) if j != axis]
                c0, cw = mp.mpf(0), mp.mpf(0)
                for count in range(4):
                    for before in itertools.combinations(before_axes, count):
                        after = [j for j in before_axes if j not in before]
                        weight = mp.mpf(1)/(4*math.comb(3, count))
                        left = mp.fprod(box[j] for j in before)
                        c0 += weight*left
                        cw += weight*left*mp.fprod(roll[j] for j in after)
                frame[axis] = ((box[axis]-1)*c0-(box[axis]-roll[axis])*cw)/df[axis] if q[axis] else 0
            diagonal = mp.diag([w*mp.fsum(mp.exp(1j*x*j) for j in range(length)) for x in q])
            b = diagonal-dc*frame
            inverse = (mp.eye(4)+df*frame)*diagonal**-1
            residual = max(abs(x) for x in b*inverse-mp.eye(4))
            gradient = abs((frame*df)[0]-(w-1))
            scale = max(abs(x) for x in inverse)
            scaled = np.array([[complex(inverse[i, j]/scale) for j in range(4)] for i in range(4)])
            norm = mp.mpf(float(np.linalg.norm(scaled, 2)))*scale
            bound = (1+12*mp.pi*(depth+3))*(mp.pi/2)**(4*depth+1)/length
            assert residual < mp.mpf('1e-45') and gradient < mp.mpf('1e-100')
            assert norm <= bound and max(abs(x) for x in frame) <= 3*radius
            rows.append(dict(block_length=length, rolls=depth, coarse_mode=[float(x) for x in mode],
                             working_decimal_digits=110, inverse_identity_error=float(residual),
                             frame_gradient_identity_error=float(gradient),
                             inverse_norm=float(norm), analytic_inverse_bound=float(bound),
                             norm_over_bound=float(norm/bound),
                             low_alias_only_used_to_bound_original_full_gram=True))
    return rows


def full_alias_checks():
    rows = []
    length = 3
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    for depth, mode in itertools.product([4, 9], [[0.]*4, [.2, -.7, .5, 1.1], [1.3, -.5, .8, 2.1]]):
        k = np.asarray(mode)
        q = (k+2*np.pi*aliases)/length
        b = original_symbol(q, length, depth)
        x = b.transpose(1, 0, 2).reshape(4, -1)/length**2
        u, sigma, vh = np.linalg.svd(x, full_matrices=False)
        inverse = (vh.conj().T/sigma)@u.conj().T
        residual = float(abs(x@inverse-np.eye(4)).max())
        h = (1+12*np.pi*(depth+3))*(np.pi/2)**(4*depth+1)/length
        assert residual < 1e-10 and 1/sigma[-1] <= length**2*h
        rows.append(dict(block_length=length, rolls=depth, coarse_mode=mode,
                         original_alias_count=length**4, canonical_right_inverse_error=residual,
                         canonical_inverse_norm=float(1/sigma[-1]),
                         analytic_canonical_inverse_norm_bound=float(length**2*h),
                         all_fine_aliases_retained=True, nonlinear_flow_not_evaluated=True))
    return rows


def exp_second_jet(xi, eta):
    """Quaternion exponential and its first two directional derivatives."""
    r2 = np.sum(xi*xi, axis=-1)
    r = np.sqrt(r2)
    assert np.max(r) < .1
    sinc = np.sinc(r/np.pi)
    b = -1/3+r2/30-r2**2/840+r2**3/45360-r2**4/3991680
    c = 1/15-r2/210+r2**2/7560-r2**3/498960
    u = np.sum(xi*eta, axis=-1)
    eta2 = np.sum(eta*eta, axis=-1)
    q = np.concatenate([np.cos(r)[..., None], sinc[..., None]*xi], axis=-1)
    dq = np.concatenate([(-sinc*u)[..., None], sinc[..., None]*eta+(b*u)[..., None]*xi], axis=-1)
    ddq = np.concatenate([(-sinc*eta2-b*u*u)[..., None],
                          (2*b*u)[..., None]*eta+(b*eta2+c*u*u)[..., None]*xi], axis=-1)
    return q, dq, ddq


def score(transport, xi):
    q = qexp(xi)
    via = qmul(qmul(q[:, None, :], transport), qinv(q[None, :, :]))
    one = np.array([1., 0., 0., 0.])
    return float(.5*np.mean(np.sum((via-one)**2, axis=-1)))


def score_second(transport, xi, eta):
    q, dq, ddq = exp_second_jet(xi, eta)
    value = (qmul(qmul(ddq[:, None, :], transport), qinv(q[None, :, :]))
             +2*qmul(qmul(dq[:, None, :], transport), qinv(dq[None, :, :]))
             +qmul(qmul(q[:, None, :], transport), qinv(ddq[None, :, :])))
    return float(-np.mean(value[..., 0]))


def frame_hessian_checks():
    rng = np.random.default_rng(2026111405)
    rows = []
    for sites, scale in itertools.product([2, 3, 5, 9], [.25, 1.]):
        delta = scale/(1024*sites)
        radius = 1/(32*sites)
        logs = rng.normal(size=(sites, sites, 3))
        logs *= delta/np.linalg.norm(logs, axis=-1).max()
        logs[np.arange(sites), np.arange(sites)] = 0
        transport = qexp(logs)
        xi = rng.normal(size=(sites, 3))
        xi *= radius/np.linalg.norm(xi, axis=-1).max()
        xi[0] = 0
        n = 3*(sites-1)
        basis = np.zeros((n, sites, 3))
        basis[:, 1:, :] = np.eye(n).reshape(n, sites-1, 3)
        diagonal = np.array([score_second(transport, xi, v) for v in basis])
        hessian = np.diag(diagonal)
        for i in range(n):
            for j in range(i):
                hessian[i, j] = hessian[j, i] = (score_second(transport, xi, basis[i]+basis[j])-diagonal[i]-diagonal[j])/2
        flat = np.kron(2/sites*np.eye(sites-1)-2/sites**2*np.ones((sites-1, sites-1)), np.eye(3))
        perturbation = float(np.linalg.norm(hessian-flat, 2))
        bound = 4/sites*(delta+2*radius)
        minimum = float(np.linalg.eigvalsh(hessian)[0])
        direction = rng.normal(size=(sites, 3))
        direction[0] = 0
        direction /= np.linalg.norm(direction)
        second = score_second(transport, xi, direction)
        def finite_difference(step):
            return (score(transport, xi+step*direction)-2*score(transport, xi)+score(transport, xi-step*direction))/step**2
        finite = (4*finite_difference(.0005)-finite_difference(.001))/3
        error = abs(second-finite)
        assert perturbation <= bound and minimum >= 1/sites**2 and error < 1e-8
        rows.append(dict(sites=sites, transport_chord_upper_bound=delta, frame_log_radius=radius,
                         hessian_perturbation=perturbation, analytic_perturbation_bound=bound,
                         minimum_hessian_eigenvalue=minimum, analytic_eigenvalue_lower_bound=1/sites**2,
                         directional_second_derivative_error=error,
                         arbitrary_nonstationary_pinned_frames_tested=True,
                         finite_transport_comparison_not_original_rg_patch=True))
    return rows


def two_site_global_checks():
    rng = np.random.default_rng(2026111406)
    rows = []
    for delta in [1e-6, 1e-5, 1/2048]:
        logs = rng.normal(size=(2, 3))
        logs *= delta/np.linalg.norm(logs, axis=-1).max()
        a, b = qexp(logs)
        # h_0=1. The two nonconstant costs are 1-<a,h_1> and 1-<b^-1,h_1>.
        total = a+qinv(b)
        selected = total/np.linalg.norm(total)
        angle = math.atan2(np.linalg.norm(selected[1:]), selected[0])
        assert angle <= 16*delta
        # Exact sphere linear minimization, not a stationary optimizer certificate.
        minimum = (2-np.linalg.norm(total))/4
        transport = np.array([[np.array([1., 0., 0., 0.]), a], [b, np.array([1., 0., 0., 0.])]])
        xi = np.zeros((2, 3))
        xi[1] = selected[1:]*angle/np.linalg.norm(selected[1:])
        error = abs(score(transport, xi)-minimum)
        assert error < 2e-16
        rows.append(dict(transport_chord_upper_bound=delta, exact_selected_log_norm=angle,
                         analytic_log_bound=16*delta, exact_global_score_error=error,
                         two_site_comparison_only=True))
    return rows


def inverse_moment_checks():
    rows = []
    for gap, radius in itertools.product([.5, .1, .01, 1e-6], [1, 4, 32]):
        ratio = (1-gap)*math.exp(gap/4)
        assert ratio <= math.exp(-3*gap/4)+1e-16
        total = 1/(1-ratio)+2*radius*ratio/(1-ratio)**2+radius**2*ratio*(1+ratio)/(1-ratio)**3
        # 1-exp(-3g/4) >= g/4 for 0<g<=1; each coefficient is positive.
        bound = 4/gap+32*radius/gap**2+128*radius**2/gap**3
        assert total <= bound
        rows.append(dict(gram_gap_over_upper_bound=gap, kernel_range=radius,
                         weighted_power_ratio=ratio, exact_geometric_second_moment=total,
                         analytic_polynomial_gap_bound=bound))
    return rows


def branch_budget_checks():
    rows = []
    for length, depth in itertools.product([3, 11, 101], [4, 9, 64]):
        radius = (depth+3)*length
        sites = (2*radius+1)**4
        frame_cut, predictor_cut = Fraction(1, 10), Fraction(1, 20)
        epsilon = min(Fraction(1, 8192*radius*sites), frame_cut/(32*radius), predictor_cut/(1024*radius))
        delta = 8*radius*epsilon
        assert 16*delta <= Fraction(1, 64*sites)
        assert 16*radius*epsilon < frame_cut and 129*radius*epsilon < min(Fraction(1, 4), predictor_cut)
        rows.append(dict(block_length=length, rolls=depth, original_patch_sites=sites,
                         sufficient_strict_branch_link_log_radius=float(epsilon),
                         frame_log_bound=float(16*delta), convexity_ball_radius=1/(32*sites),
                         branch_inequalities_checked_with_exact_rationals=True,
                         arithmetic_only_no_large_patch_minimization=True))
    return rows


def schedule_checks():
    # An illustrative geometric schedule. No original Selected history is built.
    # A=20,c=40 below illustrate finite exponents; they are not certified exponents
    # of the original nonlinear lift, nor a prediction of its asymptotic onset.
    rows = []
    logd = 0.
    for m in range(16385):
        depth = 9+int(math.log2(m+2))
        logl = math.log((1 << (8*depth**2))+1)
        assert logl > depth**2*math.log(17)
        if m in [16, 64, 256, 1024, 4096, 16384]:
            logr = logl+math.log(depth+3)
            logt = 20*logr+40*depth
            rows.append(dict(level=m, rolls=depth, log_block_length=logl, log_accumulated_dilation=logd,
                             illustrative_log_constant=logt, log_constant_over_log_dilation=logt/logd,
                             illustrative_exponents_not_certified_original_lift_exponents=True,
                             geometric_schedule_not_selected_history=True))
        logd += logl
    assert rows[-1]['log_constant_over_log_dilation'] < rows[0]['log_constant_over_log_dilation']/100
    return rows


def main():
    groups = dict(low_alias_inverse=low_alias_checks(), canonical_full_alias_inverse=full_alias_checks(),
                  pinned_frame_hessians=frame_hessian_checks(), two_site_global_minima=two_site_global_checks(),
                  weighted_inverse_moments=inverse_moment_checks(), strict_branch_budgets=branch_budget_checks(),
                  illustrative_calendar_scaling=schedule_checks())
    local = ['scripts/probe_yang_mills_calendar_lift.py', 'scripts/probe_yang_mills_volume_growth.py',
             'scripts/probe_yang_mills_linearized_blocking.py', 'scripts/probe_yang_mills_slow_lift_volume.py',
             'scripts/probe_yang_mills_represented_source.py', 'external/yang_mills/MinimizingFrameRows.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean',
                'YM/Branch/Transport.lean', 'YM/Branch/Predict.lean', 'YM/Lattice/Scale.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='calendar_lift_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  original_canonical_all_alias_lift_retained=True,
                  original_global_selected_frame_local_uniqueness_argument_analytic=True,
                  shape_growth_envelope='C_K (1+(J+3)L)^A exp(c J), finite fixed A,c',
                  calendar_flux_density_plus_volume_argument_conditional_on_original_selected_history=True,
                  selected_history_constructed=False,
                  original_nonlinear_flow_numerically_integrated=False,
                  numerical_examples_used_as_universal_certificates=False,
                  full_retained_background_or_gauge_orbit_coverage_proved=False,
                  physical_time_exponential_decay_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_calendar_lift_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
