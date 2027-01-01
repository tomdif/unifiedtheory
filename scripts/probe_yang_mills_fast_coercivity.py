#!/usr/bin/env python3
"""Check coercivity of the original flat predictor's physical quadratic form.

All fine aliases and harmonic links are retained. Hard constraints and the
original soft noise penalty are distinguished. These are linearized checks,
not a conditional Poincare theorem for the nonlinear Selected measure.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh, null_space

from probe_yang_mills_exact_predictor_lift import predictor_symbol
from probe_yang_mills_lift_volume import jets
from probe_yang_mills_linearized_blocking import segment, uniform_filter
from probe_yang_mills_quotient_lift import forest, to_cell

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
HARD_CONSTANT = 4/(1+(math.pi/2)**8)
LOW_SINGULAR_CONSTANT = 23/(12*math.pi)


def original_symbol_closed(q, length, depth):
    """Original frame row, using the exact convolution characteristic u^J.

    This avoids repeated floating convolution at large J. The finite box
    average and all 24 original route-order weights remain in the formula.
    """
    q = np.atleast_2d(q)
    radius = (depth+3)*length
    coords = np.arange(-radius, radius+1)
    bm1 = -2*np.mean(np.sin(q[:, :, None]*coords/2)**2, axis=2)
    box = 1+bm1
    roll = uniform_filter(q, length)**depth
    row = np.zeros(q.shape, complex)
    for axis in range(4):
        other = [i for i in range(4) if i != axis]
        center, average = np.zeros(len(q)), np.zeros(len(q))
        for count in range(4):
            for before in itertools.combinations(other, count):
                after = [i for i in other if i not in before]
                coefficient = np.prod(box[:, list(before)], axis=1)/(4*math.comb(3, count))
                center += coefficient
                average += coefficient*np.prod(roll[:, after], axis=1)
        den = np.expm1(1j*q[:, axis])
        numerator = bm1[:, axis]*center-(box[:, axis]-roll[:, axis])*average
        row[:, axis] = np.divide(numerator, den, out=np.zeros(len(q), complex), where=abs(den)>1e-12)
    w = np.prod(roll, axis=1)
    dc = np.expm1(1j*length*q)
    return (w[:, None, None]*segment(q, length)[:, None, :]*np.eye(4)
            -dc[:, :, None]*row[:, None, :]), row


def transverse_basis(q):
    d = np.expm1(1j*np.asarray(q))
    if np.linalg.norm(d) < 1e-12:
        return np.eye(4, dtype=complex)
    return null_space(d.conj()[None, :])


def data(k, length, depth, original=False):
    k = np.asarray(k, dtype=float)
    alias = np.array(list(itertools.product(range(length), repeat=4)))
    q = (k[None, :]+2*math.pi*alias)/length
    q = (q+math.pi) % (2*math.pi)-math.pi
    # The zero alias is the componentwise closest fine mode for principal k.
    u = uniform_filter(q, length)
    w = np.prod(u**depth, axis=1)
    w0 = w[0]
    assert w0 > 0
    coarse_basis = transverse_basis(k)
    pc = coarse_basis@coarse_basis.conj().T
    blocks = w[:, None, None]*segment(q, length)[:, None, :]*np.eye(4)/length**2
    physical = np.concatenate([pc@block for block in blocks], axis=1)
    bases = [transverse_basis(qa) for qa in q]
    reduced = np.concatenate([pc@block@basis for block, basis in zip(blocks, bases)], axis=1)
    energy = np.concatenate([np.repeat(np.sum(abs(np.expm1(1j*qa))**2), basis.shape[1])
                             for qa, basis in zip(q, bases)])
    assert len(energy) == reduced.shape[1]
    sigma_low = float(np.linalg.svd(pc@blocks[0]@bases[0], compute_uv=False)[-1])
    op = float(np.sqrt(max(0., eigvalsh(physical@physical.conj().T)[-1])))
    low_lower = 2*w0/(math.pi*length)
    relative_upper = (math.pi/2)**3*w0/length
    assert sigma_low >= low_lower*(1-2e-12)
    assert op <= 1/length+2e-13
    assert op <= relative_upper*(1+3e-12)
    assert np.min(np.sum(abs(np.expm1(1j*q[1:]))**2, axis=1)) >= 4/length**2-2e-13
    original_error, reference_error = None, None
    if original:
        raw, _ = original_symbol_closed(q, length, depth)
        if depth <= 16:
            reference_error = float(abs(raw-jets(q, length, depth)[0]).max())
            assert reference_error < 3e-12
        full = raw.transpose(1, 0, 2).reshape(4, -1)/length**2
        original_error = float(abs(pc@full-physical).max())
        assert original_error < 3e-12
    return dict(q=q, w0=w0, reduced=reduced, energy=energy, sigma_low=sigma_low,
                original_error=original_error, reference_error=reference_error, op=op)


def alias_checks():
    rows = []
    modes = [[0., 0., 0., 0.], [.1, -.07, .05, -.03],
             [.7, -1.1, .2, .9], [math.pi, -.3, .8, -2.9]]
    for length, depth in [(3, 4), (3, 16), (3, 64), (5, 4), (5, 16)]:
        for k in modes:
            d = data(k, length, depth, original=True)
            rows.append(dict(block_length=length, roll_depth=depth, coarse_mode=k,
                             fine_aliases=length**4, principal_weight=d['w0'],
                             projected_original_frame_error=d['original_error'],
                             direct_convolution_symbol_error=d['reference_error'],
                             physical_operator_norm=d['op'],
                             principal_transverse_minimum_singular=d['sigma_low']))
    return rows


def coercivity_checks():
    hard, soft = [], []
    modes = [[0., 0., 0., 0.], [.1, -.07, .05, -.03],
             [.7, -1.1, .2, .9], [math.pi, -.3, .8, -2.9]]
    length = 3
    for depth in [4, 16, 64]:
        for k in modes:
            d = data(k, length, depth)
            q, energy = d['reduced'], d['energy']
            # Common rescaling prevents deep-roll weights from being mistaken
            # for loss of rank when testing the exact hard constraint.
            ker = null_space(q/d['w0'], rcond=1e-12)
            hard_form = ker.conj().T@(energy[:, None]*ker)
            hard_min = float(eigvalsh(hard_form, subset_by_index=[0, 0])[0])
            assert np.max(abs(q@ker))/d['w0'] < 3e-13
            assert hard_min >= HARD_CONSTANT/length**2-2e-12
            hard.append(dict(roll_depth=depth, coarse_mode=k, block_length=length,
                             physical_dimension=len(energy), kernel_dimension=ker.shape[1],
                             minimum_eigenvalue=hard_min, lower_bound=HARD_CONSTANT/length**2,
                             hard_constraint=True))
            for penalty in [.1, 1., 64.]:
                form = np.diag(energy)+penalty*q.conj().T@q
                smallest = float(eigvalsh(form, subset_by_index=[0, 0])[0])
                lower = min(4/(math.pi**2*depth), 529*penalty/(288*math.pi**2))/length**2
                assert smallest >= lower-3e-12
                soft.append(dict(roll_depth=depth, coarse_mode=k, block_length=length,
                                 penalty=penalty, minimum_eigenvalue=smallest,
                                 lower_bound=lower, physical_lower_quadratic_form=True,
                                 full_predictor_hessian_diagonalized=False))
    return hard, soft


def soft_mode_checks():
    rows = []
    length, penalty = 3, 1.
    for n in [3, 4, 8, 16, 32, 64, 128]:
        depth, coarse = n**3, 200*n**4
        mode_number = coarse//n
        k = 2*math.pi*mode_number/coarse
        q = np.array([k/length, 0., 0., 0.])
        u = float(uniform_filter(q, length)[0])
        weight_squared = math.exp(2*depth*math.log(u))
        value = 4*math.sin(q[0]/2)**2+penalty*weight_squared/length**2
        upper = (4*math.pi**2/n**2+penalty*math.exp(-32*n/27))/length**2
        lower = min(4/(math.pi**2*depth), 529*penalty/(288*math.pi**2))/length**2
        assert value <= upper+2e-14 and value >= lower-2e-14
        assert coarse*length > 100*((depth+3)*length+1)
        error = None
        if n <= 8:
            bb, mm = original_symbol_closed(q, length, depth)
            b, m = bb[0], mm[0]
            w = u**depth
            if n == 3:
                assert np.linalg.norm(b-predictor_symbol(q, length, depth)[0]) < 2e-13
            a = np.array([0., 1., 0., 0.])
            expected = w*length*a
            error = float(np.linalg.norm(b@a-expected))
            assert abs(m[1]) < 1e-14 and error < 2e-13
        rows.append(dict(n=n, roll_depth=depth, coarse_period=coarse,
                         integer_mode=mode_number, block_length=length, penalty=penalty,
                         scaled_rayleigh=length**2*value,
                         scaled_rayleigh_upper=length**2*upper,
                         proved_lower=lower, original_frame_check_error=error,
                         patch_buffer_fits=True,
                         nonlinear_conditional_gap_counterexample=False))
    return rows


def forest_checks():
    rows = []
    length = 3
    vertices, _, off = forest(length)
    for depth in [4, 16]:
        for k in [[0., 0., 0., 0.], [.1, -.07, .05, -.03], [.7, -1.1, .2, .9]]:
            d = data(k, length, depth)
            q = d['q']
            raw, _ = original_symbol_closed(q, length, depth)
            full_alias = raw.transpose(1, 0, 2).reshape(4, -1)/length**2
            b = to_cell(full_alias, np.asarray(k), length)
            bq = b[:, off]
            # Directly transform each free coordinate into all fine aliases.
            # This independently constructs the Wilson curl form on the forest.
            phases = np.exp(-1j*q@vertices.T)/length**2
            embedding = np.zeros((len(q), 4, len(off)), complex)
            for col, e in enumerate(off):
                embedding[:, e % 4, col] = phases[:, e//4]
            fine_d = np.expm1(1j*q)
            lam = np.sum(abs(fine_d)**2, axis=1)
            divergence = np.einsum('ai,aij->aj', fine_d.conj(), embedding)
            curl_form = (np.einsum('a,aij,aik->jk', lam, embedding.conj(), embedding)
                         -divergence.conj().T@divergence)
            radius = (depth+3)*length
            b_bound = 66*radius
            assert np.linalg.norm(b, 2) <= b_bound
            tree_bound = 1+8*length**2.5
            for penalty in [.1, 1.]:
                gamma = min(4/(math.pi**2*depth), 529*penalty/(288*math.pi**2))
                k0 = tree_bound+length**1.5*b_bound
                inverse_bound = 2*k0**2*length**2/gamma+2*length**3/penalty
                form = curl_form+penalty*bq.conj().T@bq
                smallest = float(eigvalsh(form, subset_by_index=[0, 0])[0])
                assert smallest >= 1/inverse_bound-3e-12
                rows.append(dict(block_length=length, roll_depth=depth, coarse_mode=k,
                                 penalty=penalty, free_links=len(off),
                                 minimum_eigenvalue=smallest, lower_bound=1/inverse_bound,
                                 exact_internal_tree_quotient=True,
                                 nonlinear_measure_integrated=False))
    return rows


def main():
    aliases = alias_checks()
    hard, soft = coercivity_checks()
    modes = soft_mode_checks()
    forest_rows = forest_checks()
    local = ['scripts/probe_yang_mills_fast_coercivity.py',
             'scripts/probe_yang_mills_exact_predictor_lift.py',
             'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_quotient_lift.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/RG/Patch.lean',
                'YM/Lattice/Scale.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='flat_fast_coercivity_checks_passed',
                  original_alias_and_frame_checks=aliases, hard_constraint_spectra=hard,
                  original_soft_penalty_spectra=soft, deep_roll_soft_mode_checks=modes,
                  exact_forest_coordinate_spectra=forest_rows,
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  hard_constraint_flat_coercivity_uniform_in_depth_analytic=True,
                  soft_flat_coercivity_volume_uniform_with_depth_loss_analytic=True,
                  fixed_penalty_soft_flat_gap_not_depth_uniform_analytic=True,
                  all_fine_aliases_and_harmonic_links_retained=True,
                  forest_coordinate_flat_coercivity_volume_uniform_analytic=True,
                  bare_small_chart_conditional_poincare_analytic=True,
                  bare_small_chart_score_operator_bound_analytic=True,
                  small_chart_radius_computed_explicitly=False,
                  nonlinear_selected_conditional_poincare_proved=False,
                  original_noise_replaced_by_hard_constraint=False,
                  full_healthy_region_hessian_comparison_proved=False,
                  large_field_contribution_controlled=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_fast_coercivity_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], alias_cases=len(aliases),
                          hard_spectra=len(hard), soft_spectra=len(soft), soft_modes=len(modes),
                          forest_spectra=len(forest_rows),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
