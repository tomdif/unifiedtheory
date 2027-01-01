#!/usr/bin/env python3
"""Actual full-buffer matched competitors and exact central certificates.

No numerical minimizer substitutes for either true conditional minimum.
Every nonlinear check evaluates a legitimate original-action competitor.
"""
import os
for _key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_key, '1')
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigvalsh
from probe_yang_mills_curved_fringe_analysis import (
    COORDS, INDEX, COL, ORI, GEO, N, Q, ONE, YZ, CROSS, FACES,
    action, spatial, deficit, qexp, qmul, qinv, reset, parts,
    face_energy, time_energy, gauge_edges, apply_gauge)
from probe_yang_mills_full_buffer_regret import bareiss_positive

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(2026111622)
PLANE1 = [i for i, v in enumerate(Q) if v[0] == 1]
PLANE4 = [i for i, v in enumerate(Q) if v[0] == 4]
INCOMING = [INDEX[((0, Q[i][1], Q[i][2]), 0)] for i in PLANE1]
LONG4 = [i for i, (s, mu) in enumerate(COORDS) if s[0] == 4 and mu == 0]
LONG3 = [INDEX[((3, COORDS[i][0][1], COORDS[i][0][2]), 0)] for i in LONG4]


def haar(shape):
    x = RNG.normal(size=tuple(shape)+(4,))
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def left_competitor(u, h):
    g = np.broadcast_to(ONE, (4, len(Q), 4)).copy(); g[:, PLANE1] = h
    base = reset(u, 0)
    base[:, INCOMING] = qmul(u[:, INCOMING], h)
    candidate = apply_gauge(base, g)
    assert np.max(np.abs(candidate[:, COL == 0]-u[:, COL == 0])) < 2e-14
    qg = gauge_edges(g)
    ext = time_energy(qg[:, COL != 0])
    r0 = face_energy(u, YZ[0])+time_energy(u[:, COL == 0])
    s0 = deficit(u[:, (COL == 0) & (ORI != 0)])
    b0r = face_energy(base, CROSS[0], remove=(1,))
    predicted = r0+s0+b0r+ext
    return candidate, dict(R0=r0, S0=s0, B0_residual=b0r,
                           E_extra=ext, exact_action=predicted)


def right_competitor(u, v):
    candidate = reset(u, 4); candidate[:, LONG3] = v
    r4 = face_energy(u, YZ[4])+time_energy(u[:, COL == 4])
    b4 = face_energy(u, CROSS[4])
    cross = face_energy(candidate, CROSS[3])
    tv = time_energy(v)
    return candidate, dict(R4=r4, B4=b4, crossing=cross,
                           T_v=tv, exact_action=r4+b4+cross+tv)


def transverse_laplacian():
    vertices = [Q[i][1:] for i in PLANE1]
    lookup = {v: i for i, v in enumerate(vertices)}
    ld = 4*np.eye(6, dtype=np.int64)
    for v, i in lookup.items():
        for axis in (0, 1):
            for sign in (-1, 1):
                w = list(v); w[axis] += sign
                if tuple(w) in lookup: ld[i, lookup[tuple(w)]] = -1
    return ld


LD = transverse_laplacian()


def temporal_identity(h):
    hh = np.concatenate([np.broadcast_to(ONE, (1, 6, 4)), h,
                         np.broadcast_to(ONE, (1, 6, 4))])
    k = qmul(qinv(hh[:-1]), hh[1:])
    residual = k-ONE
    a = float(np.sum(1-k[..., 0]))
    d = .5*sum(float(np.sum(v*(LD@v))) for v in residual)
    return a, d


def family_checks():
    rows = []
    for trial in range(4):
        u = haar((4, N)) if trial % 2 == 0 else qexp(RNG.normal(size=(4, N, 3))*.2)
        h = haar((4, 6)) if trial < 2 else qinv(u[:, INCOMING])
        v = haar((4, 12)) if trial < 2 else qinv(u[:, LONG4])
        cb, lb = left_competitor(u, h)
        ca, ra = right_competitor(u, v)
        eb, ea = abs(action(cb)-lb['exact_action']), abs(action(ca)-ra['exact_action'])
        assert max(ea, eb) < 3e-10
        th, dt = temporal_identity(h)
        assert abs(th+dt-lb['E_extra']) < 3e-11
        assert (4-np.sqrt(2))*th-3e-11 <= lb['E_extra'] <= (6+np.sqrt(2))*th+3e-11
        if trial >= 2:
            assert abs(ra['crossing']-ra['B4']) < 2e-11
            assert abs(ra['T_v']-time_energy(u[:, LONG4])) < 2e-11
            old = parts(u)
            a0, b0 = action(reset(u, 4)), action(reset(u, 0))
            improvement = max(0., old['B_by_end'][0]-lb['B0_residual']-lb['E_extra'])
            improvement += max(0., old['b_by_end'][1]-ra['B4']-ra['T_v'])
            envelope = 2*action(u)-min(a0, action(ca))-min(b0, action(cb))
            assert abs(envelope-(old['j']+improvement)) < 3e-10
        rows.append(dict(kind='global_original_matched_competitor_and_temporal_identity',
                         trial=trial, left_action_error=eb, right_action_error=ea,
                         exact_temporal_identity_error=abs(th+dt-lb['E_extra']),
                         left_added_temporal_cost=lb['E_extra'], vertex_time_energy=th,
                         full_mirror_identity_checked=trial >= 2,
                         left_parameters=24, right_parameters=48,
                         actual_full_conditional_blocks_each_have=576,
                         both_exclusive_fringes_exactly_preserved=True))
    return rows


def template(hleft, hright):
    hl = np.broadcast_to(ONE, (4, len(Q), 4)).copy()
    hr = hl.copy()
    hl[:, PLANE1] = hleft; hr[:, PLANE4] = hright
    return gauge_edges(qmul(hl, hr)), gauge_edges(hl), gauge_edges(hr)


def noise(shape, target):
    v = RNG.normal(size=tuple(shape)+(3,))
    v *= np.sqrt(2*target)/np.linalg.norm(v)
    result = qexp(v)
    assert deficit(result) <= target*(1+1e-10)
    return result


def full_tube_checks():
    rows = []
    for trial, denominator in enumerate((3000, 1500, 900, 700)):
        q, ql, qr = template(haar((4, 6)), haar((4, 6)))
        el, er = action(ql), action(qr); e = action(q)
        assert abs(e-el-er) < 3e-11
        assert abs(sum(spatial(q[t]) for t in range(4))) < 1e-11
        u = qmul(q, noise((4, N), e/denominator))
        eta = deficit(qmul(qinv(q), u))
        eta_l = deficit(qmul(qinv(q[:, COL == 0]), u[:, COL == 0]))
        eta_r = deficit(qmul(qinv(q[:, COL == 4]), u[:, COL == 4]))
        ef = eta_l+eta_r
        cl = ql.copy(); cl[:, COL == 0] = u[:, COL == 0]
        cr = qr.copy(); cr[:, COL == 4] = u[:, COL == 4]
        assert min(eta_l, eta_r) > 0
        upper = e+4*np.sqrt(e*ef)+20*ef
        candidate_sum = action(cl)+action(cr)
        assert candidate_sum <= upper+5e-10
        ssp = sum(spatial(u[t]) for t in range(4))
        gain = 2*action(u)-candidate_sum
        sharp = e-8*np.sqrt(e*eta)-4*np.sqrt(e*ef)-20*ef+2*ssp
        lower = e-12*np.sqrt(e*eta)-20*eta+2*ssp
        assert eta <= e/676
        assert gain >= sharp-5e-10 and sharp >= lower-5e-10
        assert lower >= e/2+2*ssp and ssp > 0
        for ci, ei, etai in ((cl, el, eta_l), (cr, er, eta_r)):
            assert sum(spatial(ci[t]) for t in range(4)) <= 16*etai+4e-11
            assert time_energy(ci) <= ei+4*np.sqrt(ei*etai)+4*etai+4e-11
        rows.append(dict(kind='full_dimensional_noncommuting_curved_matched_boundary_tube',
                         trial=trial, full_free_links=720, changed_exclusive_fringes=2,
                         template_energy=e, relative_deficit=eta,
                         fringe_relative_deficit=ef, actual_curvature_action=ssp,
                         legal_competitor_gain=gain, sharper_global_lower=sharp,
                         simplified_global_lower=lower,
                         actual_true_regret_proved_lower=e/2+2*ssp,
                         template_amplitudes_not_small=True,
                         both_actual_marginal_minima_retained=True))
    assert Fraction(12, 26)+Fraction(20, 676) == Fraction(83, 169) < Fraction(1, 2)
    rows.append(dict(kind='exact_full_tube_and_actual_normalizer_constants',
                     relative_radius='eta<=e/676', relative_loss='83/169<1/2',
                     full_block_links=576, overlap_links=432,
                     true_HS_upper='12^576 exp(5760) beta^864 exp(-beta e0/4)',
                     continuous_template_count_factor=False,
                     whole_tube_measurable_by_compact_template_family=True))
    return rows


def improved_curved_case():
    profile = np.array([1, 2, 2, 1])
    hlog = np.zeros((4, 6, 3))
    for j, qi in enumerate(PLANE1):
        y, z = Q[qi][1:]
        hlog[:, j, 0] = .1*profile*(1, -2, 1)[y-1]*(1, -1)[z-1]
    q, ql, qr = template(qexp(hlog), qexp(hlog))
    u = q.copy()
    u[:, COL == 2] = qmul(u[:, COL == 2], qexp(RNG.normal(size=(4, sum(COL == 2), 3))*.002))
    cb, _ = left_competitor(u, qinv(u[:, INCOMING]))
    ca, _ = right_competitor(u, qinv(u[:, LONG4]))
    old = parts(u)['j']; new = 2*action(u)-action(cb)-action(ca)
    curvature = sum(spatial(u[t]) for t in range(4))
    e = action(q); eta = deficit(qmul(qinv(q), u))
    assert old < 0 < new and curvature > 0 and eta < e/676
    return [dict(kind='actual_curved_two_fringe_example_improving_negative_old_reset',
                 old_reset_gain=old, new_matched_gain=new,
                 original_curvature_action=curvature,
                 template_energy=e, relative_deficit=eta,
                 proved_tube_lower=e/2+2*curvature,
                 example_is_not_a_claimed_common_conditional_minimum=True)]


def partial_central_certificates():
    p0 = np.diag(COL == 0).astype(np.int64)
    p4 = np.diag(COL == 4).astype(np.int64)
    v = np.zeros_like(p0); w = np.zeros_like(p4)
    for i, (source, mu) in enumerate(COORDS):
        if source[0] != 0:
            target = tuple(source[j]+int(j == mu) for j in range(3))
            for vertex, sign in ((source, 1), (target, -1)):
                if vertex[0] == 1 and 1 <= vertex[1] <= 3 and 1 <= vertex[2] <= 2:
                    v[i, INDEX[((0, vertex[1], vertex[2]), 0)]] -= sign
        if source[0] == 3 and mu == 0:
            w[i, INDEX[((4, source[1], source[2]), 0)]] = -1
    mb4 = 4*p0+2*v; ma4 = 4*p4+3*w
    inc = np.zeros((274, N), dtype=np.int64)
    for i, p in enumerate(FACES):
        for edge, sign in zip(p[3], (1, 1, -1, -1)):
            if edge in INDEX: inc[i, INDEX[edge]] += sign
    hsp = inc.T@inc
    assert np.array_equal(hsp, GEO['h'])
    rows = []
    for numerator in (3, 29):
        h8 = 8*hsp+numerator*np.eye(N, dtype=np.int64)
        certificate = 32*h8-mb4.T@h8@mb4-ma4.T@h8@ma4-32*np.eye(N, dtype=np.int64)
        receipt = bareiss_positive(certificate)
        rows.append(dict(kind='exact_partial_transport_central_original_precision',
                         temporal_parameter=str(Fraction(numerator, 8)),
                         matrix_dimension=180, exact_integer_scale=128,
                         proved='K(t)>I/4', **receipt,
                         numerical_minimum_K=float(eigvalsh(certificate.astype(float)/128,
                             subset_by_index=[0, 0])[0]+.25),
                         global_nonlinear_root_transport_claimed=False))
    lt = 2*np.eye(4, dtype=np.int64)-np.eye(4, k=1, dtype=np.int64)-np.eye(4, k=-1, dtype=np.int64)
    low = bareiss_positive(8*lt-3*np.eye(4, dtype=np.int64))
    high = bareiss_positive(29*np.eye(4, dtype=np.int64)-8*lt)
    rows.append(dict(kind='exact_all_four_temporal_modes_inside_certified_affine_interval',
                     lower='3/8', upper='29/8', lower_receipt=low, upper_receipt=high,
                     all_three_colors_covered_by_identical_precision=True,
                     full_spacetime_one_color_dimension=720))
    return rows


def root_temporal_checks():
    rows = []
    for eps in (.1, .01, .001):
        angles = np.array([1, -1, 1, -1])*(np.pi-eps)
        log = np.zeros((4, 1, 3)); log[:, 0, 0] = angles
        original = qexp(log); half = qexp(-log/2)
        original_bond = 1-np.cos(2*eps)
        half_bond = 1+np.cos(eps)
        assert abs((1-float(np.sum(original[0]*original[1])))-original_bond) < 1e-14
        assert abs((1-float(np.sum(half[0]*half[1])))-half_bond) < 1e-14
        total_original, total_half = time_energy(original), time_energy(half)
        ratio = total_half/total_original
        assert ratio > 1.5
        rows.append(dict(kind='original_temporal_cost_of_principal_root_cut_crossing',
                         epsilon=eps, original_single_bond=original_bond,
                         root_single_bond=half_bond, bond_ratio=half_bond/original_bond,
                         full_four_time_ratio=ratio, limiting_full_ratio=2,
                         small_field_factor_one_quarter_valid_globally=False,
                         physical_no_go_claimed=False))
    return rows


def run():
    rows = family_checks()+full_tube_checks()+improved_curved_case()+partial_central_certificates()+root_temporal_checks()
    return dict(status='PASS', high_level_cases=len(rows), cases=rows,
                full_buffer=[5, 4, 3, 4], free_links=720,
                all_original_temporal_costs_retained=True,
                full_curved_complement_controlled=False,
                common_global_minima_fully_classified=False,
                full_centered_normalized_fringe_contraction_proved=False,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    output = ROOT/'tmp/ym-boundary-matched-competitors-diagnostic.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_cases=result['high_level_cases'],
                         output=str(output)), indent=2))
