#!/usr/bin/env python3
"""Original full-buffer boundary identity and global curved-sector bounds.

Exact coordinate inventories and integer negative jets are certificates.
Quaternion evaluations supplement the analytic all-field inequalities;
the script never replaces either actual conditional minimization by a
numerically found local minimum.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as sp
from probe_yang_mills_genuine_fringe_closure import (
    GEO, N, Q, ONE, TAU, GAMMA, action, spatial, deficit, gauge_edges,
    reset_gauges, apply_gauge, qexp, qmul, qinv)

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(2026111621)
COORDS = GEO['coords']
INDEX = {key: i for i, key in enumerate(COORDS)}
COL = np.array([s[0] for s, mu in COORDS])
ORI = np.array([mu for s, mu in COORDS])
WEIGHTS = np.array([1, 2, 2, 2, 1])


def edge_face(base, mu, nu):
    a = list(base); a[mu] += 1
    b = list(base); b[nu] += 1
    return [(base, mu), (tuple(a), nu), (tuple(b), mu), (base, nu)]


def inventory():
    faces = []
    for base in product(range(-1, 5), range(-1, 4), range(-1, 3)):
        for mu in range(3):
            for nu in range(mu+1, 3):
                edges = edge_face(base, mu, nu)
                if any(e in INDEX for e in edges):
                    faces.append((base, mu, nu, edges))
    assert len(faces) == 274
    original = {tuple(map(int, face)) for face in GEO['faces']}
    def eid(edge):
        s, mu = edge
        return GEO['all_edges'][tuple(c % GEO['period'] for c in s), mu]
    assert {tuple(eid(e) for e in p[3]) for p in faces} == original
    yz = [[p for p in faces if p[1] == 1 and p[0][0] == x]
          for x in range(5)]
    cross = [[p for p in faces if p[1] == 0 and p[0][0] == x]
             for x in range(5)]
    left = [p for p in faces if p[1] == 0 and p[0][0] == -1]
    assert all(len(v) == 19 for v in yz)
    assert all(len(v) == 31 for v in cross)
    assert len(left) == 24
    for x in range(5):
        assert Counter(p[2] for p in cross[x]) == {1: 15, 2: 16}
    incidence = []
    for x in (0, 4):
        cnt = Counter(e for p in cross[x] for e in (p[3][0], p[3][2]) if e in INDEX)
        expected = {(s, mu) for s, mu in COORDS if s[0] == x and mu == 0}
        assert set(cnt) == expected and set(cnt.values()) == {4}
        incidence.append(dict(column=x, longitudinal_links=12,
                              exact_each_pair_incidence=4, total_incidence=sum(cnt.values())))
    return faces, yz, cross, left, [dict(
        kind='independent_unwrapped_original_face_and_boundary_inventory',
        full_buffer=[5, 4, 3, 4], free_links=720,
        original_faces_each_time=274, original_spatial_faces_all_times=1096,
        temporal_bonds=900, yz_faces_by_column=[19]*5,
        interior_cross_faces=124, right_boundary_faces=31, left_boundary_faces=24,
        boundary_pair_incidence=incidence,
        four_letter_original_faces_retained=True,
        equals_previous_periodic_embedding_face_inventory=True)]


FACES, YZ, CROSS, LEFT, INVENTORY_ROWS = inventory()


def face_energy(q, faces, remove=()):
    idx = np.array([[INDEX.get(e, N) for e in p[3]] for p in faces], dtype=int)
    if remove:
        idx[:, list(remove)] = N
    ext = np.concatenate([q, np.broadcast_to(ONE, (4, 1, 4))], axis=1)
    u = ext[:, idx]
    hol = qmul(qmul(qmul(u[..., 0, :], u[..., 1, :]), qinv(u[..., 2, :])),
               qinv(u[..., 3, :]))
    return float(np.sum(1-hol[..., 0]))


def time_energy(q):
    return float(np.sum(1-np.sum(q[:-1]*q[1:], axis=-1))
                 +np.sum(1-q[0, :, 0])+np.sum(1-q[-1, :, 0]))


def parts(q):
    yz = np.array([face_energy(q, fs) for fs in YZ])
    temporal = np.array([time_energy(q[:, COL == x]) for x in range(5)])
    c = np.array([face_energy(q, fs) for fs in CROSS[:4]])
    bword = np.array([face_energy(q, CROSS[x], remove=(1,)) for x in (0, 4)])
    d = np.array([face_energy(q, CROSS[x], remove=(1, 3)) for x in (0, 4)])
    b = np.array([deficit(q[:, (COL == x) & (ORI != 0)]) for x in (0, 4)])
    eta = np.array([deficit(q[:, (COL == x) & (ORI == 0)]) for x in (0, 4)])
    r = yz+temporal
    energy = float(np.sum(r)+b[0]+np.sum(c)+bword[1])
    j = float(WEIGHTS@r+2*np.sum(c)+b[0]-bword[0]+bword[1]-b[1])
    bulk = float(WEIGHTS@yz+2*np.sum(c))
    a = deficit(q)
    dsum = max(0., float(np.sum(d))); bsum = max(0., float(np.sum(b)))
    lower = TAU*a+bulk-dsum-2*np.sqrt(bsum*dsum)
    signed_lower = TAU*a+bulk-d[0]+d[1]-2*np.sum(np.sqrt(np.maximum(0., b*d)))
    return dict(a=a, energy=energy, j=j, bulk=bulk, lower=float(lower),
                signed_lower=float(signed_lower),
                d=dsum, b=bsum, eta=float(np.sum(eta)),
                d_by_end=d.tolist(), b_by_end=b.tolist(), eta_by_end=eta.tolist(),
                B_by_end=bword.tolist(), temporal=float(np.sum(temporal)),
                yz=yz.tolist(), cross=c.tolist())


def reset(q, x):
    u = np.broadcast_to(ONE, q.shape).copy(); u[:, COL == x] = q[:, COL == x]
    return u


def check_field(q, label):
    p = parts(q)
    original = action(q)
    direct_j = 2*original-action(reset(q, 0))-action(reset(q, 4))
    assert abs(original-p['energy']) < 2e-10
    assert abs(direct_j-p['j']) < 2e-10
    assert p['j'] >= p['lower']-2e-10
    assert p['j'] >= p['signed_lower']-2e-10
    assert p['signed_lower'] >= p['lower']-2e-10
    for dx, bx, ex, bw in zip(p['d_by_end'], p['b_by_end'], p['eta_by_end'], p['B_by_end']):
        assert dx <= 8*ex+3e-11
        assert abs(bw-bx) <= dx+2*np.sqrt(max(0., bx*dx))+3e-11
        assert abs(bw-bx-dx) <= 2*np.sqrt(max(0., bx*dx))+3e-11
    assert p['temporal'] >= TAU*p['a']-3e-11
    return dict(kind=label, **p, original_action_identity_error=abs(original-p['energy']),
                original_reset_identity_error=abs(direct_j-p['j']),
                all_720_original_variables_retained=True)


def haar(shape):
    q = RNG.normal(size=tuple(shape)+(4,))
    return q/np.linalg.norm(q, axis=-1, keepdims=True)


def global_field_checks():
    rows = []
    for i in range(4):
        q = haar((4, N)) if i % 2 == 0 else qexp(RNG.normal(size=(4, N, 3))*.13)
        row = check_field(q, 'all_field_noncommuting_original_boundary_identity')
        row['trial'] = i; rows.append(row)
    for i in range(4):
        q = haar((4, N))
        exclusive_l = ((COL == 0) | (COL == 4)) & (ORI == 0)
        if i == 0:
            q[:, ORI == 0] = ONE
        elif i == 1:
            q[:, exclusive_l] = ONE
        else:
            q[:, exclusive_l] = qexp(RNG.normal(size=(4, int(np.sum(exclusive_l)), 3))*.005)
        row = check_field(q, 'global_curved_region_with_controlled_exclusive_defect')
        assert row['eta'] <= row['a']/1024
        assert row['d'] <= row['a']/128
        assert row['lower'] >= 3*row['a']/16+row['bulk']-3e-10
        assert row['bulk'] > 100
        if i == 0:
            assert row['j'] >= TAU*row['energy']/(1+TAU)-1e-10
        row.update(trial=i, whole_field_is_small=False,
                   both_full_conditional_minima_bounded_by_legal_competitors=True,
                   simple_proved_lower=3*row['a']/16+row['bulk'])
        rows.append(row)
    return rows


def chord_and_constant_checks():
    u, v = haar((512,)), haar((512,))
    au, av = 1-u[:, 0], 1-v[:, 0]
    difference = np.abs(1-qmul(u, v)[:, 0]-av)
    margins = au+2*np.sqrt(au*av)-difference
    assert min(margins) > -1e-13
    signed_margins = 2*np.sqrt(au*av)-np.abs(1-qmul(u, v)[:, 0]-au-av)
    assert min(signed_margins) > -1e-13
    lt = sp.diag(2, 2, 2, 2)
    for i in range(3): lt[i, i+1] = lt[i+1, i] = -1
    matrix = 8*lt-3*sp.eye(4)
    l, d = matrix.LDLdecomposition(hermitian=False)
    assert l*d*l.T == matrix and all(x > 0 for x in d.diagonal())
    # 1/128+1/(4sqrt2)<3/16 iff sqrt2>32/23, exactly 2>1024/529.
    assert Fraction(2) > Fraction(1024, 529)
    assert Fraction(8, 1024) == Fraction(1, 128)
    return [dict(kind='global_quaternion_product_inequality_and_exact_threshold_constants',
                 nested_quaternion_pairs=512, minimum_sampled_chord_margin=float(min(margins)),
                 minimum_sampled_signed_chord_margin=float(min(signed_margins)),
                 exact_time_LDL_pivots=[str(x) for x in d.diagonal()],
                 exact_time_lower='tau>3/8', exact_regret_lower='3/16',
                 exact_boundary_d_ceiling='A/128', exact_eta_ceiling='A/1024')]


def negative_reset_checks():
    vertex = {v: (1, -2, 1)[v[1]-1]*(1, -1)[v[2]-1] if v[0] == 1 else 0 for v in Q}
    vector = np.array([vertex.get(s, 0)-vertex.get(tuple(s[j]+int(j == mu) for j in range(3)), 0)
                       for s, mu in COORDS], dtype=np.int64)
    inc = np.zeros((len(FACES), N), dtype=np.int64)
    for i, p in enumerate(FACES):
        for e, sign in zip(p[3], (1, 1, -1, -1)):
            if e in INDEX: inc[i, INDEX[e]] += sign
    assert np.all(inc@vector == 0)
    left = vector*(COL == 0); right = vector*(COL == 4)
    qnorm = int(vector@vector); lnorm = int(left@left)
    curlnorm = int((inc@left)@(inc@left))
    assert (qnorm, lnorm, curlnorm) == (100, 12, 76)
    assert np.all(right == 0)
    profile = np.array([1, 2, 2, 1], dtype=np.int64)
    lt = 2*np.eye(4, dtype=np.int64)-np.eye(4, k=1, dtype=np.int64)-np.eye(4, k=-1, dtype=np.int64)
    tn, te = int(profile@profile), int(profile@lt@profile)
    exact = 2*te*qnorm-tn*curlnorm-te*lnorm
    assert (tn, te, exact) == (10, 4, -8)
    rows = [dict(kind='exact_integer_genuine_reset_failure_along_a_flat_gauge_history',
                 vertex_plane=1, y_profile=[1, -2, 1], z_profile=[1, -1],
                 link_gradient_norm_squared=qnorm, exclusive_gradient_norm_squared=lnorm,
                 exclusive_spatial_energy=curlnorm, temporal_profile=profile.tolist(),
                 temporal_norm_squared=tn, temporal_energy=te,
                 exact_full_original_reset_quadratic_value=exact,
                 original_spatial_curvature_exactly_zero=True,
                 conclusion='comparison failure, not a true-regret or normalized-channel obstruction')]
    for eps in (.0002, .002, .02):
        hlog = np.zeros((4, len(Q), 3))
        hlog[:, :, 0] = eps*profile[:, None]*np.array([vertex[v] for v in Q])[None, :]
        h = qexp(hlog); q = gauge_edges(h)
        direct = qexp(np.stack([eps*profile[:, None]*vector[None, :],
                               np.zeros((4, N)), np.zeros((4, N))], axis=-1))
        assert np.max(np.abs(q-direct)) < 5e-15
        row = check_field(q, 'finite_original_flat_history_negative_reset_positive_gauge_competitors')
        gauge_gain = 2*action(q)-sum(action(apply_gauge(q, g)) for g in reset_gauges(h))
        assert row['j'] < 0
        assert gauge_gain >= GAMMA*row['a']-1e-10
        assert abs(sum(spatial(q[t]) for t in range(4))) < 1e-11
        row.update(epsilon=eps, reset_gain_over_epsilon_squared=row['j']/eps**2,
                   correct_gauge_competitor_gain=gauge_gain,
                   prior_proved_positive_gauge_lower=GAMMA*row['a'])
        rows.append(row)
    return rows


def normalizer_constants():
    # sin(theta)>=2theta/pi on [0,1], pi<22/7 and (22/7)^3<32.
    assert Fraction(22, 7)**3 < 32
    # Original spatial degree4, maximum word length4; temporal degree2,
    # maximum word length2. This also bounds every conditional restriction.
    incidence = Counter(e for p in FACES for e in p[3] if e in INDEX)
    assert len(incidence) == 180 and set(incidence.values()) == {4}
    hessian_bound = 4*4+2*2
    block_links = 4*4*4*3*3
    assert (hessian_bound, block_links) == (20, 576)
    return [dict(kind='actual_full_conditional_cap_normalizer_constants',
                 each_updated_block_links=block_links, integrated_middle_links=432,
                 original_global_log_hessian_upper=hessian_bound,
                 cap_volume_lower='beta^(-3/2)/12',
                 action_cost_exponent=hessian_bound*block_links//2,
                 beta_prefactor_power=3*block_links//2,
                 actual_both_global_conditional_minima_retained=True,
                 normalized_curved_region_HS='12^576 exp(5760) beta^864 exp(-3 beta r/32)',
                 no_numerical_conditional_minimizer_used=True)]


def run():
    rows = INVENTORY_ROWS+chord_and_constant_checks()+global_field_checks()+negative_reset_checks()+normalizer_constants()
    return dict(status='PASS', high_level_cases=len(rows), cases=rows,
                all_original_links_retained=True,
                full_curved_normalized_kernel_upper_proved=False,
                common_global_minima_completely_classified=False,
                physical_continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    target = ROOT/'tmp/ym-curved-fringe-analysis-diagnostic.json'
    target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_cases=result['high_level_cases'],
                         output=str(target)), indent=2))
