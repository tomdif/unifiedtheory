#!/usr/bin/env python3
"""Original-law coherent boundary trials and exact rational central receipts."""
import os
for _key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_key, '1')
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from flint import fmpq, fmpq_mat, fmpz_mat
from probe_yang_mills_curved_fringe_analysis import (
    COORDS, INDEX, COL, ORI, GEO, N, Q, ONE, CROSS, FACES,
    action, deficit, qexp, qmul, qinv, reset, parts, time_energy)
from probe_yang_mills_boundary_matched_competitors import (
    INCOMING, LONG3, LONG4, PLANE1, left_competitor, right_competitor,
    temporal_identity)

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(2026111623)
YLEFT = [Q[i][1:] for i in PLANE1]
YRIGHT = [COORDS[i][0][1:] for i in LONG4]
LIDX = {v: j for j, v in enumerate(YLEFT)}
RIDX = {v: j for j, v in enumerate(YRIGHT)}
CONE = np.sqrt(8)/3


def haar(shape):
    x = RNG.normal(size=tuple(shape)+(4,))
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def lmat(q):
    return np.column_stack([qmul(q, b) for b in np.eye(4)])


def rmat(q):
    return np.column_stack([qmul(b, q) for b in np.eye(4)])


def get(u, t, edge):
    return u[t, INDEX[edge]] if edge in INDEX else ONE


def graph(u, which):
    edges = []
    if which == 'left':
        count, pin, qbound, kt = 6, 12., 7/8, 8.
        for t in range(4):
            for p in CROSS[0]:
                li, lj, s = (get(u, t, p[3][k]) for k in (0, 2, 3))
                keyi, keyj = p[3][0][0][1:], p[3][2][0][1:]
                i, j = LIDX.get(keyi, -1), LIDX.get(keyj, -1)
                i = count*t+i if i >= 0 else -1
                j = count*t+j if j >= 0 else -1
                if i >= 0 or j >= 0:
                    k = qmul(qmul(qinv(lj), qinv(s)), li)
                    edges.append((i, j, lmat(k), 1.))
        for t in range(5):
            for y in range(count):
                i = count*(t-1)+y if t else -1
                j = count*t+y if t < 4 else -1
                edges.append((i, j, np.eye(4), kt))
    else:
        count, pin, qbound, kt = 12, 16., 3/5, 1.
        v0 = qinv(u[:, LONG4])
        for t in range(4):
            for p in CROSS[3]:
                ki, kj = p[3][0][0][1:], p[3][2][0][1:]
                ii, jj = RIDX.get(ki, -1), RIDX.get(kj, -1)
                vi, vj = v0[t, ii] if ii >= 0 else ONE, v0[t, jj] if jj >= 0 else ONE
                i = count*t+ii if ii >= 0 else -1
                j = count*t+jj if jj >= 0 else -1
                s = get(u, t, p[3][1])
                edges.append((i, j, lmat(qmul(qinv(vj), vi))@rmat(s), 1.))
        vv = np.concatenate([np.broadcast_to(ONE, (1, count, 4)), v0,
                             np.broadcast_to(ONE, (1, count, 4))])
        for t in range(5):
            for y in range(count):
                i = count*(t-1)+y if t else -1
                j = count*t+y if t < 4 else -1
                edges.append((i, j, lmat(qmul(qinv(vv[t+1, y]), vv[t, y])), kt))
    degree = np.zeros(4*count)
    for i, j, m, weight in edges:
        assert np.max(np.abs(m.T@m-np.eye(4))) < 2e-14
        if i >= 0: degree[i] += weight
        if j >= 0: degree[j] += weight
    assert np.all(degree == (20 if which == 'left' else 6))
    return dict(edges=edges, spins=4*count, count=count, pin=pin,
                q=qbound, which=which, degree=degree)


def staple(g, x):
    h = np.broadcast_to(g['pin']*ONE, x.shape).copy()
    for i, j, m, weight in g['edges']:
        xi, xj = x[i] if i >= 0 else ONE, x[j] if j >= 0 else ONE
        if i >= 0: h[i] += weight*(m.T@xj)
        if j >= 0: h[j] += weight*(m@xi)
    return h


def update(g, x):
    h = staple(g, x)
    return h/np.linalg.norm(h, axis=1, keepdims=True)


def solve(g):
    x = np.broadcast_to(ONE, (g['spins'], 4)).copy()
    first = update(g, x)
    for iteration in range(1000):
        nxt = update(g, x)
        residual = np.linalg.norm(nxt-x)
        x = nxt
        if g['which'] == 'left': assert min(x[:, 0]) >= CONE-5e-14
        if residual < 2e-13: break
    else: raise AssertionError('geometric iteration did not finish')
    error = np.linalg.norm(update(g, x)-x)/(1-g['q'])
    return x.reshape(4, g['count'], 4), dict(iterations=iteration+1,
        certified_l2_error_to_global_minimum=float(error),
        first_step_deficit=deficit(first), fixed_point_deficit=deficit(x),
        imaginary_identity_staple_norm_squared=float(np.sum(staple(g, np.broadcast_to(ONE, x.shape))[:, 1:]**2)))


def check_field(u, label):
    gl, gr = graph(u, 'left'), graph(u, 'right')
    h, rl = solve(gl); w, rr = solve(gr)
    v0 = qinv(u[:, LONG4]); v = qmul(v0, w)
    cb, lb = left_competitor(u, h); ca, ra = right_competitor(u, v)
    _, mirror = right_competitor(u, v0)
    old = parts(u)
    tl = time_energy(h)
    phi_l = lb['B0_residual']+8*tl+12*deficit(h)
    phi_r = ra['crossing']+ra['T_v']+16*deficit(w)
    base_l = old['B_by_end'][0]
    base_r = mirror['crossing']+mirror['T_v']
    assert phi_l <= base_l+5e-10 and phi_r <= base_r+5e-10
    gain_l = base_l-lb['B0_residual']-lb['E_extra']
    gain_r = base_r-ra['crossing']-ra['T_v']
    assert gain_l >= 12*deficit(h)+8*tl-lb['E_extra']-5e-10
    assert gain_r >= 16*deficit(w)-5e-10
    torque_l = rl['imaginary_identity_staple_norm_squared']/600
    torque_r = (25/3872)*rr['imaginary_identity_staple_norm_squared']
    assert 12*deficit(h) >= torque_l-5e-10
    assert 16*deficit(w) >= torque_r-5e-10
    actual_certificate = 2*action(u)-action(cb)-min(action(ca), action(reset(u, 4)))
    lower = old['j']+torque_l+max(0., old['b_by_end'][1]-old['B_by_end'][1]-time_energy(u[:, LONG4])+torque_r)
    assert actual_certificate >= lower-1e-9
    assert abs(action(cb)-lb['exact_action']) < 3e-10
    assert abs(action(ca)-ra['exact_action']) < 3e-10
    # Global map contraction checks; the left inputs remain inside its cone.
    for g in (gl, gr):
        if g['which'] == 'left':
            x = qexp(RNG.normal(size=(g['spins'], 3))*.03)
            y = qexp(RNG.normal(size=(g['spins'], 3))*.03)
            assert min(x[:, 0]) >= CONE and min(y[:, 0]) >= CONE
        else: x, y = haar((g['spins'],)), haar((g['spins'],))
        assert np.linalg.norm(update(g, x)-update(g, y)) <= g['q']*np.linalg.norm(x-y)+2e-12
    return dict(kind=label, left=rl, right=rr, original_left_gain=gain_l,
                original_right_gain_over_mirror=gain_r, left_torque_lower=torque_l,
                right_torque_lower=torque_r, original_regret_certificate=actual_certificate,
                explicit_torque_regret_lower=lower,
                actual_full_marginal_minima_not_replaced=True)


def nonlinear_checks():
    rows = []
    for j in range(4):
        u = haar((4, N)) if j % 2 == 0 else qexp(RNG.normal(size=(4, N, 3))*.15)
        rows.append(check_field(u, 'arbitrary_original_boundary_coherent_global_minimum'))
    for eps in (.03, .003):
        u = np.broadcast_to(ONE, (4, N, 4)).copy()
        angle = np.array([1, -1, 1, -1])*(np.pi-eps)
        log = np.zeros((4, len(INCOMING), 3)); log[:, :, 0] = angle[:, None]
        u[:, INCOMING] = qexp(log)
        log = np.zeros((4, len(LONG4), 3)); log[:, :, 1] = angle[:, None]
        u[:, LONG4] = qexp(log)
        rows.append(check_field(u, 'antipodal_temporal_crossing_with_no_root_selection'))
    u = np.broadcast_to(ONE, (4, N, 4)).copy()
    u[..., 0] = RNG.choice([-1., 1.], size=(4, N))
    row = check_field(u, 'center_valued_torque_blind_sector_is_not_a_physical_no_go')
    assert row['left']['fixed_point_deficit'] == 0 and row['right']['fixed_point_deficit'] == 0
    assert row['left_torque_lower'] == 0 and row['right_torque_lower'] == 0
    rows.append(row)
    return rows


def stability_checks():
    rows = []
    for eps in (.01, .001):
        ul = np.broadcast_to(ONE, (4, N, 4)).copy()
        ur = ul.copy()
        for ids in (INCOMING, LONG4):
            log = np.zeros((4, len(ids), 3)); log[..., 0] = np.pi-eps
            ul[:, ids] = qexp(log); ur[:, ids] = qexp(-log)
        hl, _ = solve(graph(ul, 'left')); hr, _ = solve(graph(ur, 'left'))
        wl, _ = solve(graph(ul, 'right')); wr, _ = solve(graph(ur, 'right'))
        input_distance = np.linalg.norm(ul-ur)
        output_distance = np.linalg.norm(hl-hr)+np.linalg.norm(wl-wr)
        assert output_distance < 10*input_distance
        rows.append(dict(kind='global_continuity_across_the_principal_root_cut', epsilon=eps,
                         input_chord_distance=float(input_distance),
                         coherent_output_distance=float(output_distance),
                         no_principal_root_used=True))
    return rows


def central_inventory():
    db = np.zeros((31, N), dtype=np.int64)
    dv = np.zeros((31, 12), dtype=np.int64)
    ds = np.zeros((31, N), dtype=np.int64)
    q = np.eye(N, dtype=np.int64)[:, INCOMING]
    g = np.zeros((N, 6), dtype=np.int64)
    for r, p in enumerate(CROSS[0]):
        for k, sign in ((0, 1), (2, -1), (3, -1)):
            if p[3][k] in INDEX: db[r, INDEX[p[3][k]]] += sign
    for r, p in enumerate(CROSS[3]):
        for k, sign in ((0, 1), (2, -1)):
            if p[3][k] in INDEX:
                i = INDEX[p[3][k]]
                if i in LONG3: dv[r, LONG3.index(i)] += sign
        if p[3][1] in INDEX: ds[r, INDEX[p[3][1]]] += 1
    for i, (s, mu) in enumerate(COORDS):
        if s[0] != 0:
            target = tuple(s[j]+int(j == mu) for j in range(3))
            for vertex, sign in ((s, 1), (target, -1)):
                if vertex[0] == 1 and 1 <= vertex[1] <= 3 and 1 <= vertex[2] <= 2:
                    g[i, INCOMING.index(INDEX[((0, vertex[1], vertex[2]), 0)])] += sign
    inc = np.zeros((274, N), dtype=np.int64)
    for i, p in enumerate(FACES):
        for e, sign in zip(p[3], (1, 1, -1, -1)):
            if e in INDEX: inc[i, INDEX[e]] += sign
    hsp = inc.T@inc
    assert np.array_equal(hsp, GEO['h'])
    long0 = np.array([s[0] == 0 and mu == 0 for s, mu in COORDS])
    dl, ss = db[:, long0], db[:, ~long0]
    assert np.max(np.sum(np.abs(dl.T@dl), axis=1)) <= 8
    assert np.max(np.sum(np.abs(ss), axis=0)) <= 1
    assert np.max(np.sum(np.abs(ss), axis=1)) <= 1
    ll = db@q
    assert np.max(np.sum(np.abs(ll.T@ll), axis=1)) <= 8
    assert np.array_equal(g.T@g, np.eye(6, dtype=np.int64)+ll.T@ll)
    assert np.max(np.sum(np.abs(dv.T@dv), axis=1)) <= 8
    assert np.max(np.sum(np.abs(ds), axis=0)) <= 1
    assert np.max(np.sum(np.abs(ds), axis=1)) <= 1
    assert np.max(np.sum(np.abs(hsp), axis=1)) <= 16
    return db, dv, ds, q, g, hsp


def qm(a):
    return fmpq_mat(np.asarray(a, dtype=np.int64).tolist())


def qfloat(q):
    return float(Fraction(str(q)))


def exact_central_matrix(numerator):
    db, dv, ds, q, g, hsp = central_inventory()
    db, dv, ds, q, g, hsp = map(qm, (db, dv, ds, q, g, hsp))
    t = fmpq(numerator, 10000)
    eye = qm(np.eye(N, dtype=np.int64))
    l = db*q
    hl = -(l.transpose()*l+(8*t+12)*qm(np.eye(6, dtype=np.int64))).inv()*l.transpose()*db
    vr = -(dv.transpose()*dv+(t+16)*qm(np.eye(12, dtype=np.int64))).inv()*(dv.transpose()*ds+16*qm(np.eye(N, dtype=np.int64)[LONG4]))
    mb = qm(np.diag(COL == 0))+g*hl
    ma = qm(np.diag(COL == 4))+qm(np.eye(N, dtype=np.int64)[:, LONG3])*vr
    ht = hsp+t*eye
    return 2*ht-mb.transpose()*ht*mb-ma.transpose()*ht*ma


def central_checks():
    rows = []
    scale = 10**6
    eye = qm(np.eye(N, dtype=np.int64))
    for numerator in (3819, 13819, 26180, 36180):
        k = exact_central_matrix(numerator)
        kn = np.array([[qfloat(k[i, j]) for j in range(N)] for i in range(N)])
        # Floating discovery only; every subsequent sign decision is rational.
        chol = np.linalg.cholesky(kn-np.eye(N)/40)
        li = np.rint(scale*chol).astype(np.int64)
        lm = fmpz_mat(li.tolist())
        residual = k-eye/fmpq(50)-fmpq_mat(lm*lm.transpose())/fmpq(scale**2)
        margins = [residual[i, i]-sum(abs(residual[i, j]) for j in range(N) if j != i) for i in range(N)]
        assert all(v > 0 for v in margins)
        rows.append(dict(kind='exact_rational_coherent_central_residual_certificate',
                         temporal_reference=str(Fraction(numerator, 10000)),
                         exact_dimension=N, exact_positive_diagonal_dominance_rows=N,
                         exact_reference_lower='K(t_ref)>I/50',
                         cholesky_integer_scale=scale,
                         cholesky_integer_lower=[li[i, :i+1].tolist() for i in range(N)],
                         minimum_exact_residual_margin=str(min(margins)),
                         minimum_residual_margin_float=qfloat(min(margins)),
                         floating_cholesky_used_only_for_certificate_discovery=True))
    assert 22360**2 < 5*10000**2 < 22362**2
    assert Fraction(2)+4+Fraction(64, 25)+40*(2+Fraction(4, 25)) < 100
    rows.append(dict(kind='exact_temporal_mode_enclosure_and_derivative_budget',
                     sqrt5_enclosure=['22360/10000', '22362/10000'],
                     four_mode_reference_error_less_than='1/10000',
                     uniform_precision_derivative_bound=100,
                     all_four_original_modes_precision_lower='K>I/100',
                     derivative_budget_uses_all_original_incidence_norms=True,
                     global_regret_coercivity_inferred_from_central_margin=False))
    return rows


def constants_check():
    assert Fraction(8, 9) > Fraction(169, 196)
    left = Fraction(12, 2*32**2)/Fraction(15, 8)**2
    right = Fraction(16, 2*22**2)/Fraction(8, 5)**2
    assert left == Fraction(1, 600) and right == Fraction(25, 3872)
    return [dict(kind='exact_coherent_global_contraction_and_gain_constants',
                 left_pin=12, left_spatial_degree=4, left_time_weight=8,
                 left_cone='sqrt8/3>13/14', left_rate='7/8',
                 right_pin=16, right_total_degree=6, right_rate='3/5',
                 left_torque_gain='1/600', right_torque_gain='25/3872',
                 actual_HS_bound_on_explicit_positive_region='12^576 exp(5760) beta^864 exp(-beta r/2)')]


def run():
    rows = constants_check()+nonlinear_checks()+stability_checks()+central_checks()
    return dict(status='PASS', high_level_cases=len(rows), cases=rows,
                true_full_buffer_free_links=720, actual_marginal_blocks_each=576,
                integrated_overlap_links=432,
                coherent_pinned_minima_global_unique=True,
                pinned_measure_substituted_for_original_law=False,
                full_curved_complement_controlled=False,
                common_global_conditional_minima_classified=False,
                physical_continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    out = ROOT/'tmp/ym-coherent-boundary-transport-diagnostic.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_cases=result['high_level_cases'],
                         output=str(out)), indent=2))
