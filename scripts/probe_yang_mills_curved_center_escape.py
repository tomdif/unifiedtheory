#!/usr/bin/env python3
"""Exact original-face certificates for curved-center conditional escape.

The proof is analytical. Integer inventories and signed quadratic forms
check its factors; floating cosine/quaternion evaluations are diagnostics.
No Hessian-PSD test is promoted to a global conditional minimum.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from probe_yang_mills_curved_fringe_analysis import (
    COORDS, INDEX, FACES, COL, N, action, qexp, qmul)

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(2026111624)


def original_inventory():
    d = np.zeros((274, 180), dtype=np.int64)
    for i, face in enumerate(FACES):
        for e, sign in zip(face[3], (1, 1, -1, -1)):
            if e in INDEX:
                d[i, INDEX[e]] += sign
    full = np.zeros((1996, 720), dtype=np.int64)
    for t in range(4):
        full[t*274:(t+1)*274, t*180:(t+1)*180] = d
    for t in range(5):
        for e in range(180):
            row = 1096+t*180+e
            if t:
                full[row, (t-1)*180+e] -= 1
            if t < 4:
                full[row, t*180+e] += 1
    assert np.all(np.sum(full != 0, axis=0) == 6)
    assert np.all(np.sum(d != 0, axis=0) == 4)
    interior = np.flatnonzero(np.sum(d != 0, axis=1) == 4)
    assert len(interior) == 98
    for p in interior:
        assert int(np.sum((d @ d[p])**2)) == 28
        assert all(len(set(np.flatnonzero(d[p])) & set(np.flatnonzero(d[j]))) <= 1
                   for j in range(274) if j != p)
    return d, full, interior


DS, D, INTERIOR = original_inventory()


def signs(z):
    bits = (1-z.reshape(-1))//2
    return 1-2*((D @ bits) % 2)


def qform(z, v, w=None):
    if w is None:
        w = v
    return int(np.sum(signs(z)*(D @ v.reshape(-1))*(D @ w.reshape(-1))))


def field(z, v=None, theta=0.):
    q = np.zeros((4, N, 4)); q[..., 0] = z
    if v is not None:
        arg = np.zeros((4, N, 3)); arg[..., 0] = theta*v.reshape(4, N)
        q = qmul(q, qexp(arg))
    return q


def legal_block(v):
    cols = np.tile(COL, 4)[np.flatnonzero(v.reshape(-1))]
    legal = []
    if np.all(cols <= 3): legal.append('A')
    if np.all(cols >= 1): legal.append('B')
    assert legal
    return legal


def finite_drop(z, v):
    dv = D @ v.reshape(-1)
    h = qform(z, v)
    fourth = int(np.sum(dv**4))
    theta = Fraction(1, 256)
    guaranteed = -theta**2*h/2-theta**4*fourth/24
    assert guaranteed > Fraction(1, 65536)
    # Stable evaluation, supplemented by the quaternion original-word action.
    actual = float(-np.sum(signs(z)*2*np.sin(np.asarray(dv, float)/512)**2))
    original_drop = action(field(z))-action(field(z, v, 1/256))
    assert actual >= float(guaranteed)-1e-12
    assert abs(actual-original_drop) < 2e-10
    return dict(hessian=h, norm_squared=int(np.sum(v*v)),
                max_word_frequency=int(np.max(np.abs(dv))),
                fourth_word_sum=fourth, legal_blocks=legal_block(v),
                rigorous_drop_lower=str(guaranteed),
                uniform_drop_lower='1/65536', cosine_drop=actual,
                original_quaternion_drop=original_drop)


def gf2_solve(a, b):
    a = np.asarray(a, dtype=np.uint8).copy() % 2
    b = np.asarray(b, dtype=np.uint8).copy() % 2
    aug = np.column_stack([a, b]); piv = []; row = 0
    for col in range(a.shape[1]):
        inds = np.flatnonzero(aug[row:, col])
        if not len(inds): continue
        k = row+int(inds[0]); aug[[row, k]] = aug[[k, row]]
        for j in np.flatnonzero(aug[:, col]):
            if j != row: aug[j] ^= aug[row]
        piv.append(col); row += 1
        if row == len(a): break
    assert not np.any((np.sum(aug[:, :-1], axis=1) == 0) & (aug[:, -1] != 0))
    x = np.zeros(a.shape[1], dtype=np.uint8)
    for j, col in enumerate(piv): x[col] = aug[j, -1]
    assert np.array_equal((a @ x) % 2, b)
    return x, len(piv)


def pick_face(base, axes):
    return next(i for i in INTERIOR if FACES[i][:3] == (base, *axes))


def run_case(p, start, length, tight=False):
    z = RNG.choice((-1, 1), size=(4, N))
    edge = int(np.flatnonzero(DS[p])[0])
    if tight:
        # Exactly one negative face among the13 touching the four chosen edges;
        # exactly one chosen edge is negative. This realizes xHx=0 at r=1.
        touch = np.flatnonzero(np.any(DS[:, np.flatnonzero(DS[p])] != 0, axis=1))
        a = [DS[j] % 2 for j in touch]
        b = [int(j == p) for j in touch]
        for e in np.flatnonzero(DS[p]):
            row = np.zeros(N, dtype=int); row[e] = 1
            a.append(row); b.append(int(e == edge))
        bits, _ = gf2_solve(a, b)
        z[:] = 1; z[start] = 1-2*bits.astype(int)
    else:
        for t in range(4):
            want = -1 if start <= t < start+length else 1
            got = int(np.prod(z[t, np.flatnonzero(DS[p])]))
            z[t, edge] *= want*got
    sp = signs(z)[:1096].reshape(4, 274)
    assert np.array_equal(sp[:, p] == -1,
                          np.array([start <= t < start+length for t in range(4)]))
    x = np.zeros((4, N), dtype=np.int64)
    x[start:start+length] = DS[p]
    spatial = sum(int(np.sum(sp[t]*(DS @ DS[p])**2))
                  for t in range(start, start+length))
    assert spatial <= -4*length
    ts = signs(z)[1096:].reshape(5, N)
    ends = []
    for t in (start, start+length):
        s = ts[t, np.flatnonzero(DS[p])]
        assert int(np.prod(s)) == -1 and int(np.sum(s)) <= 2
        ends.append(int(np.sum(s)))
    hx = qform(z, x)
    assert hx == spatial+sum(ends) and hx <= 4-4*length
    if length == 1:
        t2 = start+1 if start < 3 else start-1
        y = np.zeros_like(x); y[t2, edge] = 1
        cross = qform(z, x, y)
        assert abs(cross) == 1 and qform(z, y) <= 6
        v = 6*x-cross*y
        assert qform(z, v) <= -6 and int(np.sum(v*v)) == 145
    else:
        cross = None; v = x
        assert qform(z, v) <= -4*(length-1)
    if tight: assert hx == 0
    return dict(kind='negative_fully_free_plaquette_run', face=int(p),
                face_geometry=str(FACES[p][:3]), start_time=start+1,
                run_length=length, tight_zero_first_direction=tight,
                unaugmented_hessian=hx, spatial_contribution=spatial,
                temporal_end_contributions=ends, adjacent_time_cross=cross,
                **finite_drop(z, v))


def high_incidence_case():
    z = np.ones((4, N), dtype=int)
    e = INDEX[((2, 1, 1), 0)]; z[1, e] = -1
    x = np.zeros((4, N), dtype=int); x[1, e] = 1
    y = np.zeros_like(x); y[2, e] = 1
    count = int(np.sum(signs(z)[D[:, N+e] != 0] == -1))
    assert count == 6 and qform(z, x) == 6-2*count
    b = qform(z, x, y); assert abs(b) == 1
    v = 6*x-b*y
    return dict(kind='three_or_more_negative_incident_faces_escape',
                negative_incident_faces=count, **finite_drop(z, v))


def boundary_graph_case():
    targets = [tuple(s[k]+(k == mu) for k in range(3)) for s, mu in COORDS]
    vertices = sorted({s for s, mu in COORDS} | set(targets))
    index = {v: i for i, v in enumerate(vertices)}
    e = np.zeros((N, len(vertices)), dtype=np.int64)
    for j, ((s, mu), r) in enumerate(zip(COORDS, targets)):
        e[j, index[s]] = 1; e[j, index[r]] = -1
    assert len(vertices) == 107
    boundary = DS @ e
    assert np.all(boundary[INTERIOR] == 0)
    remaining = np.flatnonzero(np.sum(DS != 0, axis=1) < 4)
    assert len(remaining) == 176
    assert all(sorted(boundary[j][boundary[j] != 0]) == [-1, 1] for j in remaining)
    _, cycle_rank = gf2_solve(DS[INTERIOR], np.zeros(98, dtype=int))
    _, gradient_rank = gf2_solve(e, np.zeros(N, dtype=int))
    assert cycle_rank == 74 and gradient_rank == 106
    for vertex in vertices:
        inc = np.flatnonzero(e[:, index[vertex]])
        assert np.all(COL[inc] <= 3) or np.all(COL[inc] >= 1)
    # A static low-boundary vertex star is in the remaining necessary-test class,
    # but has a genuine legal collective descent; it is NOT a stable example.
    phi = np.zeros(len(vertices), dtype=int); phi[index[(0, 2, 1)]] = 1
    star = e @ phi
    z = np.tile(1-2*(star % 2), (4, 1))
    ss = signs(z)
    assert np.all(ss[:1096].reshape(4, 274)[:, INTERIOR] == 1)
    counts = np.sum((D != 0)*(ss[:, None] == -1), axis=0)
    assert int(np.max(counts)) == 2
    v = np.tile(star, (4, 1))
    assert int(np.sum(v*v)) == 20 and qform(z, v) == -26
    return [dict(kind='exact_free_graph_and_boundary_curvature_reduction',
                 vertices=107, internal_box_vertices=60, terminal_leaves=47,
                 free_edges=180, fully_free_faces=98, boundary_faces=176,
                 cycle_rank_over_GF2=74, gradient_rank_over_GF2=106,
                 every_boundary_row_is_single_endpoint_difference=True,
                 every_vertex_star_fits_an_actual_conditional_block=True),
            dict(kind='boundary_only_curved_center_remaining_tests_are_not_stability',
                 maximum_negative_incidence=2,
                 negative_boundary_faces_per_time=int(np.sum(ss[:274] == -1)),
                 **finite_drop(z, v))]


def tube_checks():
    eta = Fraction(1, 2**40); delta = Fraction(1, 2**16)
    error = 4*Fraction(1, 2**20)+100*eta
    assert delta-error > delta/2
    assert Fraction(20*39, 256) < 4
    # One actual noncommuting perturbation near the exact tight run witness.
    p = pick_face((0, 1, 1), (0, 1))
    z = np.ones((4, N), dtype=int)
    z[1, np.flatnonzero(DS[p])[0]] = -1
    x = np.zeros_like(z); x[1] = DS[p]
    y = np.zeros_like(z); y[2, np.flatnonzero(DS[p])[0]] = 1
    v = 6*x-qform(z, x, y)*y
    xx = RNG.normal(size=(4, N, 3)); xx *= 1e-7/np.linalg.norm(xx)
    u = qmul(field(z), qexp(xx))
    trial = qmul(field(z, v, 1/256), qexp(xx))
    actual_gain = action(u)-action(trial)
    chord = float(np.sum(2*np.sin(np.linalg.norm(xx, axis=-1)/2)**2))
    assert chord < float(eta) and actual_gain > float(delta/2)
    return dict(kind='uniform_true_conditional_escape_tube',
                squared_chord_radius=str(eta), true_regret_lower='1/131072',
                exact_error_upper=str(error), noncommuting_chord=chord,
                original_action_gain=actual_gain,
                union_count_factor_used=False,
                both_actual_576_link_marginal_minima_retained=True)


def run():
    rows = [dict(kind='exact_original_signed_Hessian_inventory',
                 links=720, spatial_rows=1096, temporal_rows=900,
                 total_rows=1996, conditional_links=576,
                 all_links_incident_to_six_original_faces=True,
                 fully_free_spatial_plaquettes_per_time=98,
                 each_oriented_plaquette_unsigned_spatial_norm_squared=28)]
    specifications = [((0, 1, 1), (0, 1), 1, 1, True),
                      ((3, 1, 1), (0, 2), 0, 1, False),
                      ((4, 1, 1), (1, 2), 3, 1, False),
                      ((0, 1, 1), (1, 2), 1, 2, False),
                      ((2, 1, 0), (0, 2), 0, 3, False),
                      ((3, 1, 1), (0, 1), 1, 3, False),
                      ((1, 1, 1), (1, 2), 0, 4, False)]
    for base, axes, start, length, tight in specifications:
        rows.append(run_case(pick_face(base, axes), start, length, tight))
    rows.append(high_incidence_case())
    rows.extend(boundary_graph_case())
    rows.append(tube_checks())
    return dict(status='PASS', high_level_checks=len(rows), cases=rows,
                theorem_scope='Original full buffer, center fields with an interior negative spatial face or at least3 incident negative faces; explicit chord tubes',
                all_curved_center_fields_classified=False,
                conditional_PSD_promoted_to_global_minimum=False,
                continuum_gap_proved=False)


if __name__ == '__main__':
    result = run()
    path = ROOT/'tmp/ym-curved-center-escape-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], checks=result['high_level_checks'],
                          diagnostic=str(path))))
