#!/usr/bin/env python3
"""Original-worldline and spatially collective center certificates.

Only new cases are evaluated. No frozen diagnostic is regenerated.
Exact integer matrices, all principal minors, and rational budgets are
certificates; quaternion checks supplement the analytical identities.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import numpy as np
import sympy as sp
from probe_yang_mills_curved_center_escape import (
    COORDS, INDEX, COL, DS, D, INTERIOR, signs, field, qform,
    action, qexp, qmul)
from probe_yang_mills_genuine_fringe_closure import qinv

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(2026111625)
VERTICES = sorted({s for s, mu in COORDS} |
                  {tuple(s[k]+(k == mu) for k in range(3)) for s, mu in COORDS})
VI = {v: i for i, v in enumerate(VERTICES)}
E = np.zeros((180, 107), dtype=np.int64)
for j, (s, mu) in enumerate(COORDS):
    E[j, VI[s]] = 1
    E[j, VI[tuple(s[k]+(k == mu) for k in range(3))]] = -1
BE = DS @ E
BR = np.flatnonzero(np.sum(DS != 0, axis=1) < 4)
G_EDGES = [tuple(map(int, np.flatnonzero(row))) for row in E]
B_EDGES = [tuple(map(int, np.flatnonzero(BE[j]))) for j in BR]
DEG_G = np.sum(E*E, axis=0)
DEG_B = np.sum(BE*BE, axis=0)


def center_from_vertices(g):
    g = np.asarray(g, dtype=np.int64)
    return 1-2*(((1-g)//2) @ E.T % 2)


def vertex_field(g):
    source = np.argmax(E, axis=1)
    target = np.argmin(E, axis=1)
    return qmul(g[..., source, :], qinv(g[..., target, :]))


def chain(z, vertex):
    sf = signs(z)
    b = sf[:1096].reshape(4, 274) @ (BE[:, vertex]**2)
    a = sf[1096:].reshape(5, 180) @ (E[:, vertex]**2)
    j = (np.diag(b+a[:4]+a[1:])-
         np.diag(a[1:4], 1)-np.diag(a[1:4], -1))
    return a, b, j


def exact_principal_minors(matrix):
    m = sp.Matrix(matrix.tolist())
    result = []
    for size in range(1, 5):
        for ids in combinations(range(4), size):
            result.append(int(m.extract(ids, ids).det()))
    assert len(result) == 15
    return result


def chain_checks():
    rows = []
    for case, vertex in enumerate((VI[(0, 2, 1)], VI[(2, 1, 1)], VI[(5, 2, 1)])):
        g = RNG.choice((-1, 1), size=(4, 107))
        z = center_from_vertices(g)
        a, b, j = chain(z, vertex)
        # Independent pullback of the full1996-row original signed Hessian.
        columns = np.zeros((720, 4), dtype=np.int64)
        for t in range(4): columns[t*180:(t+1)*180, t] = E[:, vertex]
        inc = D @ columns
        pulled = inc.T @ (signs(z)[:, None]*inc)
        assert np.array_equal(j, pulled)
        h = qexp(RNG.normal(size=(4, 3))*.7)
        spins = np.zeros((4, 107, 4)); spins[..., 0] = g
        spins[:, vertex] = g[:, vertex, None]*h
        u = vertex_field(spins)
        direct = action(u)-action(field(z))
        wall = np.zeros((6, 4)); wall[:, 0] = 1; wall[1:5] = h
        chain_value = float(b @ (1-h[:, 0])+a @ (1-np.sum(wall[:-1]*wall[1:], axis=1)))
        x = h.copy(); x[:, 0] -= 1
        chord = float(np.sum(x*(j @ x))/2)
        assert abs(direct-chain_value) < 3e-11
        assert abs(direct-chord) < 3e-11
        support = np.flatnonzero(E[:, vertex])
        blocks = [name for name, ok in [('A', np.all(COL[support] <= 3)),
                                        ('B', np.all(COL[support] >= 1))] if ok]
        assert blocks
        rows.append(dict(kind='exact_original_noncommuting_worldline_identity',
                         vertex=VERTICES[vertex], degree_G=int(DEG_G[vertex]),
                         degree_B=int(DEG_B[vertex]), a=a.tolist(), b=b.tolist(),
                         signed_J=j.tolist(), original_pullback_exact=True,
                         action_change=direct, chord_identity_error=abs(direct-chord),
                         legal_blocks=blocks))
    return rows


def uniform_bounds():
    types = Counter(zip(map(int, DEG_G), map(int, DEG_B)))
    assert types == {(1, 4): 47, (3, 6): 1, (4, 6): 9, (5, 4): 26, (6, 0): 24}
    assert max(b+4*d for d, b in types) == 24
    assert max(b+8*d for d, b in types) == 48
    epsilon = Fraction(1, 24**3); theta = Fraction(1, 512)
    drop = epsilon*theta**2/2-2*theta**4
    weaker = epsilon*theta**2/4
    assert drop > weaker > Fraction(1, 2**34)
    eta = Fraction(1, 2**72)
    tube = Fraction(1, 2**34)-Fraction(1, 2**36)-100*eta
    assert tube > Fraction(1, 2**35)
    assert Fraction(180, 512) < 1
    return dict(kind='uniform_integer_spectral_and_nonlinear_tube_budgets',
                vertex_degree_types=[dict(d_G=d, d_B=b, count=n)
                                     for (d, b), n in sorted(types.items())],
                maximum_chain_operator_norm=24,
                smallest_nonzero_eigenvalue_lower='1/13824',
                maximum_fourth_order_coefficient_sum=48,
                exact_finite_drop_lower=str(drop), uniform_drop='2^-34',
                squared_chord_tube_radius='2^-72', true_regret_lower='2^-35',
                exact_tube_lower=str(tube))


def cube_spins(two=False):
    g = np.ones(107, dtype=np.int64)
    for i, (x, y, z) in enumerate(VERTICES):
        if x in (0, 1) and y in (1, 2) and z in (1, 2): g[i] = -1
        if two and x in (3, 4) and y in (1, 2) and z in (1, 2): g[i] = -1
    return g


def worldline_limit_case():
    g = cube_spins(); z = center_from_vertices(np.tile(g, (4, 1)))
    sf = signs(z)
    assert np.all(sf[:1096].reshape(4, 274)[:, INTERIOR] == 1)
    incident = np.sum((D != 0)*(sf[:, None] == -1), axis=0)
    assert max(incident) == 2
    types = Counter(); minimum_minor = 1000000
    for vertex in range(107):
        a, b, j = chain(z, vertex)
        minors = exact_principal_minors(j)
        assert min(minors) >= 0
        minimum_minor = min(minimum_minor, min(minors))
        d = int(DEG_G[vertex]); c = (d-int(a[0]))//2; b0 = int(b[0])
        assert np.all(b == b0) and np.all(a[1:4] == d) and a[-1] == a[0]
        even = np.array([[b0+2*d-2*c, -d], [-d, b0+d]])
        odd = even+np.diag([0, 2*d])
        assert even[0, 0] >= 0 and even[1, 1] >= 0
        assert int(even[0, 0]*even[1, 1]-d*d) >= 0
        types[(d, b0, c)] += 1
    assert int(np.sum(1-sf)) == 144
    assert int(np.sum(sf[:274] == -1)) == 8
    assert np.all(COL[z[0] == -1] <= 3)
    return dict(kind='exact_global_worldline_minima_do_not_imply_block_minimum',
                negative_vertex_cube=[[0, 1], [1, 2], [1, 2]],
                all107_worldline_matrices_PSD_exact=True,
                exact_principal_minors_checked=107*15,
                minimum_principal_minor=minimum_minor,
                parity_type_counts=[dict(d_G=d, signed_boundary_degree=b,
                                         negative_incident_free_edges=c, count=n)
                                    for (d, b, c), n in sorted(types.items())],
                maximum_negative_original_face_incidence=2,
                negative_boundary_faces_each_time=8,
                original_action=144, legal_A_identity_action=0,
                genuine_common_block_minimum=False)


def components(g):
    adjacency = [set() for _ in range(107)]
    for i, j in G_EDGES+B_EDGES:
        adjacency[i].add(j); adjacency[j].add(i)
    unseen = set(range(107)); result = []
    while unseen:
        start = min(unseen); seen = {start}; todo = [start]; unseen.remove(start)
        while todo:
            i = todo.pop()
            for j in adjacency[i]:
                if j in unseen and g[j] == g[start]:
                    unseen.remove(j); seen.add(j); todo.append(j)
        result.append(seen)
    return result


def component_trial(g, component):
    g2 = g.copy(); g2[list(component)] *= -1
    cut_G = [j for j, (u, v) in enumerate(G_EDGES) if (u in component) != (v in component)]
    cut_B = [j for j, (u, v) in enumerate(B_EDGES) if (u in component) != (v in component)]
    assert cut_G
    assert all(g[u] != g[v] for u, v in G_EDGES+B_EDGES
               if (u in component) != (v in component))
    z = center_from_vertices(np.tile(g, (4, 1)))
    z2 = center_from_vertices(np.tile(g2, (4, 1)))
    changed = np.flatnonzero(z[0] != z2[0])
    assert np.array_equal(changed, cut_G)
    blocks = [name for name, ok in [('A', np.all(COL[changed] <= 3)),
                                    ('B', np.all(COL[changed] >= 1))] if ok]
    assert blocks
    drop = 8*len(cut_B)+4*len(cut_G)
    assert action(field(z))-action(field(z2)) == drop and drop >= 4
    return z, z2, dict(component_vertices=len(component), cut_G=len(cut_G),
                      cut_B_with_multiplicity=len(cut_B), exact_original_drop=drop,
                      legal_blocks=blocks, changed_links_all_times=4*len(cut_G))


def static_action_check():
    spins = qexp(RNG.normal(size=(107, 3))*.6)
    u = np.tile(vertex_field(spins), (4, 1, 1))
    value = (4*sum(1-float(np.dot(spins[i], spins[j])) for i, j in B_EDGES)+
             2*sum(1-float(np.dot(spins[i], spins[j])) for i, j in G_EDGES))
    direct = action(u)
    assert abs(value-direct) < 2e-11
    return dict(kind='exact_static_noncommuting_ferromagnetic_graph_identity',
                boundary_original_faces=176, free_edges=180,
                boundary_weight=4, free_edge_wall_weight=2,
                original_action=direct, graph_identity_error=abs(value-direct))


def collective_checks():
    rows = []
    for two in (False, True):
        g = cube_spins(two)
        comps = [c for c in components(g) if g[min(c)] == -1]
        assert len(comps) == (2 if two else 1)
        for c in comps:
            z, z2, info = component_trial(g, c)
            rows.append(dict(kind='legal_spatially_collective_static_component_flip',
                             two_disjoint_curved_components=two, **info))
    # Same legal center flip applied to an actual noncommuting neighborhood.
    g = cube_spins(True); component = next(c for c in components(g) if g[min(c)] == -1)
    z, z2, info = component_trial(g, component)
    x = RNG.normal(size=(4, 180, 3)); x *= .1/np.linalg.norm(x)
    u = qmul(field(z), qexp(x)); trial = qmul(field(z2), qexp(x))
    eta = float(np.sum(2*np.sin(np.linalg.norm(x, axis=-1)/2)**2))
    assert eta < 1/50
    gain = action(u)-action(trial)
    assert gain >= info['exact_original_drop']-100*eta-1e-10
    assert gain >= 2
    rows.append(dict(kind='large_nonlinear_collective_escape_tube',
                     squared_chord=eta, permitted_squared_chord='1/50',
                     original_action_gain=gain, uniform_true_regret=2,
                     true_normalized_HS_bound='K_beta exp(-beta)',
                     both576_link_true_normalizers_retained=True,
                     union_multiplicity_factor_used=False))
    return rows


def negative_worldline_check():
    g = np.ones((4, 107), dtype=int); v = VI[(0, 2, 1)]; g[:, v] = -1
    z = center_from_vertices(g)
    a, b, j = chain(z, v)
    w = np.ones(4, dtype=int)
    assert int(w @ j @ w) == -26
    arg = np.zeros((4, 3)); arg[:, 0] = 1/512
    h = qexp(arg)
    spins = np.zeros((4, 107, 4)); spins[..., 0] = g
    spins[:, v] = g[:, v, None]*h
    drop = action(field(z))-action(vertex_field(spins))
    # Here the unnormalized integer direction has a much larger explicit drop.
    assert drop > 2**-34
    return dict(kind='boundary_only_center_with_global_worldline_escape',
                vertex=VERTICES[v], a=a.tolist(), b=b.tolist(), J=j.tolist(),
                exact_integer_negative_form=-26, finite_original_drop=drop,
                interior_negative_plaquette_used=False)


def spanning_partial_flip_check():
    # Both monochromatic components span the entire x direction; passing
    # that necessary geometry is still not a block-stability certificate.
    negative = {i for i, v in enumerate(VERTICES) if v[1] in (1, 2) and v[2] in (1, 2)}
    g = np.ones(107, dtype=int); g[list(negative)] = -1
    z = center_from_vertices(np.tile(g, (4, 1)))
    sf = signs(z)
    assert np.all(sf[:1096].reshape(4, 274)[:, INTERIOR] == 1)
    counts = np.sum((D != 0)*(sf[:, None] == -1), axis=0)
    assert max(counts) == 2
    minimum_minor = 1000000; types = Counter()
    for vertex in range(107):
        a, b, j = chain(z, vertex)
        minors = exact_principal_minors(j)
        assert min(minors) > 0
        minimum_minor = min(minimum_minor, min(minors))
        d = int(DEG_G[vertex]); c = (d-int(a[0]))//2; b0 = int(b[0])
        assert np.all(b == b0) and np.all(a[1:4] == d) and a[-1] == a[0]
        even = np.array([[b0+2*d-2*c, -d], [-d, b0+d]])
        assert even[0, 0] > 0 and even[1, 1] > 0
        assert int(even[0, 0]*even[1, 1]-d*d) > 0
        types[(d, b0, c)] += 1
    comps = components(g); assert len(comps) == 2
    component_sizes = []
    for component in comps:
        cuts = [j for j, (u, v) in enumerate(G_EDGES)
                if (u in component) != (v in component)]
        assert set(map(int, COL[cuts])) == {0, 1, 2, 3, 4}
        component_sizes.append(len(component))
    partial = {i for i in negative if VERTICES[i][0] <= 3}
    g2 = g.copy(); g2[list(partial)] *= -1
    z2 = center_from_vertices(np.tile(g2, (4, 1)))
    signed_G = sum(int(g[u]*g[v]) for u, v in G_EDGES
                   if (u in partial) != (v in partial))
    signed_B = sum(int(g[u]*g[v]) for u, v in B_EDGES
                   if (u in partial) != (v in partial))
    changed = np.flatnonzero(z[0] != z2[0])
    assert np.all(COL[changed] <= 3)
    assert np.array_equal(z[:, COL == 4], z2[:, COL == 4])
    before = action(field(z)); after = action(field(z2))
    assert before == 288 and after == 112
    assert -8*signed_B-4*signed_G == 176
    return dict(kind='spanning_component_geometry_still_does_not_imply_block_stability',
                negative_vertices=len(negative), component_sizes=sorted(component_sizes),
                both_component_free_edge_cuts_touch_all_five_columns=True,
                all107_worldline_matrices_positive_definite_exact=True,
                exact_principal_minors_checked=1605,
                minimum_principal_minor=minimum_minor,
                parity_type_counts=[dict(d_G=d, signed_boundary_degree=b,
                                         negative_incident_free_edges=c, count=n)
                                    for (d, b, c), n in sorted(types.items())],
                maximum_negative_original_face_incidence=2,
                partial_flip_vertices=len(partial),
                signed_boundary_cut_sum=signed_B, signed_free_edge_cut_sum=signed_G,
                original_action_before=288, original_action_after=112,
                exact_original_action_drop=176, legal_block='A',
                all_outside_A_links_exactly_unchanged=True,
                genuine_common_block_minimum=False)


def run():
    rows = [uniform_bounds()]
    rows.extend(chain_checks())
    rows.append(negative_worldline_check())
    rows.append(worldline_limit_case())
    rows.append(static_action_check())
    rows.extend(collective_checks())
    rows.append(spanning_partial_flip_check())
    return dict(status='PASS', high_level_checks=len(rows), cases=rows,
                exact_worldline_PSD_equivalent_to_global_worldline_minimum=True,
                worldline_minima_promoted_to_block_minima=False,
                static_component_collective_tube=True,
                all_center_configurations_classified=False,
                time_dependent_and_spanning_cut_complement_open=True,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    path = ROOT/'tmp/ym-boundary-center-worldlines-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_checks=result['high_level_checks'],
                          diagnostic=str(path))))
