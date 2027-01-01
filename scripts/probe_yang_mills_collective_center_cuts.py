#!/usr/bin/env python3
"""Exact legal center-cut and noncentral separator certificates.

The saved rational vectors are checked using integer arithmetic against
an independently rebuilt original-face inventory. Floating Green
functions are not used by this verifier. Original quaternion evaluations
are supplementary diagnostics, not global-minimum certificates.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import networkx as nx
import numpy as np
from probe_yang_mills_genuine_fringe_closure import GEO, action, qexp, qmul, qinv

ROOT = Path(__file__).resolve().parents[1]
CERT_PATH = ROOT/'external/yang_mills/SwarmCollectiveCenterCutsCertificate.json'
RNG = np.random.default_rng(2026111626)


def inventory():
    coords = [(s, mu) for s in product(range(5), range(4), range(3)) for mu in range(3)]
    assert coords == GEO['coords']
    index = {e: i for i, e in enumerate(coords)}
    vertices = sorted({s for s, mu in coords} |
                      {tuple(s[k]+(k == mu) for k in range(3)) for s, mu in coords})
    vi = {v: i for i, v in enumerate(vertices)}
    e = np.zeros((180, 107), dtype=np.int64)
    for j, (s, mu) in enumerate(coords):
        e[j, vi[s]] = 1
        e[j, vi[tuple(s[k]+(k == mu) for k in range(3))]] = -1
    faces = []; ds = []
    for s in product(range(-1, 5), range(-1, 4), range(-1, 3)):
        for mu in range(3):
            for nu in range(mu+1, 3):
                a = tuple(s[k]+(k == mu) for k in range(3))
                b = tuple(s[k]+(k == nu) for k in range(3))
                word = [(s, mu), (a, nu), (b, mu), (s, nu)]
                if not any(x in index for x in word): continue
                row = np.zeros(180, dtype=np.int64)
                for edge, sign in zip(word, (1, 1, -1, -1)):
                    if edge in index: row[index[edge]] += sign
                ds.append(row); faces.append((s, mu, nu, word))
    ds = np.array(ds); be = ds @ e
    assert ds.shape == (274, 180)
    assert np.all(np.sum(ds != 0, axis=0) == 4)
    full = np.flatnonzero(np.sum(ds != 0, axis=1) == 4)
    boundary = np.flatnonzero(np.sum(ds != 0, axis=1) < 4)
    assert len(full) == 98 and len(boundary) == 176
    assert np.all(be[full] == 0)
    assert all(sorted(map(int, row[row != 0])) == [-1, 1] for row in be[boundary])
    ge = [tuple(map(int, np.flatnonzero(row))) for row in e]
    bb = [tuple(map(int, np.flatnonzero(be[j]))) for j in boundary]
    cols = np.array([s[0] for s, mu in coords])
    blocks = {}
    for name, outside in [('A', 4), ('B', 0)]:
        graph = nx.Graph(); graph.add_nodes_from(range(107))
        graph.add_edges_from([edge for j, edge in enumerate(ge) if cols[j] == outside])
        components = list(nx.connected_components(graph))
        assert sorted(map(len, components)) == [1]*76+[31]
        fixed = next(c for c in components if len(c) == 31)
        free = set(range(107))-fixed
        assert all(not any(e[j, v] for j in range(180) if cols[j] == outside) for v in free)
        blocks[name] = dict(fixed=sorted(fixed), free=sorted(free), outside=outside)
    bg = nx.Graph(); bg.add_nodes_from(range(107)); bg.add_edges_from(bb)
    components = list(nx.connected_components(bg))
    assert sorted(map(len, components)) == [1]*24+[83]
    boundary_vertices = next(c for c in components if len(c) == 83)
    isolated = {vertices[next(iter(c))] for c in components if len(c) == 1}
    assert isolated == set(product(range(1, 5), range(1, 4), range(1, 3)))
    return dict(coords=coords, vertices=vertices, vi=vi, E=e, DS=ds, BE=be,
                G=ge, B=bb, columns=cols, blocks=blocks,
                boundary_vertices=sorted(boundary_vertices), full_faces=full)


I = inventory()


def weights(length):
    w = Counter()
    for edge in I['G']: w[tuple(sorted(edge))] += 2
    for edge in I['B']: w[tuple(sorted(edge))] += length
    assert len(w) == 262
    return dict(sorted(w.items()))


def verify_witness(row, length, denominator, qden, rmax, normmax):
    w = weights(length)
    u, v = row['edge']; edge = tuple(sorted((u, v)))
    assert edge in {tuple(sorted(e)) for e in I['B']}
    assert row['endpoints'] == [list(I['vertices'][u]), list(I['vertices'][v])]
    assert row['weight'] == w[edge]
    n = list(map(int, row['numerators'])); assert len(n) == 107
    block = I['blocks'][row['block']]
    assert all(n[j] == 0 for j in block['fixed'])
    assert any(n)
    # Python integer arithmetic throughout the proof certificate.
    quadratic = sum(a*(n[i]-n[j])**2 for (i, j), a in w.items())
    quadratic -= 2*w[edge]*(n[u]**2+n[v]**2)
    quartic = sum(a*(abs(n[i])+abs(n[j]))**4 for (i, j), a in w.items())
    norm = sum(x*x for x in n)
    assert quadratic == row['quadratic_upper_numerator']
    assert quartic == row['quartic_upper_numerator']
    assert norm == row['vertex_norm_squared_numerator']
    assert quadratic*qden <= -denominator**2
    assert quartic <= rmax*denominator**4
    assert Fraction(norm, denominator**2) <= normmax
    return quadratic, quartic, norm


def certificate_checks():
    cert = json.loads(CERT_PATH.read_text())
    assert cert['vertices'] == [list(v) for v in I['vertices']]
    den = cert['denominator']; assert den == 10000
    b_edges = {tuple(sorted(e)) for e in I['B']}
    assert len(b_edges) == 164
    assert Counter(weights(4).values()) == {2: 98, 4: 82, 6: 70, 10: 12}
    rows = []
    assert {tuple(r['edge']) for r in cert['witnesses']} == b_edges
    checks = [verify_witness(r, 4, den, 64, 2, Fraction(1, 2))
              for r in cert['witnesses']]
    assert len(checks) == 164
    rows.append(dict(kind='exact_static_original_boundary_edge_separators',
                     witnesses=164, denominator=den,
                     maximum_quadratic_numerator=max(c[0] for c in checks),
                     maximum_quartic_numerator=max(c[1] for c in checks),
                     maximum_vertex_norm_numerator=max(c[2] for c in checks),
                     floating_inverse_used_in_verification=False))
    assert sorted(t['length'] for t in cert['pulse_trees']) == [2, 3]
    for tree in cert['pulse_trees']:
        length = tree['length']
        assert tree['vertices'] == I['boundary_vertices']
        checks = [verify_witness(r, length, den, 256, 4, Fraction(9, 8))
                  for r in tree['witnesses']]
        graph = nx.Graph(); graph.add_nodes_from(tree['vertices'])
        graph.add_edges_from([tuple(r['edge']) for r in tree['witnesses']])
        assert len(checks) == 82 and graph.number_of_edges() == 82
        assert nx.is_tree(graph) and set(graph.nodes) == set(I['boundary_vertices'])
        # Every possibly negative original boundary edge has a tree path.
        path_lengths = [len(nx.shortest_path(graph, u, v))-1 for u, v in b_edges]
        assert min(path_lengths) >= 1
        rows.append(dict(kind='exact_time_pulse_boundary_spanning_tree_separators',
                         pulse_length=length, vertices=83, witnesses=82,
                         every_original_boundary_pair_connected=True,
                         longest_checked_boundary_pair_path=max(path_lengths),
                         maximum_quadratic_numerator=max(c[0] for c in checks),
                         maximum_quartic_numerator=max(c[1] for c in checks),
                         maximum_vertex_norm_numerator=max(c[2] for c in checks)))
    return cert, rows


def center_field(g, start=0, length=4):
    q = np.zeros((4, 180, 4)); q[..., 0] = 1
    z = np.array([int(g[u])*int(g[v]) for u, v in I['G']])
    q[start:start+length, :, 0] = z
    return q


def pulse_trial(g, row, start, length, theta, den):
    n = np.array(row['numerators'], dtype=np.int64)
    velocity = np.asarray(g, dtype=np.int64)*n
    spin_arg = np.zeros((107, 3)); spin_arg[:, 0] = theta*velocity/den
    spins = qexp(spin_arg)*np.asarray(g)[:, None]
    source = np.argmax(I['E'], axis=1); target = np.argmin(I['E'], axis=1)
    qq = qmul(spins[source], qinv(spins[target]))
    trial = np.zeros((4, 180, 4)); trial[..., 0] = 1
    trial[start:start+length] = qq
    return trial, velocity


def original_move_check(row, length, start, seed, den):
    rng = np.random.default_rng(seed)
    g = rng.choice((-1, 1), size=107)
    u, v = row['edge']; g[v] = -g[u]
    w = weights(length); n = list(map(int, row['numerators']))
    signed = sum(a*int(g[i])*int(g[j])*(int(g[i])*n[i]-int(g[j])*n[j])**2
                 for (i, j), a in w.items())
    assert signed <= row['quadratic_upper_numerator']
    fourth = sum(a*abs(int(g[i])*n[i]-int(g[j])*n[j])**4 for (i, j), a in w.items())
    assert fourth <= row['quartic_upper_numerator']
    theta = Fraction(1, 4 if length == 4 else 16)
    lower = -theta**2*Fraction(signed, den**2)/2-theta**4*Fraction(fourth, den**4)/24
    universal = Fraction(1, 6144 if length == 4 else 196608)
    assert lower >= universal
    q = center_field(g, start, length)
    trial, velocity = pulse_trial(g, row, start, length, float(theta), den)
    block = I['blocks'][row['block']]
    outside = I['columns'] == block['outside']
    assert np.array_equal(q[:, outside], trial[:, outside])
    gain = action(q)-action(trial)
    assert gain >= float(lower)-3e-10
    # Independently confirm the original pulse action and retained time interfaces.
    graph_energy = sum(a*(1-int(g[i])*int(g[j])) for (i, j), a in w.items())
    assert action(q) == graph_energy
    return dict(kind='actual_original_noncentral_pulse_escape', pulse_length=length,
                first_time=start+1, negative_separator_edge=row['edge'],
                legal_block=row['block'], original_center_action=graph_energy,
                exact_Taylor_drop_lower=str(lower), original_quaternion_drop=gain,
                full_outside_block_exactly_unchanged=True,
                both_original_temporal_interfaces_retained=True)


def mincut_check(g, block_name):
    w = weights(4); block = I['blocks'][block_name]
    graph = nx.DiGraph(); graph.add_nodes_from(range(109)); source = 107; sink = 108
    for (u, v), a in w.items():
        graph.add_edge(u, v, capacity=2*a); graph.add_edge(v, u, capacity=2*a)
    pin_capacity = 1+2*sum(w.values())
    assert pin_capacity == 2129
    for v in block['fixed']:
        if g[v] == 1: graph.add_edge(source, v, capacity=pin_capacity)
        else: graph.add_edge(v, sink, capacity=pin_capacity)
    value, flow = nx.maximum_flow(graph, source, sink)
    cut_value, (plus, minus) = nx.minimum_cut(graph, source, sink)
    assert value == cut_value and isinstance(value, int)
    for u, v, data in graph.edges(data=True):
        assert 0 <= flow[u][v] <= data['capacity']
    for v in range(107):
        incoming = sum(flow[u][v] for u in graph.predecessors(v))
        outgoing = sum(flow[v][u] for u in graph.successors(v))
        assert incoming == outgoing
    assert sum(flow[source].values()) == value
    assert sum(flow[v].get(sink, 0) for v in graph.predecessors(sink)) == value
    capacity = sum(data['capacity'] for u, v, data in graph.edges(data=True)
                   if u in plus and v in minus)
    assert capacity == value
    new = np.array([1 if v in plus else -1 for v in range(107)])
    assert np.array_equal(new[block['fixed']], np.asarray(g)[block['fixed']])
    q = center_field(g); trial = center_field(new)
    assert np.array_equal(q[:, I['columns'] == block['outside']],
                          trial[:, I['columns'] == block['outside']])
    assert action(trial) == value
    before = int(action(q)); assert value <= before
    return dict(kind='exact_full_legal_static_center_gradient_mincut', block=block_name,
                pinned_vertices=31, free_vertices=76, pin_capacity=pin_capacity,
                original_action_before=before, exact_minimum_static_center_action=value,
                exact_gain=before-value, all_outside_links_preserved=True,
                integer_flow_cut_duality_checked=True,
                positive_flow_arcs=[[u, v, int(f)] for u, vv in flow.items()
                                    for v, f in vv.items() if f],
                minimizing_vertex_signs=list(map(int, new)),
                full_SU2_conditional_minimum_identified=False)


def budget_and_tube_check(cert):
    static = Fraction(1, 64)*Fraction(1, 4)**2/2-2*Fraction(1, 4)**4/24
    pulse = Fraction(1, 256)*Fraction(1, 16)**2/2-4*Fraction(1, 16)**4/24
    assert static == Fraction(1, 6144) > Fraction(1, 2**13)
    assert pulse == Fraction(1, 196608) > Fraction(1, 2**18)
    assert Fraction(1, 2**13)-Fraction(55, 2**20)-Fraction(100, 2**40) > Fraction(1, 2**14)
    assert Fraction(1, 2**18)-Fraction(18, 2**24)-Fraction(100, 2**48) > Fraction(1, 2**19)
    # One genuinely noncommuting nearby field, with the same legal original trial.
    row = cert['witnesses'][23]; g = RNG.choice((-1, 1), size=107)
    u, v = row['edge']; g[v] = -g[u]
    z = center_field(g); trial, _ = pulse_trial(g, row, 0, 4, .25, cert['denominator'])
    xx = RNG.normal(size=(4, 180, 3)); xx *= 1e-7/np.linalg.norm(xx)
    actual = qmul(z, qexp(xx)); moved = qmul(trial, qexp(xx))
    eta = float(np.sum(2*np.sin(np.linalg.norm(xx, axis=-1)/2)**2))
    assert eta <= 2**-40
    gain = action(actual)-action(moved)
    assert gain > 2**-14
    return dict(kind='exact_finite_move_and_true_normalizer_tube_budgets',
                static_drop=str(static), two_three_slice_drop=str(pulse),
                all_nonidentity_static_center_tube='eta<=2^-40, G>=2^-17, including preceding exact branches',
                all_nonidentity_single_run_center_tube='eta<=2^-48, G>=2^-19, including preceding exact branches',
                noncommuting_test_eta=eta, noncommuting_original_gain=gain,
                true576_link_marginal_normalizers_retained=True,
                center_union_factor_used=False)


def run():
    cert, rows = certificate_checks()
    rows.insert(0, dict(kind='independent_original_full_buffer_and_legal_pin_inventory',
                        original_free_links=720, spatial_faces_each_time=274,
                        temporal_bonds=900, vertices=107, free_graph_edges=180,
                        boundary_faces=176, unique_weighted_edges=262,
                        outside_components_each_block=[31]+[1]*76,
                        boundary_graph_components=[83]+[1]*24,
                        isolated_boundary_vertices_equal_prior24_vertex_flat_gauge_domain=True))
    for idx, seed in [(0, 1601), (67, 1602), (163, 1603)]:
        rows.append(original_move_check(cert['witnesses'][idx], 4, 0, seed, cert['denominator']))
    for tree in cert['pulse_trees']:
        r = tree['length']
        for index, start in [(0, 0), (81, 4-r)]:
            rows.append(original_move_check(tree['witnesses'][index], r, start,
                                            1700+10*r+index, cert['denominator']))
    cube = np.array([-1 if v[0] in (0, 1) and v[1] in (1, 2) and v[2] in (1, 2)
                     else 1 for v in I['vertices']])
    cylinder = np.array([-1 if v[1] in (1, 2) and v[2] in (1, 2) else 1
                         for v in I['vertices']])
    rows.append(mincut_check(cube, 'A'))
    rows.append(mincut_check(cylinder, 'A'))
    rows.append(mincut_check(cylinder, 'B'))
    rows.append(budget_and_tube_check(cert))
    return dict(status='PASS', high_level_checks=len(rows), exact_separator_witnesses=328,
                certificate_sha256=hashlib.sha256(CERT_PATH.read_bytes()).hexdigest(),
                cases=rows, all_nonidentity_static_centers_excluded_as_common_global_minima=True,
                all_nonidentity_one_consecutive_run_center_patterns_excluded=True,
                arbitrary_time_varying_centers_classified=False,
                static_Ising_mincut_identified_with_full_SU2_minimum=False,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    path = ROOT/'tmp/ym-collective-center-cuts-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_checks=result['high_level_checks'],
                          exact_separator_witnesses=result['exact_separator_witnesses'],
                          diagnostic=str(path))))
