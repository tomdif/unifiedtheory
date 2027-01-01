#!/usr/bin/env python3
"""Exact original collar geometry, static gauges and normalized defect checks."""
import itertools
import json
import math
from collections import Counter, defaultdict, deque

import numpy as np
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_swarm_physical_sector import cell_data
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection

ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(20261116161)


def shift(x, mu, step=1):
    y = list(x); y[mu] += step
    return tuple(y)


def spatial_face(x, mu, nu):
    return [((x, mu), 1), ((shift(x, mu), nu), 1),
            ((shift(x, nu), mu), -1), ((x, nu), -1)]


def geometry(length, times):
    free_spatial = {((x, 0, 0), mu) for x in range(length) for mu in range(3)}
    faces = {}
    for x, mu in free_spatial:
        for nu in range(3):
            if mu == nu:
                continue
            a, b = sorted((mu, nu))
            for base in (x, shift(x, nu, -1)):
                faces[base, a, b] = spatial_face(base, a, b)
    exterior = set(e for word in faces.values() for e, s in word)-free_spatial
    free = [(t, x, mu) for t in range(1, times+1) for x, mu in sorted(free_spatial)]
    collar = [(t, x, mu) for t in range(1, times+1) for x, mu in sorted(exterior)]
    collar += [(t, x, mu) for t in (0, times+1) for x, mu in sorted(free_spatial)]
    collar.sort()
    endpoints = [(x, shift(x, mu)) for t, x, mu in collar]
    vertices = sorted(set(x for pair in endpoints for x in pair))
    factors = []
    for t in range(1, times+1):
        factors += [[((t, x, mu), s) for (x, mu), s in word]
                    for word in faces.values()]
    for x, mu in sorted(free_spatial):
        factors += [[((t, x, mu), 1), ((t+1, x, mu), -1)]
                    for t in range(times+1)]
    assert len(faces) == 7*length+2
    assert len(exterior) == 12*length+9
    assert len(vertices) == 8*length+8
    assert len(collar) == times*(12*length+9)+6*length
    return dict(length=length, times=times, free=free, collar=collar,
                endpoints=endpoints, vertices=vertices, factors=factors,
                faces=list(faces.values()), free_spatial=free_spatial)


def forest(endpoints, omitted=None):
    adjacency = defaultdict(list)
    for e, (x, y) in enumerate(endpoints):
        if e == omitted:
            continue
        adjacency[x].append((y, e, 1)); adjacency[y].append((x, e, -1))
    paths = {}; tree = set(); components = 0
    for root in sorted(adjacency):
        if root in paths:
            continue
        components += 1; paths[root] = []
        queue = deque([root])
        while queue:
            x = queue.popleft()
            for y, e, sign in adjacency[x]:
                if y not in paths:
                    paths[y] = paths[x]+[(e, sign)]
                    tree.add(e); queue.append(y)
    return paths, tree, components


def product(values, word):
    out = ONE.copy()
    for e, sign in word:
        out = qmul(out, values[e] if sign == 1 else qinv(values[e]))
    return out


def canonical(values, endpoints):
    paths, tree, components = forest(endpoints)
    transports = {x: product(values, path) for x, path in paths.items()}
    moved = np.array([qmul(qmul(transports[x], values[e]), qinv(transports[y]))
                      for e, (x, y) in enumerate(endpoints)])
    chi = float(np.max(np.linalg.norm(moved-ONE, axis=1)))
    return moved, transports, chi, tree, components


def action(values, factors):
    return sum(1-product(values, word)[0] for word in factors)


def original_geometry_and_gauge_checks():
    rows = []
    for length, times in ((2, 1), (3, 1), (5, 1), (2, 2), (4, 2), (2, 3), (4, 3), (3, 8)):
        geo = geometry(length, times)
        _, tree, components = forest(geo['endpoints'])
        assert components == 1
        rank = len(geo['collar'])-len(geo['vertices'])+1
        assert rank == (12*times-2)*length+9*times-7
        # Exact tree-normalized small-holonomy data, then a large static gauge.
        collar0 = qexp(.025*RNG.normal(size=(len(geo['collar']), 3)))
        collar0[list(tree)] = ONE
        allkeys = geo['free']+geo['collar']
        field = {key: qexp(RNG.normal(size=3)) for key in geo['free']}
        field.update(zip(geo['collar'], collar0))
        gauges = {x: qexp(2*RNG.normal(size=3)) for x in geo['vertices']}
        transformed = {key: qmul(qmul(gauges[key[1]], value),
                                 qinv(gauges[shift(key[1], key[2])]))
                       for key, value in field.items()}
        collar1 = np.array([transformed[key] for key in geo['collar']])
        flat, transports, chi, tree, components = canonical(collar1, geo['endpoints'])
        canonical_field = {key: qmul(qmul(transports[key[1]], value),
                                     qinv(transports[shift(key[1], key[2])]))
                           for key, value in transformed.items()}
        before = action(field, geo['factors'])
        gauge_error = abs(before-action(transformed, geo['factors']))
        canonical_error = abs(before-action(canonical_field, geo['factors']))
        original_chi = np.max(np.linalg.norm(collar0-ONE, axis=1))
        assert abs(chi-original_chi) < 3e-14
        tree_error = float(np.max(np.linalg.norm(flat[list(tree)]-ONE, axis=1)))
        assert tree_error < 3e-14
        assert gauge_error < 3e-11 and canonical_error < 3e-11
        rows.append(dict(length=length, times=times, collar_links=len(geo['collar']),
                         collapsed_vertices=len(geo['vertices']), cycle_rank=rank,
                         original_touching_factors=len(geo['factors']),
                         raw_gauged_collar_radius=float(np.max(np.linalg.norm(collar1-ONE, axis=1))),
                         invariant_holonomy_radius=chi, tree_error=tree_error,
                         original_action_gauge_error=gauge_error,
                         original_action_canonical_error=canonical_error))
    return rows


def temporal_flatness_counterexamples():
    rows = []
    for times in (1, 3, 8):
        geo = geometry(3, times); center = (0, 0, 0)
        gauge = lambda t, x: -ONE if t == times+1 and x == center else ONE
        field = {key: qmul(gauge(key[0], key[1]), qinv(gauge(key[0], shift(key[1], key[2]))))
                 for key in geo['free']+geo['collar']}
        max_spatial_error = 0.
        for t in range(times+2):
            values = {(x, mu): qmul(gauge(t, x), qinv(gauge(t, shift(x, mu))))
                      for word in geo['faces'] for (x, mu), sign in word}
            max_spatial_error = max(max_spatial_error,
                                    max(np.linalg.norm(product(values, word)-ONE) for word in geo['faces']))
        collar = np.array([field[key] for key in geo['collar']])
        _, _, chi, _, _ = canonical(collar, geo['endpoints'])
        assert max_spatial_error < 1e-14 and abs(chi-2) < 1e-14
        u, v = field[0, center, 0], field[times+1, center, 0]
        assert np.linalg.norm(qmul(u, qinv(v))+ONE) < 1e-14
        h1, h2 = qexp(RNG.normal(size=(2, 3)))
        p, q = qmul(qmul(h1, u), qinv(h2)), qmul(qmul(h1, v), qinv(h2))
        pair_sum = np.linalg.norm(p-ONE)**2+np.linalg.norm(q-ONE)**2
        assert abs(pair_sum-4) < 2e-14
        rows.append(dict(times=times, all_spatial_plaquette_error=max_spatial_error,
                         invariant_bad_radius=chi, antipodal_static_pair_squared_cost=pair_sum,
                         intrinsic_static_radius_lower=math.sqrt(2),
                         original_temporal_action=action(field, geo['factors'])))
    return rows


def cycle_avoiding_anchor(endpoints, anchor):
    paths, tree, components = forest(endpoints, omitted=anchor)
    for edge, (x, y) in enumerate(endpoints):
        if edge == anchor or edge in tree:
            continue
        # Erase the common root prefix to obtain the simple tree cycle.
        px, py = paths[x], paths[y]
        k = 0
        while k < min(len(px), len(py)) and px[k] == py[k]:
            k += 1
        cycle = px[k:]+[(edge, 1)]+[(e, -s) for e, s in reversed(py[k:])]
        if cycle:
            assert anchor not in [e for e, s in cycle]
            return cycle
    raise AssertionError('rank>=2 must leave a cycle after any edge is removed')


def anchor_obstruction_checks():
    rows = []
    for length, times in ((2, 1), (3, 8)):
        geo = geometry(length, times); j = len(geo['collar']); v = len(geo['vertices'])
        for anchor in (0, j//2, j-1):
            cycle = cycle_avoiding_anchor(geo['endpoints'], anchor)
            assert len(cycle) <= v
            values = np.tile(ONE, (j, 1)); values[cycle[0][0]] = -ONE
            epsilon = 1/(2*v); minima = []
            for trial in range(8):
                values[anchor] = qexp(3*RNG.normal(size=3))
                assert np.linalg.norm(product(values, cycle)+ONE) < 2e-14
                _, _, chi, _, _ = canonical(values, geo['endpoints'])
                assert chi*len(cycle) >= 2-3e-13 and chi > epsilon
                minima.append(chi)
            rows.append(dict(length=length, times=times, anchor=anchor,
                             untouched_cycle_length=len(cycle), trials=8,
                             good_radius=epsilon, minimum_observed_bad_radius=min(minima),
                             exact_conditional_bad_probability=1))
    return rows


def haar_geometry_checks():
    rows = []
    for epsilon in (.001, .05, .3, 1.):
        theta = 2*math.asin(epsilon/2)
        exact = (theta-math.sin(theta)*math.cos(theta))/math.pi
        independent = integrate.quad(lambda a: 2*math.sin(a)**2/math.pi, 0, theta,
                                     epsabs=1e-18)[0]
        assert abs(exact-independent) < 2e-15
        assert exact >= epsilon**3/12
        rows.append(dict(epsilon=epsilon, cap=exact, independent_radial_integral=independent,
                         rigorous_lower=epsilon**3/12))
    # Nonabelian finite Haar-group check of tree/cycle coordinate factorization.
    nodes = np.concatenate((np.eye(4), -np.eye(4)))
    endpoints = [(0, 1), (1, 2), (2, 0), (0, 1)]
    _, tree, _ = forest(endpoints); chords = [i for i in range(4) if i not in tree]
    counts = Counter()
    for assignments in itertools.product(range(8), repeat=4):
        flat, _, chi, _, _ = canonical(nodes[list(assignments)], endpoints)
        keys = tuple(int(np.argmin(np.linalg.norm(nodes-flat[e], axis=1))) for e in chords)
        counts[keys] += 1
    assert len(counts) == 64 and set(counts.values()) == {64}
    rows.append(dict(scope='Exact Q8 Haar-group coordinate algebra, not continuous cap probability',
                     configurations=8**4, cycle_rank=2, independent_cycle_values=len(counts),
                     multiplicity_each=64, exact_identity_cycle_probability=1/64))
    return rows


def finite_normalized_defect_checks():
    indices, spins, loops, score, perms, G = cell_data()
    I = np.eye(256); Y = (0, 1); J = tuple(range(2, 8))
    ring = [(0, 1), (1, 2), (2, 3), (3, 0)]
    endpoints = [ring[i % 4] for i in J]
    paths, tree, _ = forest(endpoints)
    good = np.ones(256, dtype=bool)
    for e, (x, y) in enumerate(endpoints):
        if e in tree:
            continue
        word = paths[x]+[(e, 1)]+[(i, -s) for i, s in reversed(paths[y])]
        good &= np.prod(spins[:, [J[i] for i, s in word]], axis=1) == 1
    assert good.mean() == 1/8
    rows = []
    for beta in (.03, .2, .6, 1.2):
        mass = np.exp(beta*(score-score.max())); mass /= mass.sum(); omega = np.sqrt(mass)
        Q = [conditional_projection(indices, mass, (i,)) for i in range(8)]
        H = 8*I-sum(Q); HJ = sum(I-Q[i] for i in J)
        EJ = conditional_projection(indices, mass, J)
        EA, EB = Q[0], Q[1]
        EY = conditional_projection(indices, mass, Y)
        D = EA@EB-EY
        actual_good = EJ@(good*omega)/omega
        a = float(np.min(actual_good)); assert a > 0
        eigen = linalg.eigvalsh(HJ); gamma = float(eigen[eigen > 1e-9][0])
        assert linalg.eigvalsh(HJ-gamma*(I-EJ))[0] > -3e-12
        q = float(linalg.svdvals(D*good[None, :])[0])
        assert q < 1
        w = (~good).astype(float)
        fiber_rhs = np.diag(q*q+(1-q*q)*w)@(I-EY)
        assert linalg.eigvalsh(fiber_rhs-D.T@D)[0] > -3e-12
        energy_rhs = (1-(1-q*q)*a/2)*I+2*(1-q*q)*H/(a*gamma)
        residual = float(linalg.eigvalsh(energy_rhs-D.T@D)[0])
        assert residual > -3e-10
        # An actual state can put unit norm on bad collars despite lower mass.
        localized = w*omega; localized /= np.linalg.norm(localized)
        energy = float(localized@H@localized)
        bound = math.sqrt(1-a)+math.sqrt(energy/gamma)
        assert bound >= 1-2e-12
        rows.append(dict(beta=beta, scope='Complete finite center-valued Wilson cell; operator-algebra diagnostic',
                         actual_conditional_good_floor=a, actual_collar_gap=gamma,
                         normalized_good_fiber_angle=q,
                         full_energy_defect_residual_min=residual,
                         actual_bad_probability=float(mass@w),
                         bad_localized_state_norm=1., localized_energy=energy,
                         band_threshold=gamma*a*a/16))
    return rows


def main():
    with threadpool_limits(limits=1):
        out = dict(status='PASS', date='2026-11-16',
                   geometry_gauge=original_geometry_and_gauge_checks(),
                   temporal_obstruction=temporal_flatness_counterexamples(),
                   anchor_obstruction=anchor_obstruction_checks(),
                   haar_geometry=haar_geometry_checks(),
                   normalized_defect=finite_normalized_defect_checks())
    keys = ('geometry_gauge', 'temporal_obstruction', 'anchor_obstruction', 'haar_geometry', 'normalized_defect')
    out['high_level_cases'] = sum(len(out[key]) for key in keys)
    out['scope'] = 'Original continuous-word geometry and separately labeled finite algebra diagnostics; no continuum gap claim.'
    target = ROOT/'tmp/ym-gauge-covariant-collar-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status=out['status'], cases=out['high_level_cases'], diagnostic=str(target))))


if __name__ == '__main__':
    main()
