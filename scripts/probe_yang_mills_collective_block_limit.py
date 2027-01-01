#!/usr/bin/env python3
"""Check the finite-block Wilson weak-coupling witness.

The actual conditional Wilson limit is justified analytically in
CollectiveBlockWeakLimit.txt. These deterministic checks verify its
geometry, gauge reduction, observable, and Gaussian Rayleigh algebra.
They do not estimate a finite-beta spectral gap by simulation.
"""
import itertools
import json
import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.special import ive

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


ONE = np.array([1., 0., 0., 0.])


def step(x, mu, sign=1):
    y = list(x)
    y[mu] += sign
    return tuple(y)


def block_geometry(n):
    sites = list(itertools.product(range(n), repeat=4))
    edge_keys = [(x, mu) for x in sites for mu in range(4)]
    edges = {key: i for i, key in enumerate(edge_keys)}
    inside_count = len(edges)
    face_keys = [(x, a, b) for x in sites for a, b in itertools.combinations(range(4), 2)]
    for a, b in itertools.combinations(range(4), 2):
        for fixed in (a, b):
            for other in itertools.product(range(n), repeat=3):
                x, iterator = [], iter(other)
                for mu in range(4):
                    x.append(-1 if mu == fixed else next(iterator))
                face_keys.append((tuple(x), a, b))
    faces, rows, columns, values = [], [], [], []
    for p, (x, a, b) in enumerate(face_keys):
        keys = [(x, a), (step(x, a), b), (step(x, b), a), (x, b)]
        face = []
        for key, sign in zip(keys, [1, 1, -1, -1]):
            if key not in edges:
                edges[key] = len(edges)
                edge_keys.append(key)
            e = edges[key]
            face.append(e)
            if e < inside_count:
                rows.append(p)
                columns.append(e)
                values.append(sign)
        faces.append(face)
    curl = coo_matrix((values, (rows, columns)),
                      shape=(len(faces), inside_count), dtype=np.int64).tocsr()
    interior = list(itertools.product(range(1, n), repeat=4))
    interior_index = {x: i for i, x in enumerate(interior)}
    rows, columns, values = [], [], []
    for e, (x, mu) in enumerate(edge_keys[:inside_count]):
        for y, sign in [(x, 1), (step(x, mu), -1)]:
            if y in interior_index:
                rows.append(e)
                columns.append(interior_index[y])
                values.append(sign)
    gauge = coo_matrix((values, (rows, columns)),
                       shape=(inside_count, len(interior)), dtype=np.int64).tocsr()
    tree = [edges[(step(x, 0, -1), 0)] for x in interior]
    hessian = (curl.T@curl).tocsr()
    assert inside_count == 4*n**4
    assert len(faces) == 6*n**4+12*n**3
    counts = np.diff(curl.indptr)
    assert np.count_nonzero(counts == 1) == 12*n**3
    assert np.count_nonzero(counts >= 2) == 6*n**4
    assert (curl@gauge).nnz == 0
    assert (hessian@gauge).nnz == 0
    assert np.all(hessian.diagonal() == 6)
    return dict(n=n, sites=sites, edges=edges, edge_keys=edge_keys,
                inside_count=inside_count, face_keys=face_keys,
                faces=np.array(faces, dtype=int), curl=curl, hessian=hessian,
                interior=interior, gauge=gauge, tree=tree)


def modular_rank(matrix, prime=101):
    a = np.asarray(matrix, dtype=np.int64).copy() % prime
    row = 0
    for column in range(a.shape[1]):
        candidates = np.flatnonzero(a[row:, column])
        if len(candidates) == 0:
            continue
        pivot = row+int(candidates[0])
        a[[row, pivot]] = a[[pivot, row]]
        a[row] = (a[row]*pow(int(a[row, column]), -1, prime)) % prime
        targets = np.flatnonzero(a[row+1:, column])+row+1
        a[targets] = (a[targets]-a[targets, column, None]*a[row]) % prime
        row += 1
        if row == a.shape[0]:
            break
    return row


def profile_data(data):
    n = data['n']
    w = np.sin(np.pi*np.arange(1, n)/n)**2
    f = np.array([np.prod(w[list(x)]) if (a, b) == (0, 1)
                  and all(0 <= j <= n-2 for j in x) else 0.
                  for x, a, b in data['face_keys']])
    ell = np.asarray(data['curl'].T@f)
    paths = {}
    for p in np.flatnonzero(f):
        x, _, _ = data['face_keys'][p]
        at, path = (0, 0, 0, 0), []
        for mu in range(4):
            for _ in range(x[mu]):
                path.append(data['edges'][at, mu])
                at = step(at, mu)
        assert at == x
        paths[p] = path
    divergence = {}
    for (x, mu), coefficient in zip(data['edge_keys'], ell):
        divergence[x] = divergence.get(x, 0.)+coefficient
        y = step(x, mu)
        divergence[y] = divergence.get(y, 0.)-coefficient
    assert max(map(abs, divergence.values())) < 2e-15
    return dict(w=w, f=f, ell=ell, paths=paths)


def witness(field, data, profile):
    holonomies = face_value(field[data['faces']])
    vector = np.zeros(3)
    for p, path in profile['paths'].items():
        transport = ONE.copy()
        for e in path:
            transport = qmul(transport, field[e])
        rooted = qmul(qmul(transport, holonomies[p]), qinv(transport))
        vector += profile['f'][p]*rooted[1:]
    return float(vector@vector)


def transform(field, data, gauges):
    result = field.copy()
    for e, (x, mu) in enumerate(data['edge_keys']):
        result[e] = qmul(qmul(gauges.get(x, ONE), field[e]),
                         qinv(gauges.get(step(x, mu), ONE)))
    return result


def fix_tree(field, data):
    gauges = {}
    for x in sorted(data['interior']):
        parent = step(x, 0, -1)
        gauges[x] = qmul(gauges.get(parent, ONE), field[data['edges'][parent, 0]])
    result = transform(field, data, gauges)
    assert np.max(abs(result[data['tree']]-ONE)) < 4e-15
    assert np.max(abs(result[data['inside_count']:]-field[data['inside_count']:])) < 4e-15
    return result


def profile_and_covariance_checks():
    rows = []
    for n in [3, 4, 5]:
        data = block_geometry(n)
        profile = profile_data(data)
        ell, w = profile['ell'], profile['w']
        n0 = float(w@w)
        extended = np.pad(w, 2)
        lw = 2*extended[1:-1]-extended[:-2]-extended[2:]
        m1 = float(np.sum(np.diff(extended)**2)/n0)
        m2 = float(lw@lw/n0)
        lam = 4*math.sin(math.pi/n)**2
        assert abs(n0-3*n/8) < 2e-15
        assert abs(m1-lam/3) < 3e-15
        assert abs(m2-lam**2*(n-1)/(3*n)) < 5e-15
        norm2 = float(ell@ell)
        energy = float(ell@(data['hessian']@ell))
        assert abs(norm2-2*m1*n0**4) < 2e-13
        assert abs(energy/norm2-lam*(2-1/n)) < 5e-15
        invertible = (data['hessian']+data['gauge']@data['gauge'].T).astype(float)
        solution = spsolve(invertible.tocsc(), ell)
        residual = float(np.linalg.norm(invertible@solution-ell)/np.linalg.norm(ell))
        assert residual < 2e-13
        sigma2 = float(ell@solution)
        deltas = ell**2/6
        rayleigh = float(2*np.sum(deltas)/sigma2-np.sum(deltas**2)/sigma2**2)
        upper = lam*(2-1/n)/3
        assert 0 < rayleigh <= norm2/(3*sigma2) <= upper+2e-13
        rank = None
        if n == 3:
            retained = np.setdiff1d(np.arange(data['inside_count']), data['tree'])
            rank = modular_rank(data['curl'][:, retained].toarray())
            assert rank == data['inside_count']-len(data['interior'])
        rows.append(dict(side=n, inside_links=data['inside_count'],
                         touched_plaquettes=len(data['faces']),
                         gauge_vertices=len(data['interior']),
                         reduced_curl_mod101_rank=rank,
                         full_lattice_divergence_zero=True,
                         norm2=norm2, Hessian_Rayleigh=energy/norm2,
                         variance_per_color=sigma2, solve_relative_residual=residual,
                         limiting_GI_heatbath_Rayleigh=rayleigh,
                         proved_Rayleigh_upper_bound=upper))
    return rows


def gauge_and_action_checks():
    rng = np.random.default_rng(2026111507)
    data, rows, expansions = block_geometry(3), [], []
    profile = profile_data(data)
    identity = np.tile(ONE, (len(data['edges']), 1))
    for trial in range(6):
        field = identity.copy()
        field[:data['inside_count']] = qexp(rng.normal(size=(data['inside_count'], 3)))
        fixed = fix_tree(field, data)
        before = float(np.sum(1-face_value(field[data['faces']])[:, 0]))
        after = float(np.sum(1-face_value(fixed[data['faces']])[:, 0]))
        gauge_action_error = abs(before-after)
        gauge_witness_error = abs(witness(field, data, profile)-witness(fixed, data, profile))
        assert gauge_action_error < 2e-12
        assert gauge_witness_error < 3e-13
        gauges = {x: qexp(rng.normal(size=3)) for x in data['interior']}
        pure_gauge = transform(identity, data, gauges)
        pure_gauge_error = float(np.max(abs(fix_tree(pure_gauge, data)-identity)))
        assert pure_gauge_error < 4e-15
        vertices = set(x for x, _ in data['edge_keys'])
        vertices.update(step(x, mu) for x, mu in data['edge_keys'])
        all_gauges = {x: qexp(rng.normal(size=3)) for x in sorted(vertices)}
        transformed = transform(field, data, all_gauges)
        full_gauge_error = abs(witness(field, data, profile)-witness(transformed, data, profile))
        assert full_gauge_error < 3e-13
        local = rng.normal(size=(data['inside_count'], 3))
        local /= np.linalg.norm(local)
        tangent = np.zeros((len(field), 3))
        tangent[:data['inside_count']] = local
        actual = action_data(identity, data['faces'], tangent)['second_variation']
        expected = float(np.sum(local*(data['hessian']@local)))
        jet_error = abs(actual-expected)
        assert jet_error < 4e-14
        rows.append(dict(trial=trial, gauge_action_error=gauge_action_error,
                         gauge_witness_error=gauge_witness_error,
                         full_gauge_witness_error=full_gauge_error,
                         pure_gauge_reduction_error=pure_gauge_error,
                         actual_Wilson_Hessian_error=jet_error))
        if trial == 0:
            vector = profile['ell']@local
            expected_f = float(vector@vector)
            for t in [.04, .02, .01, .005, .0025]:
                moved = qexp(t*tangent)
                action = float(np.sum(1-face_value(moved[data['faces']])[:, 0]))
                value = witness(moved, data, profile)
                assert abs(action/t**2-expected/2) < 4*t
                assert abs(value/t**2-expected_f) < t
                expansions.append(dict(t=t, scaled_action=action/t**2,
                                       action_quadratic=expected/2,
                                       scaled_GI_witness=value/t**2,
                                       witness_quadratic=expected_f))
    return dict(gauge_and_jet_cases=rows, small_field_expansion=expansions)


def threshold_checks():
    rows = []
    for n in [1, 2, 3, 4, 5, 8, 12, 32, 64, 128, 512, 1024]:
        theta = math.pi/(n+1)
        eta = (2/(math.tan(theta/2)**2*n*(n+1)))**4
        delta = 6*math.sin(theta/2)**2*(5+math.cos(theta))
        threshold = delta/eta
        upper = 1. if n <= 2 else 4/3*(2-1/n)*math.sin(math.pi/n)**2
        assert upper < threshold
        if n >= 3:
            assert upper < 8*math.pi**2/(3*n*n) < 135/(4*n*n) <= delta*(1+1e-14)
        rows.append(dict(side=n, eta=eta, delta=delta,
                         old_sufficient_threshold=threshold,
                         large_beta_gap_limsup_upper_bound=upper))
    return rows


def actual_one_link_conditional_checks():
    """Check exact S^3 tilted-Haar moments at prescribed small fields.

    These fields are deterministic, not drawn from the block Gibbs law.
    The check validates the local conditional limit, not a finite-beta
    block covariance or gap estimate.
    """
    rng = np.random.default_rng(2026111508)
    data = block_geometry(3)
    local = rng.normal(size=(data['inside_count'], 3))
    local[data['tree']] = 0.
    tangent = np.zeros((len(data['edges']), 3))
    tangent[:data['inside_count']] = local
    retained = np.setdiff1d(np.arange(data['inside_count']), data['tree'])
    selected = [data['tree'][0], data['tree'][-1], int(retained[7]), int(retained[-9])]
    rows = []
    for e in selected:
        target_mean = local[e]-(data['hessian']@local)[e]/6
        touching = data['faces'][np.any(data['faces'] == e, axis=1)]
        assert len(touching) == 6
        for beta in [100., 400., 1600., 6400.]:
            field = qexp(tangent/math.sqrt(beta))
            staple = np.zeros(4)
            for component in range(4):
                field[e] = np.eye(4)[component]
                staple[component] = np.sum(face_value(field[touching])[:, 0])
            norm = float(np.linalg.norm(staple))
            direction, kappa = staple/norm, beta*norm
            mean_radius = float(ive(2, kappa)/ive(1, kappa))
            mean = math.sqrt(beta)*mean_radius*direction[1:]
            covariance = beta*((mean_radius/kappa)*np.eye(3)
                              +(1-4*mean_radius/kappa-mean_radius**2)
                              *np.outer(direction[1:], direction[1:]))
            mean_error = float(np.linalg.norm(mean-target_mean))
            covariance_error = float(np.linalg.norm(covariance-np.eye(3)/6, ord=2))
            assert mean_error < 5/math.sqrt(beta)
            assert covariance_error < 3/math.sqrt(beta)
            rows.append(dict(link=e, tree_edge=e in data['tree'], beta=beta,
                             actual_staple_norm=norm,
                             scaled_conditional_mean=mean.tolist(),
                             Gaussian_target_mean=target_mean.tolist(),
                             mean_error=mean_error,
                             scaled_conditional_covariance_error=covariance_error))
    return rows


def main():
    print(json.dumps(dict(status='passed',
                         profile_and_covariance=profile_and_covariance_checks(),
                         actual_Wilson_gauge_and_observable=gauge_and_action_checks(),
                         actual_one_link_conditional_moments=actual_one_link_conditional_checks(),
                         threshold_comparison=threshold_checks(),
                         witness_upper_asymptotic_constant=8*math.pi**2/3,
                         threshold_asymptotic_constant=9*math.pi**10/4096,
                         actual_fixed_block_Wilson_limit_proved_analytically=True,
                         fixed_block_sizes_excluded_for_this_criterion=True,
                         growing_block_limit_controlled=False,
                         explicit_beta_onset_certified=False,
                         actual_gap_identified_with_Gaussian_gap=False,
                         physical_mass_gap_proved=False,
                         physical_gaplessness_proved=False,
                         lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
