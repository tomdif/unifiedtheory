#!/usr/bin/env python3
"""Original-law geometry and exact constants for stationary collar typicality.

Finite Q8 checks test thermodynamic algebra, not continuous Wilson spectra.
"""
import itertools
import json
import math
from collections import defaultdict, deque
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(2026111618)


def exact_constants():
    eta, R, r, f = F(1, 10**12), F(1, 1000), F(1, 100000), F(7, 50)
    assert 1-18*eta-72*R >= F(9, 10)
    assert 20+18*eta+72*R <= 21
    assert 420*eta <= r/2 and 84*eta/r <= f/10
    assert 4*f/90 > F(1, 200) and F(4, 90) > F(1, 25)
    assert F(81, 4200) > F(1, 200) and F(9, 20) > F(1, 25)
    assert F(5, 2)*r < R and 3*30258*eta <= f/2
    assert F(1, 2)-f/84 == F(299, 600)
    assert F(299, 600)+F(1, 6) < F(2, 3)
    assert F(8, 15)*F(7, 22) > F(1, 12)
    return [dict(kind='Exact rational uniform-open-collar constants', radius=str(eta),
                 regret_coercivity='1/200', action_coercivity='1/25',
                 Gaussian_canonical_ceiling='299/600', sufficient_actual_cut_ceiling='2/3',
                 explicit_beta_onset_claimed=False)]


def full_action(u):
    terms = []
    for mu, nu in itertools.combinations(range(4), 2):
        w = qmul(qmul(qmul(u[..., mu, :], np.roll(u[..., nu, :], -1, axis=mu)),
                      qinv(np.roll(u[..., mu, :], -1, axis=nu))), qinv(u[..., nu, :]))
        terms.append(float(np.sum(1-w[..., 0])))
    return sum(terms), terms


def full_original_cases():
    rows = []
    for side, beta in ((3, 1.), (3, 10.), (4, 100.)):
        shape = (side,)*4
        a = RNG.normal(size=shape+(4, 3)); a /= np.linalg.norm(a, axis=-1, keepdims=True)
        a *= RNG.random(shape+(4, 1))/math.sqrt(beta)
        u = qexp(a); S, _ = full_action(u); V = side**4
        assert S <= 48*V/beta+1e-10
        g = RNG.normal(size=shape+(4,)); g /= np.linalg.norm(g, axis=-1, keepdims=True)
        transformed = u.copy()
        for mu in range(4):
            transformed[..., mu, :] = qmul(qmul(g, u[..., mu, :]), qinv(np.roll(g, -1, axis=mu)))
        St, _ = full_action(transformed)
        assert abs(S-St) < 1e-9
        radius = beta**-.5; cap = (radius-math.sin(radius)*math.cos(radius))/math.pi
        assert cap >= radius**3/12
        rows.append(dict(side=side, beta=beta, original_links=4*V, original_plaquettes=6*V,
                         cap_action=S, proved_cap_ceiling=48*V/beta,
                         actual_full_gauge_action_error=abs(S-St), exact_Haar_cap=cap,
                         cap_lower=radius**3/12))
    return rows


def thermodynamic_cases():
    group = np.r_[np.eye(4), -np.eye(4)]
    u = np.array(list(itertools.product(group, repeat=4)))
    energies = []
    for mu, nu in itertools.combinations(range(4), 2):
        commutator = qmul(qmul(qmul(u[:, mu], u[:, nu]), qinv(u[:, mu])), qinv(u[:, nu]))
        energies.append(1-commutator[:, 0])
    energies = np.array(energies).T; S = energies.sum(axis=1)
    rows = []
    for beta in (.1, .3, 1., 2., 5.):
        logZ = logsumexp(-beta*S)-math.log(len(S))
        p = np.exp(-beta*S-logsumexp(-beta*S))
        mean = float(p@S); var = float(p@(S*S)-mean*mean)
        means = p@energies
        assert beta*mean <= -logZ+1e-12 and var >= -1e-12
        assert np.max(abs(means-mean/6)) < 1e-12
        rows.append(dict(beta=beta, states=len(S), action_expectation=mean,
                         free_energy=-logZ, concavity_margin=-logZ-beta*mean,
                         orientation_symmetry_error=float(np.max(abs(means-mean/6))),
                         scope='Exact finite Q8 one-site Wilson torus; thermodynamic algebra only'))
    return rows


def add(v, mu, amount=1):
    w = list(v); w[mu] += amount; return tuple(w)


def collar(M, W, T):
    free = {(t, (x, y, 0), mu) for t in range(1, T+1) for x in range(M)
            for y in range(W) for mu in range(3)}
    exterior = set()
    for t in range(1, T+1):
        for v in itertools.product(range(-1, M+1), range(-1, W+1), range(-1, 2)):
            for mu, nu in itertools.combinations(range(3), 2):
                face = [(t, v, mu), (t, add(v, mu), nu), (t, add(v, nu), mu), (t, v, nu)]
                if any(e in free for e in face): exterior.update(e for e in face if e not in free)
    for t, v, mu in free:
        for tt in (t-1, t+1):
            if (tt, v, mu) not in free: exterior.add((tt, v, mu))
    edges = sorted(exterior); graph = defaultdict(list)
    for i, (_, v, mu) in enumerate(edges):
        w = add(v, mu); graph[v].append((w, i, 1)); graph[w].append((v, i, -1))
    root = min(graph); paths = {root: []}; tree = set(); queue = deque([root])
    while queue:
        v = queue.popleft()
        for w, i, sign in graph[v]:
            if w not in paths:
                paths[w] = paths[v]+[(i, sign)]; tree.add(i); queue.append(w)
    assert len(paths) == len(graph)
    cycles = []
    for i, (_, v, mu) in enumerate(edges):
        if i in tree: continue
        w = add(v, mu)
        word = paths[v]+[(i, 1)]+[(j, -s) for j, s in paths[w][::-1]]
        while len(word)>1 and word[0] == (word[-1][0], -word[-1][1]): word = word[1:-1]
        assert len(word) <= len(graph)
        cycles.append(word)
    xyz = np.array(list(graph)); times = [e[0] for e in edges]
    lengths = [max(times)-min(times)]+list(np.max(xyz, axis=0)-np.min(xyz, axis=0))
    A0 = len(graph)*(1+lengths[0])*sum(lengths)
    assert len(cycles) == len(edges)-len(graph)+1
    return edges, paths, cycles, list(map(int, lengths)), int(A0)


def collar_cases():
    rows = []
    for M, W, T in ((2, 1, 1), (3, 1, 2), (3, 2, 2)):
        edges, paths, cycles, lengths, A0 = collar(M, W, T)
        rows.append(dict(M=M, W=W, T=T, actual_exterior_edges=len(edges),
                         collapsed_vertices=len(paths), static_cycle_rank=len(cycles),
                         maximum_reduced_fundamental_cycle=max(map(len, cycles)),
                         unwrapped_box_lengths=lengths, rigorous_filling_ceiling=A0,
                         full_next_buffer_required=True))
    return rows


def filling_cases():
    field = {}
    def U(x, mu):
        key = (tuple(x), mu)
        if key not in field:
            q = RNG.normal(size=4); field[key] = q/np.linalg.norm(q)
        return field[key]
    def transport(steps):
        x = (0, 0, 0, 0); q = ONE.copy()
        for mu in steps: q = qmul(q, U(x, mu)); x = add(x, mu)
        return q, x
    def canonical_path(x): return [mu for mu in range(4) for _ in range(x[mu])]
    rows = []
    for x, mu in (((1, 2, 1, 2), 0), ((2, 1, 2, 2), 1), ((1, 1, 1, 3), 2), ((2, 2, 1, 1), 3)):
        word = canonical_path(x)+[mu]
        initial, endpoint = transport(word)
        final, _ = transport(canonical_path(add(x, mu)))
        exact_loop = qmul(initial, qinv(final))
        product_faces = ONE.copy(); count = 0; sum_chords = 0.
        k = len(word)-1
        while k>0 and word[k-1]>mu:
            nu = word[k-1]; prefix, base = transport(word[:k-1])
            face = qmul(qmul(qmul(U(base, nu), U(add(base, nu), mu)),
                                  qinv(U(add(base, mu), nu))), qinv(U(base, mu)))
            conjugated = qmul(qmul(prefix, face), qinv(prefix))
            product_faces = qmul(product_faces, conjugated)
            sum_chords += float(np.linalg.norm(face-ONE)); count += 1
            word[k-1], word[k] = word[k], word[k-1]; k -= 1
        assert word == canonical_path(add(x, mu))
        error = float(np.linalg.norm(exact_loop-product_faces))
        assert error < 2e-14 and count == sum(x[mu+1:])
        assert np.linalg.norm(exact_loop-ONE) <= sum_chords+2e-14
        rows.append(dict(vertex=x, direction=mu, exact_original_plaquette_occurrences=count,
                         nonabelian_filling_identity_error=error, chord_sum=sum_chords,
                         loop_chord=float(np.linalg.norm(exact_loop-ONE))))
    return rows


def transport_covariance_cases():
    rows = []
    for trial in range(3):
        # Arbitrary endpoint gauge matrices and temporal transporters.
        q = RNG.normal(size=(9, 4)); q /= np.linalg.norm(q, axis=1, keepdims=True)
        Pv, Pw, Ue, gv0, gw0, gvt, gwt, _, _ = q
        based = qmul(qmul(Pv, Ue), qinv(Pw))
        Pvp = qmul(qmul(gv0, Pv), qinv(gvt)); Pwp = qmul(qmul(gw0, Pw), qinv(gwt))
        Uep = qmul(qmul(gvt, Ue), qinv(gwt))
        actual = qmul(qmul(Pvp, Uep), qinv(Pwp))
        expected = qmul(qmul(gv0, based), qinv(gw0))
        error = float(np.linalg.norm(actual-expected)); assert error < 2e-14
        rows.append(dict(trial=trial, full_4D_transport_gauge_covariance_error=error,
                         periodic_temporal_gauge_fixing_assumed=False))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(exact_fixed_neighborhood=exact_constants(), original_full_Wilson_caps=full_original_cases(),
                     exact_finite_thermodynamics=thermodynamic_cases(), actual_collar_geometry=collar_cases(),
                     exact_nonabelian_fillings=filling_cases(), temporal_transport_covariance=transport_covariance_cases())
    result = dict(status='PASS', high_level_checks=sum(map(len, cases.values())),
                  counts={k:len(v) for k,v in cases.items()}, cases=cases,
                  uniform_conditional_good_probability_claimed=False,
                  product_path_and_full_Wilson_laws_identified=False,
                  continuum_mass_gap_proved=False)
    path = Path(__file__).resolve().parents[1]/'tmp/ym-stationary-collar-typicality-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=result['high_level_checks'], path=str(path))))


if __name__ == '__main__':
    main()
