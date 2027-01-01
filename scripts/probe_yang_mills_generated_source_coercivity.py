#!/usr/bin/env python3
"""Original Wilson source contractions and generated-space operator diagnostics.

The finite center-valued cells test algebra only. The continuous theorem
is in SwarmGeneratedSourceCoercivity.txt and is not inferred from cubature.
"""
import itertools
import json
import math
from collections import Counter

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul, qinv
from probe_yang_mills_swarm_physical_sector import cell_data
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection


def original_words(n, times):
    sites = list(itertools.product(range(n), range(n), range(n), range(times)))
    edges = {(x, mu): j for j, (x, mu) in enumerate(itertools.product(sites, range(3)))}
    def shift(x, mu):
        y = list(x); y[mu] = (y[mu] + 1) % (times if mu == 3 else n)
        return tuple(y)
    faces = []
    for x in sites:
        for mu in range(3):
            for nu in range(mu+1, 3):
                word = [(edges[x, mu], 1), (edges[shift(x, mu), nu], 1),
                        (edges[shift(x, nu), mu], -1), (edges[x, nu], -1)]
                faces.append(('spatial', x, mu, nu, word))
        for mu in range(3):
            faces.append(('temporal', x, mu, 3,
                          [(edges[x, mu], 1), (edges[shift(x, 3), mu], -1)]))
    return edges, faces, shift


def inverse(word):
    return [(e, -s) for e, s in reversed(word)]


def orient(word, e):
    j = next(j for j, term in enumerate(word) if term[0] == e)
    if word[j][1] < 0:
        word = inverse(word)
        j = next(j for j, term in enumerate(word) if term[0] == e)
    word = word[j:] + word[:j]
    assert word[0] == (e, 1)
    return word[1:]


def original_parity_checks():
    rows = []
    for n, times in ((4, 4), (5, 4), (4, 6)):
        edges, faces, shift = original_words(n, times)
        x = (0, 0, 0, 0); u = edges[x, 0]; v = edges[shift(x, 3), 0]
        target = next(f for f in faces if f[:4] == ('spatial', x, 0, 1))
        staple = orient(target[4], u)
        touching = [f for f in faces if any(e == u for e, s in f[4])]
        assert len(touching) == 6
        surviving = []
        for f in touching:
            if f is target:
                continue
            word = inverse(staple) + orient(f[4], u)
            for other in faces:
                parity = Counter(e for e, s in word + other[4] if e not in (u, v))
                if all(count % 2 == 0 for count in parity.values()):
                    surviving.append((f[:4], other[:4]))
        assert surviving == [(('temporal', x, 0, 3), target[:4])]
        # The conditional first density derivative has exactly one retained
        # nonconstant interaction. It cancels the self-staple normalizer.
        retained = [f for f in faces if all(e in (u, v) for e, s in f[4])]
        assert len(retained) == 1 and retained[0][:4] == ('temporal', x, 0, 3)
        rows.append(dict(n=n, times=times, variables=len(edges), interactions=len(faces),
                         original_touching_factors=len(touching),
                         nonconstant_parity_survivors=1,
                         survivor='next-time staple paired with original source plaquette',
                         retained_normalizer_terms=len(retained)))
    return rows


def quaternion_contraction_checks():
    rng = np.random.default_rng(20261116151)
    nodes = np.concatenate((np.eye(4), -np.eye(4)))
    triples = list(itertools.product(nodes, repeat=3))
    staples = np.array([qinv(qmul(qmul(a, b), qinv(c))) for a, b, c in triples])
    rows = []
    for trial in range(6):
        u = rng.normal(size=4); u /= np.linalg.norm(u)
        v = rng.normal(size=4); v /= np.linalg.norm(v)
        val = float(np.mean((staples@u)*(staples@v)))
        expected = float(u@v)/4
        assert abs(val-expected) < 2e-15
        # Q8 integrates every participating Haar edge to exact degree2.
        norm = np.mean([(a@b)**2 for a in nodes for b in nodes])
        assert norm == .25
        rows.append(dict(trial=trial, exact_degree2_haar_nodes=8,
                         independent_three_edge_assignments=512,
                         contraction=val, expected=expected, error=abs(val-expected),
                         beta4_source_norm_coefficient=norm/256))
    return rows


def finite_generated_checks():
    indices, spins, loops, score, perms, G = cell_data()
    I = np.eye(256)
    val, U = linalg.eigh(G); U = U[:, val > .5]
    rows = []
    for beta in (.0005, .003, .02, .1, .7):
        mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
        omega = np.sqrt(mass)
        Q = [conditional_projection(indices, mass, (i,)) for i in range(8)]
        P = [I-q for q in Q]; H = sum(P)
        E_A = conditional_projection(indices, mass, (1, 2, 3, 5, 6, 7))
        centered = (loops[:, 0] - mass@loops[:, 0])*omega
        g = E_A@Q[0]@centered
        norm2 = float(g@g); assert norm2 > 0
        quotient = float(g@H@g/norm2)
        assert quotient <= 2 + 2e-11
        assert max(np.linalg.norm(P[i]@g) for i in (1, 2, 3, 5, 6, 7)) < 2e-14
        electric = spins[:, 0]*spins[:, 4]
        target = (electric-mass@electric)*omega
        angle = float(abs(g@target)/math.sqrt(norm2*(target@target)))
        assert angle > .999999999
        vals, vectors = linalg.eigh(U.T@H@U)
        band = (vals >= 1.5) & (vals <= 2.5)
        spectral_weight = float(np.linalg.norm(vectors[:, band].T@(U.T@g))**2/norm2)
        if beta <= .02:
            assert spectral_weight > .999
            # In this separately labeled Z2 cell the exact coefficient tends1,
            # rather than the continuous S3 coefficient1/16.
            assert np.linalg.norm(g/beta**2-target) < 15*beta
        static_gap = float(vals[1])
        assert static_gap >= 2-8*math.tanh(3*beta)-2e-12
        # Actual observation inequality for the two complete slice marginals.
        T = [conditional_projection(indices, mass, tuple(range(4, 8))),
             conditional_projection(indices, mass, tuple(range(4)))]
        Hout = [sum(P[4:]), sum(P[:4])]
        gammas = []
        for h, t in zip(Hout, T):
            ev = linalg.eigvalsh(h)
            gamma = float(ev[ev > 1e-9][0]); gammas.append(gamma)
            assert linalg.eigvalsh(h-gamma*(I-t))[0] > -2e-11
        obs = H - sum(gamma*(I-t) for gamma, t in zip(gammas, T))
        assert linalg.eigvalsh(obs)[0] > -2e-11
        # Explicit invisible vector z=product(allspins), psi=z/rho.
        invisible = spins.prod(axis=1)/omega; invisible /= np.linalg.norm(invisible)
        assert max(np.linalg.norm(q@invisible) for q in Q) < 2e-13
        assert max(np.linalg.norm(t@invisible) for t in T) < 2e-13
        assert np.linalg.norm(H@invisible-8*invisible) < 3e-13
        assert np.linalg.norm(G@invisible-invisible) < 3e-13
        rows.append(dict(beta=beta,
                         scope='Complete center-valued two-time plaquette cell; not continuous SU2',
                         source_norm2=norm2, exact_rayleigh=quotient,
                         electric_correlation=angle, low_cluster_mass=spectral_weight,
                         actual_static_gap=static_gap, observation_lower=sum(gammas),
                         observation_residual_min=float(linalg.eigvalsh(obs)[0]),
                         invisible_energy=8))
    # At zero coupling the source span is exactly1 and the two plaquettes.
    mass = np.ones(256)/256; omega = np.sqrt(mass)
    Q = [conditional_projection(indices, mass, (i,)) for i in range(8)]
    H = 8*I-sum(Q)
    sources = np.column_stack((omega, loops[:, 0]*omega, loops[:, 1]*omega))
    assert np.max(abs(sources.T@H@sources-np.diag((0, 4, 4)))) < 2e-14
    assert max(np.linalg.norm((I-sources@sources.T)@q@sources) for q in Q) < 2e-14
    rows.append(dict(beta=0., scope='Same finite cell, exact Haar operator algebra',
                     initial_and_generated_dimension=3, restricted_gap=4,
                     static_gap=float(linalg.eigvalsh(U.T@H@U)[1])))
    return rows


def projector_angle_checks():
    rows = []
    rng = np.random.default_rng(20261116152)
    for beta in (.001, .1, 1., 3.):
        logf = rng.uniform(-6*beta, 6*beta, size=63)
        weights = rng.random(63); weights /= weights.sum()
        f = np.exp(logf-logf.max())
        affinity2 = float((weights@np.sqrt(f))**2/(weights@f))
        sine = math.sqrt(max(0., 1-affinity2))
        assert sine <= math.tanh(3*beta)+2e-14
        # The extremal two-point reference weights saturate the bound.
        a, b = math.exp(-3*beta), math.exp(3*beta)
        wa = b/(a+b); wb = a/(a+b)
        sharp = 1-(wa*a+wb*b)**2/(wa*a*a+wb*b*b)
        assert abs(sharp-math.tanh(3*beta)**2) < 2e-14
        rows.append(dict(beta=beta, random_sine=sine, bound=math.tanh(3*beta),
                         sharp_two_point_squared_error=abs(sharp-math.tanh(3*beta)**2)))
    return rows


def main():
    with threadpool_limits(limits=1):
        out = dict(status='PASS', date='2026-11-16',
                   scope='Original word/Haar contractions plus separately labeled finite-cell operator diagnostics',
                   original_parity=original_parity_checks(),
                   quaternion_contractions=quaternion_contraction_checks(),
                   finite_generated=finite_generated_checks(),
                   projector_angles=projector_angle_checks())
    groups = ('original_parity', 'quaternion_contractions', 'finite_generated', 'projector_angles')
    out['high_level_cases'] = sum(len(out[key]) for key in groups)
    target = ROOT/'tmp/ym-generated-source-coercivity-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status=out['status'], cases=out['high_level_cases'], diagnostic=str(target))))


if __name__ == '__main__':
    main()
