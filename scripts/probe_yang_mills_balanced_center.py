#!/usr/bin/env python3
"""Check fixed-radius balanced-center coercivity inputs and cutoff algebra.

No low eigenstate, global spectral gap, or physical mass is computed.
The analytic argument is in BalancedCenterLowStateControl.txt.
"""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]
PLANES = list(itertools.combinations(range(4), 2))


def geometry(sides, base):
    sites, edges, faces, _ = lattice(sides)
    index = {x: i for i, x in enumerate(sites)}
    bases = []
    for u, v, w in itertools.product(range(2), range(4), range(4)):
        y = list(base)
        for mu, offset in ((0, u), (2, v), (3, w)):
            y[mu] = (y[mu]+offset) % sides[mu]
        bases.append(tuple(y))
    assert len(set(bases)) == 32
    pairs = [(edges[x, 0], edges[x, 1]) for x in bases]
    selected = np.array(pairs).ravel()
    assert len(set(selected)) == 64
    pair_faces = [6*index[x] for x in bases]
    protected = np.flatnonzero(np.any(np.isin(faces, selected), axis=1))
    patch_links = np.unique(faces[protected])
    incident = [np.flatnonzero(np.any(faces == e, axis=1)) for e in selected]
    assert all(len(p) == 6 for p in incident)
    assert set(np.concatenate(incident)) == set(protected)
    sources, targets = [], []
    for (x, mu), _ in edges.items():
        y = list(x)
        y[mu] = (y[mu]+1) % sides[mu]
        sources.append(index[x])
        targets.append(index[tuple(y)])
    # A small exact Gram check uses just the selected-link coordinates.
    frame = np.zeros((96, 192))
    for j in range(32):
        for a in range(3):
            frame[3*j+a, 6*j+a] = 1/math.sqrt(2)
            frame[3*j+a, 6*j+3+a] = 1/math.sqrt(2)
    assert np.max(np.abs(frame@frame.T-np.eye(96))) < 3e-16
    return dict(sides=sides, base=base, sites=sites, edges=edges, faces=faces,
                bases=bases, pairs=pairs, pair_faces=pair_faces,
                selected=selected, protected=protected, patch_links=patch_links,
                sources=np.array(sources), targets=np.array(targets))


def center_field(g, flips):
    field = np.zeros((len(g['edges']), 4))
    for (x, mu), e in g['edges'].items():
        power = x[mu]*sum(x[nu] for nu in range(4) if nu != mu)
        power += sum(flips[PLANES.index((mu, nu))]*x[nu] for nu in range(mu+1, 4))
        field[e, 0] = (-1)**power
    return field


def gauge_copy(g, field, gauges):
    return qmul(qmul(gauges[g['sources']], field), qinv(gauges[g['targets']]))


def local_data(g, field, signs):
    hol, _, _ = gradients(field, g['faces'])
    target = np.zeros_like(hol[g['protected']])
    target[:, 0] = signs[g['protected']]
    radius = float(np.linalg.norm(hol[g['protected']]-target, axis=1).max())
    real_sums = np.zeros(len(field))
    np.add.at(real_sums, g['faces'].ravel(), np.repeat(hol[:, 0], 4))
    curvature = np.array([(real_sums[e]+real_sums[f])/2-signs[p]*hol[p, 0]
                          for (e, f), p in zip(g['pairs'], g['pair_faces'])])
    return hol, radius, real_sums, curvature


def nonlinear_checks():
    rng = np.random.default_rng(2026111574)
    rows = []
    cases = [((4, 4, 4, 4), (1, 0, 0, 0)),
             ((6, 6, 6, 6), (5, 2, 4, 3)),
             ((4, 6, 4, 6), (3, 5, 1, 4))]
    for sides, base in cases:
        g = geometry(sides, base)
        for pattern in range(3):
            flips = np.zeros(6, dtype=int) if pattern == 0 else (
                np.ones(6, dtype=int) if pattern == 1 else rng.integers(0, 2, 6))
            center = center_field(g, flips)
            hol0, _, force0 = gradients(center, g['faces'])
            signs = hol0[:, 0]
            assert np.max(np.abs(force0)) == 0
            sums = np.zeros(len(center))
            np.add.at(sums, g['faces'].ravel(), np.repeat(signs, 4))
            assert np.max(np.abs(sums)) == 0
            for amplitude in (0., .005, .03, .055):
                tangent = rng.normal(size=(len(center), 3))
                tangent /= np.linalg.norm(tangent, axis=1)[:, None]
                tangent *= amplitude*rng.uniform(.1, 1., size=(len(center), 1))
                field = qmul(qexp(tangent), center)
                # Unprotected links are arbitrary; no whole-lattice tube.
                outside = np.setdiff1d(np.arange(len(field)), g['patch_links'])
                field[outside] = qexp(rng.normal(size=(len(outside), 3)))
                hol, radius, sums, curvatures = local_data(g, field, signs)
                assert radius <= 4*amplitude+3e-14
                assert radius < .25
                assert np.max(np.abs(sums[g['selected']])) <= 3*radius**2+2e-13
                assert np.max(curvatures) <= -1+3.5*radius**2+2e-13
                trace = float(3*curvatures.sum())
                assert trace <= -96+336*radius**2+2e-11
                assert -trace-24 >= 51-2e-11
                max_jet_error = 0.
                for (e, f), p, predicted in zip(g['pairs'], g['pair_faces'], curvatures):
                    touching = g['faces'][np.any(np.isin(g['faces'], [e, f]), axis=1)]
                    assert len(touching) == 11
                    for axis in range(3):
                        h = np.zeros((len(field), 3))
                        h[e, axis] = 1/math.sqrt(2)
                        h[f, axis] = signs[p]/math.sqrt(2)
                        jet = word_jet(field, touching, h)
                        actual = -float(np.sum(jet[2][:, 0]))
                        max_jet_error = max(max_jet_error, abs(actual-predicted))
                assert max_jet_error < 2e-12
                gauges = qexp(rng.normal(size=(len(g['sites']), 3)))
                gauged = gauge_copy(g, field, gauges)
                _, radius2, _, curvature2 = local_data(g, gauged, signs)
                gauge_error = max(abs(radius-radius2), float(np.max(np.abs(curvatures-curvature2))))
                assert gauge_error < 2e-12
                # Independently differentiate selected directions after a
                # noncentral gauge transformation, using the same color basis.
                for j in (0, 9, 21, 31):
                    e, f = g['pairs'][j]
                    touching = g['faces'][np.any(np.isin(g['faces'], [e, f]), axis=1)]
                    for axis in range(3):
                        h = np.zeros((len(field), 3))
                        h[e, axis] = 1/math.sqrt(2)
                        h[f, axis] = signs[g['pair_faces'][j]]/math.sqrt(2)
                        actual = -float(np.sum(word_jet(gauged, touching, h)[2][:, 0]))
                        assert abs(actual-curvature2[j]) < 2e-12
                h = rng.normal(size=(len(field), 3))
                h /= np.linalg.norm(h)
                global_hess = -float(np.sum(word_jet(field, g['faces'], h)[2][:, 0]))
                assert global_hess >= -24-1e-12
                rows.append(dict(sides=sides, base=base, pattern_flips=flips.tolist(),
                                 amplitude=amplitude, protected_faces=len(g['protected']),
                                 protected_links=len(g['patch_links']), unrestricted_links=len(outside),
                                 radius=radius, negative_frame_trace=trace,
                                 local_beta_coefficient=-trace-24,
                                 maximum_independent_jet_error=max_jet_error,
                                 gauge_invariance_error=gauge_error))
    return rows


def matrix_cutoff_checks():
    rng = np.random.default_rng(2026111575)
    rows = []
    n, configs, catalog = 20, 7, 9
    # Complete graph minus a matching: exactly18 neighbors per vertex.
    adjacency = np.ones((n, n), dtype=bool)
    np.fill_diagonal(adjacency, False)
    for e in range(0, n, 2):
        adjacency[e, e+1] = adjacency[e+1, e] = False
    assert np.all(adjacency.sum(axis=1) == 18)
    for trial in range(12):
        matrices = np.zeros((configs, n, n, 3, 3))
        for e, f in itertools.combinations(range(n), 2):
            if not adjacency[e, f]:
                continue
            block = rng.normal(size=(configs, 3, 3))
            block /= np.linalg.norm(block, ord=2, axis=(1, 2))[:, None, None]
            matrices[:, e, f] = block
            matrices[:, f, e] = block.transpose(0, 2, 1)
        omega = rng.normal(size=(configs, n, 3))
        weights = rng.uniform(.1, 1., configs)
        weights /= weights.sum()
        omega /= math.sqrt(float(np.einsum('c,cei,cei', weights, omega, omega)))
        norms = np.sum(omega*omega, axis=2)
        chi = rng.uniform(0., 1., (configs, catalog))
        component_integrals = np.einsum('c,cp,ce->ep', weights, chi*chi, norms)
        assignment = np.argmax(component_integrals, axis=1)
        m_chi = float(np.max(component_integrals, axis=1).sum())
        h = chi[:, assignment]
        pairings = np.einsum('cei,cefij,cfj->cef', omega, matrices, omega)
        direct = float(np.einsum('c,cef,ce,cf->', weights, pairings, h, h)
                       -np.einsum('c,cef,cf->', weights, pairings, h*h))
        identity = -.5*float(np.einsum('c,cef,cef', weights, pairings,
                                      (h[:, :, None]-h[:, None, :])**2))
        assert abs(direct-identity) < 2e-13
        assert abs(identity) <= 18*m_chi+1e-12
        # The larger pointwise maximum is explicitly NOT what is bounded.
        adaptive = float(np.einsum('c,c,ce->', weights, np.max(chi*chi, axis=1), norms))
        assert adaptive >= m_chi-1e-13
        assert adaptive > m_chi+1e-3
        rows.append(dict(trial=trial, matrix_identity_error=abs(direct-identity),
                         absolute_matrix_error=abs(identity), paid_bound=18*m_chi,
                         fixed_assignment_supremum=m_chi,
                         different_configurationwise_maximum=adaptive))
    return rows


def exact_constants():
    r = Fraction(1, 4)
    j = 32
    assert -3*j+Fraction(21, 2)*j*r*r == -75
    local = -24+3*j-Fraction(21, 2)*j*r*r
    assert local == 51 and local-18 == 33
    assert Fraction(2, 1)**2/(Fraction(1, 8)-Fraction(1, 16))**2 == 1024
    # h^2=8/(33beta), so each iteration costs exactly1/2.
    assert Fraction(4, 33)/Fraction(8, 33) == Fraction(1, 2)
    assert Fraction(1, 8)**2/Fraction(8, 33) == Fraction(33, 512)
    rows = []
    for beta in (1, 16, 64, 256, 4096, 16384, 32768, 65536, 1048576):
        n = math.isqrt((33*beta)//512)
        assert 512*n*n <= 33*beta < 512*(n+1)**2
        tail = Fraction(1, 2**n)
        response = 36*beta*beta*tail
        cutoff = (1024+18*beta)*tail
        rows.append(dict(beta=beta, iterations=n, tail_exact=str(tail),
                         response_cost_exact=str(response),
                         response_cost_log=math.log(36)+2*math.log(beta)-n*math.log(2),
                         cutoff_cost_exact=str(cutoff)))
        if beta == 65536:
            assert n == 64 and response == Fraction(9, 2**30)
        if beta == 1048576:
            assert n == 259 and response == Fraction(9, 2**217)
            assert response < Fraction(1, 2**213)
    return dict(local_beta_coefficient=51, matrix_cost=18, retained_margin=33,
                outer_radius='1/4', inner_radius='1/8', cutoff_squared_gradient=1024,
                exact_iteration_and_cost_cases=rows)


def response_family_checks():
    rng = np.random.default_rng(2026111576)
    g = geometry((4, 4, 4, 4), (1, 0, 0, 0))
    center = center_field(g, np.zeros(6, dtype=int))
    signs = gradients(center, g['faces'])[0][:, 0]
    e, f = g['edges'][(0, 1, 0, 0), 0], g['edges'][(1, 0, 0, 3), 1]
    assert not np.any(np.any(g['faces'] == e, axis=1) & np.any(g['faces'] == f, axis=1))
    rows = []
    for beta in (16, 64, 256, 4096, 65536, 1048576):
        t = beta**(-.75)
        field = center.copy()
        field[[e, f]] = qmul(field[[e, f]], qexp(np.array([0., 0., -t])))
        _, radius, _, curvature = local_data(g, field, signs)
        force = gradients(field, g['faces'])[2]
        maximum_force = float(np.linalg.norm(force, axis=1).max())
        assert radius <= t+1e-14 and radius <= .125+1e-14
        assert maximum_force <= 2*t+1e-14
        gauges = qexp(rng.normal(size=(len(g['sites']), 3)))
        _, gauged_radius, _, _ = local_data(g, gauge_copy(g, field, gauges), signs)
        assert abs(radius-gauged_radius) < 2e-14
        response = beta*math.sin(t)/4
        assert response >= beta**.25/8
        assert -3*float(curvature.sum())-24 >= 51
        rows.append(dict(beta=beta, t=t, invariant_patch_radius=radius,
                         gauge_copy_radius=gauged_radius, maximum_force=maximum_force,
                         known_exact_pointwise_response=response,
                         low_state_tail_exponent=math.isqrt((33*beta)//512)))
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  global_auxiliary_gap_proved=False, auxiliary_window_extended=False,
                  lean_verified=False, eigenstate_sampled=False,
                  exact=exact_constants(), nonlinear_cases=nonlinear_checks(),
                  matrix_cutoff_cases=matrix_cutoff_checks(),
                  actual_response_family=response_family_checks())
    path = ROOT/'tmp/ym-balanced-center-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(path),
                          nonlinear_cases=len(result['nonlinear_cases']),
                          matrix_cutoff_cases=len(result['matrix_cutoff_cases']),
                          response_family_cases=len(result['actual_response_family']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
