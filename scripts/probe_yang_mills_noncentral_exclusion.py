#!/usr/bin/env python3
"""Exact stationary families and orientation-partition diagnostics.

No eigenstate, global spectral gap, or continuum mass is computed.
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
from probe_yang_mills_stable_flux_holonomy import full_field

ROOT = Path(__file__).resolve().parents[1]
PLANES = list(itertools.combinations(range(4), 2))


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def orientations():
    base = [np.eye(3)]
    for axis in np.eye(3):
        for sign in (-1, 1):
            base.append(np.outer(axis, axis)+sign*cross(axis))
    return np.array(base+[-o for o in base])


ORIENTATIONS = orientations()
K_LINEAR = np.array([[-np.trace((-q[0]*np.eye(3)-cross(q[1:]))@o)
                       for q in np.eye(4)] for o in ORIENTATIONS])
assert np.max(np.abs(ORIENTATIONS@ORIENTATIONS.transpose(0, 2, 1)-np.eye(3))) == 0
assert np.max(np.abs(K_LINEAR[:7].T@K_LINEAR[:7]-np.diag([15, 8, 8, 8]))) == 0


def patch(sides, j, base=(0, 0, 0, 0)):
    length = math.ceil(j**.25)
    while length**4 < j:
        length += 1
    assert min(sides) >= length
    sites, edges, faces, _ = lattice(sides)
    index = {x: i for i, x in enumerate(sites)}
    bases = [tuple((base[mu]+off[mu]) % sides[mu] for mu in range(4))
             for off in itertools.islice(itertools.product(range(length), repeat=4), j)]
    pairs = [(edges[x, 0], edges[x, 1]) for x in bases]
    selected = np.array(pairs).ravel()
    assert len(set(selected)) == 2*j
    counts = np.sum(np.isin(faces, selected), axis=1)
    assert int(counts.sum()) == 12*j and counts.max() <= 4
    sources, targets = [], []
    for (x, mu), _ in edges.items():
        y = list(x)
        y[mu] = (y[mu]+1) % sides[mu]
        sources.append(index[x])
        targets.append(index[tuple(y)])
    return dict(sides=sides, j=j, sites=sites, edges=edges, faces=faces,
                bases=bases, pairs=pairs, selected=selected, counts=counts,
                pair_faces=[6*index[x] for x in bases],
                sources=np.array(sources), targets=np.array(targets))


def mean_data(g, field):
    hol, face_grad, force = gradients(field, g['faces'])
    means = np.zeros(len(field))
    np.add.at(means, g['faces'].ravel(), np.repeat(hol[:, 0], 4))
    value = float(means[g['selected']].mean())
    direct = float(g['counts']@hol[:, 0]/(2*g['j']))
    assert abs(value-direct) < 2e-13
    derivative = np.zeros((len(field), 3))
    terms = -face_grad*g['counts'][:, None, None]/(2*g['j'])
    np.add.at(derivative, g['faces'].ravel(), terms.reshape(-1, 3))
    norm2 = float(np.sum(derivative*derivative))
    assert norm2 <= 288/g['j']+1e-12
    return hol, force, means, value, derivative


def stationary_field(g, theta):
    field = np.zeros((len(g['edges']), 4))
    for (x, mu), e in g['edges'].items():
        sign = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
        angle = .5*sum(theta[PLANES.index((mu, nu))]*(-1)**(x[mu]+x[nu])
                       for nu in range(mu+1, 4))
        field[e] = sign*qexp(np.array([0., 0., angle]))
    return field


def stationary_checks():
    rng = np.random.default_rng(2026111577)
    rows = []
    for sides, j in [((4, 4, 4, 4), 128), ((6, 6, 6, 6), 256), ((4, 6, 4, 6), 128)]:
        g = patch(sides, j)
        cases = [np.zeros(6), np.array([.125, 0, 0, 0, 0, 0]),
                 np.array([.4, 0, 0, 0, 0, 0]), np.full(6, math.pi/2),
                 rng.uniform(-2., 2., 6)]
        for theta in cases:
            field = stationary_field(g, theta)
            hol, force, means, value, _ = mean_data(g, field)
            expected = []
            for x in g['sites']:
                for idx, (mu, nu) in enumerate(PLANES):
                    sign = (-1)**(x[mu]+x[nu])
                    expected.append([sign*math.cos(theta[idx]), 0., 0., math.sin(theta[idx])])
            error = float(np.max(np.abs(hol-np.array(expected))))
            max_force = float(np.linalg.norm(force, axis=1).max())
            max_diagonal = float(np.max(np.abs(means)))
            assert error < 3e-14 and max_force < 3e-14 and max_diagonal < 3e-14
            action = float(np.sum(1-hol[:, 0]))
            assert abs(action-6*len(g['sites'])) < 2e-11
            center_distance = float(np.sqrt(2-2*np.abs(hol[:, 0])).max())
            if np.all(theta == math.pi/2):
                assert center_distance > 1.4
            gauges = qexp(rng.normal(size=(len(g['sites']), 3)))
            gauged = qmul(qmul(gauges[g['sources']], field), qinv(gauges[g['targets']]))
            _, gf, gs, gv, _ = mean_data(g, gauged)
            assert abs(gv-value) < 2e-13
            assert np.linalg.norm(gf, axis=1).max() < 3e-13
            assert np.max(np.abs(gs)) < 3e-13
            rows.append(dict(sides=sides, pairs=j, theta=theta.tolist(),
                             exact_holonomy_error=error, maximum_force=max_force,
                             maximum_diagonal_staple=max_diagonal, mean_coefficient=value,
                             maximum_distance_from_nearest_center=center_distance,
                             action=action, gauge_mean_error=abs(gv-value)))
    # A named stationary local-minimum family remains outside the theorem.
    _, _, _, stable = full_field(math.pi/8)
    g = patch((4, 4, 4, 4), 128)
    _, force, _, stable_mean, _ = mean_data(g, stable)
    assert np.linalg.norm(force, axis=1).max() < 2e-13
    assert stable_mean > 1/8
    return dict(cases=rows, remaining_stable_flux_mean=stable_mean,
                remaining_stable_flux_inside_controlled_region=False)


def orientation_checks():
    rng = np.random.default_rng(2026111578)
    g = patch((4, 4, 4, 4), 128)
    rows = []
    for trial in range(8):
        field = qexp(rng.normal(size=(len(g['edges']), 3)))
        hol, _, sums, mean, grad_mean = mean_data(g, field)
        tangent = rng.normal(size=(len(field), 3))
        tangent /= np.linalg.norm(tangent)
        derivative_jet = word_jet(field, g['faces'], tangent)[1][:, 0]
        assert abs(g['counts']@derivative_jet/(2*g['j'])-np.sum(grad_mean*tangent)) < 2e-13
        for idx in (0, 31, 97):
            e, f = g['pairs'][idx]
            p = g['pair_faces'][idx]
            h = hol[p]
            m = -h[0]*np.eye(3)-cross(h[1:])
            kval = K_LINEAR@h
            assert np.max(np.abs(kval+np.trace(m@ORIENTATIONS, axis1=1, axis2=2))) < 2e-14
            positive = np.maximum(kval, 0.)
            q = float(positive@positive)
            assert abs(q-(8+7*h[0]**2)) < 2e-13
            eta = positive/math.sqrt(q)
            gain = float(np.sum(eta*eta*kval))
            assert gain >= 1-1e-13
            selected_face = g['faces'][p:p+1]
            jac = np.zeros((4, 12))
            for slot, link in enumerate(selected_face[0]):
                for axis in range(3):
                    v = np.zeros((len(field), 3))
                    v[link, axis] = 1
                    jac[:, 3*slot+axis] = word_jet(field, selected_face, v)[1][0]
            jac_error = float(np.max(np.abs(jac@jac.T-4*(np.eye(4)-np.outer(h, h)))))
            assert jac_error < 2e-13
            dg = (kval > 0)[:, None]*K_LINEAR
            dq = 2*positive@dg
            deta = dg/math.sqrt(q)-positive[:, None]*dq[None, :]/(2*q**1.5)
            partition_energy = float(np.sum((deta@jac)**2))
            exact_energy = ((124-28*h[0]**2)/q
                            -196*h[0]**2*(1-h[0]**2)/q**2)
            assert abs(partition_energy-exact_energy) < 2e-12
            assert partition_energy <= 31/2+1e-12
            assert np.linalg.norm(eta@(deta@jac)) < 2e-13
            touching = g['faces'][np.any(np.isin(g['faces'], [e, f]), axis=1)]
            error = 0.
            for orient, k in zip(ORIENTATIONS, kval):
                trace = 0.
                for axis in range(3):
                    v = np.zeros((len(field), 3))
                    v[e, axis] = 1/math.sqrt(2)
                    v[f] = orient[:, axis]/math.sqrt(2)
                    trace -= float(np.sum(word_jet(field, touching, v)[2][:, 0]))
                error = max(error, abs(trace-(1.5*(sums[e]+sums[f])-k)))
            assert error < 3e-12
            rows.append(dict(trial=trial, pair=idx, weighted_negative_trace_gain=gain,
                             orientation_partition_cost=partition_energy,
                             independent_trace_jet_error=error,
                             holonomy_gradient_covariance_error=jac_error,
                             mean_coefficient=mean,
                             mean_gradient_norm_squared=float(np.sum(grad_mean*grad_mean))))
    return rows


def constants():
    assert Fraction(5, 8)-Fraction(42, 128)-Fraction(31, 256) == Fraction(45, 256)
    assert Fraction(288*5*256, 16384*45) == Fraction(1, 2)
    assert Fraction(1, 8)-Fraction(1, 32) == Fraction(3, 32)
    assert Fraction(1, 3)-Fraction(8, 128)-Fraction(31, 6*128) == Fraction(59, 256)
    rows = []
    for j in (128, 256, 512):
        for beta in (128, 4096, 65536, 1048576):
            n = math.isqrt(45*j*j*beta)//4096
            assert 4096**2*n*n <= 45*j*j*beta < 4096**2*(n+1)**2
            tail = Fraction(1, 2**n)
            cost = 36*beta*beta*tail
            rows.append(dict(pairs=j, beta=beta, exponent=n, response_cost_exact=str(cost)))
            if j == 128 and beta == 65536:
                assert n == 53 and cost == Fraction(9, 2**19)
            if j == 128 and beta == 1048576:
                assert n == 214 and cost == Fraction(9, 2**172)
    growing = []
    for beta in (256, 4096, 65536):
        j = 1024*math.isqrt(beta)
        assert j*j == 1024**2*beta
        n = math.isqrt(45*j*j*beta)//4096
        assert n >= (3*beta)//2
        length = math.ceil(j**.25)
        while length**4 < j:
            length += 1
        growing.append(dict(beta=beta, required_pairs=j, exponent=n,
                            sufficient_box_side=length,
                            changes_patch_event=True, physical_rate_verified=False))
    return dict(fixed_patch_cases=rows, growing_patch_arithmetic=growing)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  global_auxiliary_gap_proved=False, auxiliary_window_extended=False,
                  lean_verified=False, eigenstate_sampled=False,
                  stationary=stationary_checks(), orientations=orientation_checks(),
                  exact_constants=constants())
    path = ROOT/'tmp/ym-noncentral-exclusion-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(path),
                          stationary_cases=len(result['stationary']['cases']),
                          orientation_cases=len(result['orientations']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
