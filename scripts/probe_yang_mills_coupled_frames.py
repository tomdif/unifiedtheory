#!/usr/bin/env python3
"""Stress-test coupled SU2 frame stability on finite transport arrays.

No lattice law is sampled. Numerical fixed points do not certify global
minima; the tested sufficient conditions are positive row alignment and a
score no larger than that of the constant frame. The analytic proof is in
external/yang_mills/README.md.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEPENDENCY = ROOT/'scripts/probe_yang_mills_noncommuting_axis.py'
SPEC = importlib.util.spec_from_file_location('noncommuting_axis', DEPENDENCY)
Q = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(Q)
ONE, mul, inv = Q.ONE, Q.mul, Q.inverse
RNG = np.random.default_rng(20261113)


def rotations(shape, scale):
    v = RNG.normal(size=shape+(3,))
    v /= np.linalg.norm(v, axis=-1, keepdims=True)
    angle = RNG.uniform(-scale, scale, size=shape+(1,))
    return np.concatenate([np.cos(angle), np.sin(angle)*v], axis=-1)


def framed(t, h):
    return mul(mul(h[:, None, None, :], t), inv(h[None, :, None, :]))


def score(t, h):
    return float(np.mean(1-framed(t, h)[..., 0]))


def row_mean(t, h):
    return .5*np.mean(mul(h[None, :, None, :], inv(t))+
                      mul(h[None, :, None, :], t.swapaxes(0, 1)), axis=(1, 2))


def solve(t):
    h = np.tile(ONE, (len(t), 1))
    initial_score = score(t, h)
    for iteration in range(10000):
        # Sequential exact coordinate minimizations include the self term.
        # A simultaneous iteration can oscillate on very small arrays.
        old = h.copy()
        for x in range(len(t)):
            m = .5*np.mean(mul(h[:, None, :], inv(t[x]))+
                          mul(h[:, None, :], t[:, x]), axis=(0, 1))
            h[x] = m/np.linalg.norm(m)
        center = h.mean(axis=0)
        center /= np.linalg.norm(center)
        h = mul(inv(center), h)
        if np.max(np.linalg.norm(h-old, axis=-1)) < 3e-14:
            break
    else:
        raise AssertionError('row iteration failed to converge')
    m = row_mean(t, h)
    residual = float(np.max(np.linalg.norm(h-m/np.linalg.norm(m, axis=-1, keepdims=True), axis=-1)))
    assert residual < 2e-12
    assert score(t, h) <= initial_score+2e-13
    return h, residual, iteration+1


def one_case(n, tags, scale, mode):
    base = rotations((n, n, tags), .055)
    if mode == 'exact_symmetric':
        for x in range(n):
            for y in range(x):
                base[x, y] = base[y, x]
    base[np.arange(n), np.arange(n)] = ONE
    if mode == 'recentered':
        base_frame, _, _ = solve(base)
        base = framed(base, base_frame)
    constant = np.tile(ONE, (n, 1))
    lam = row_mean(base, constant)[:, 0]
    baseline_row_residual = float(np.max(np.linalg.norm(row_mean(base, constant)-lam[:, None]*ONE, axis=-1)))
    assert baseline_row_residual < 2e-12
    delta = float(np.max(np.linalg.norm(base-ONE, axis=-1)))
    assert delta <= 1/8
    assert np.all(lam >= 1-delta**2/2-2e-13)

    t = mul(base, rotations((n, n, tags), scale))
    t[np.arange(n), np.arange(n)] = ONE
    h, residual, iterations = solve(t)
    dsq = np.sum((t-base)**2, axis=-1)
    erow = .5*(dsq.mean(axis=(1, 2))+dsq.mean(axis=(0, 2)))
    energy = float(dsq.mean())
    np.testing.assert_allclose(erow.mean(), energy, atol=2e-15)

    coercivity_checks = 0
    worst_expansion_error = 0.
    # Near-constant, dispersed, and optimizer frames, all noncommutative.
    trials = [h]+[rotations((n,), a) for a in [.001, .03, .2, 1., 3.1] for _ in range(6)]
    for v in trials:
        s = v.mean(axis=0)
        r = np.linalg.norm(s)
        u = s/r if r > 1e-14 else ONE
        d = v-u
        variance = max(0., 1-r**2)
        exact = float(np.mean(lam*np.sum(d*d, axis=-1))-
                      np.mean(np.sum(mul(d[:, None, None, :], base)*d[None, :, None, :], axis=-1)))
        gain = score(base, v)-score(base, constant)
        worst_expansion_error = max(worst_expansion_error, abs(exact-gain))
        np.testing.assert_allclose(exact, gain, atol=3e-13)
        assert gain >= (1-2*delta-delta**2)*variance-3e-13
        assert gain >= .5*variance-3e-13
        # Test the pairwise, baseline-subtracted perturbation inequality.
        pert = ((1-framed(t, v)[..., 0])-(1-framed(base, v)[..., 0])-
                ((1-t[..., 0])-(1-base[..., 0])))
        rhs = np.sqrt(dsq)*np.linalg.norm(v[:, None, :]-v[None, :, :], axis=-1)[..., None]
        assert np.all(np.abs(pert) <= rhs+3e-13)
        coercivity_checks += 1

    s = h.mean(axis=0)
    r = float(np.linalg.norm(s))
    variance = max(0., 1-r*r)
    assert variance <= 8*energy+3e-13
    eta2 = np.sum((h-s/r)**2, axis=-1)
    assert eta2.mean() <= 16*energy+3e-13
    if energy <= 1/32:
        assert r >= .75
        radial = r+lam-1
        assert np.all(radial >= .5)
        remainder = row_mean(t, h)-radial[:, None]*ONE
        upper = delta*np.mean(np.sqrt(eta2))+np.sqrt(erow)
        assert np.all(np.linalg.norm(remainder, axis=-1) <= upper+3e-13)
        assert np.all(eta2 <= 8*energy+32*erow+3e-12)
    weights = [np.ones(n)/n, RNG.dirichlet(np.ones(n)), np.eye(n)[0]]
    if n > 1:
        weights.append((np.eye(n)[0]+np.eye(n)[-1])/2)
    ratios = []
    for w in weights:
        d = max(0., 1-float(np.linalg.norm(w@h))**2)
        ew = float(w@erow)
        assert d <= 32*(energy+ew)+3e-12
        if energy+ew > 1e-25:
            ratios.append(d/(energy+ew))

    # Independent source/target frames and connectors: verify the exact
    # noncommutative ribbon identity and both score changes of variables.
    a, b, p = [rotations((n,), 3.) for _ in range(3)]
    raw_a, raw_b = [rotations((n, n, tags), 2.) for _ in range(2)]
    ref = mul(b, inv(p))
    coupled = framed(raw_a, ref)
    target = framed(raw_b, b)
    connector = mul(mul(a, p), inv(b))
    np.testing.assert_allclose(framed(coupled, connector), framed(raw_a, a), atol=3e-14)
    ribbon = mul(mul(mul(raw_a, p[None, :, None, :]), inv(raw_b)), inv(p[:, None, None, :]))
    np.testing.assert_allclose(np.linalg.norm(coupled-target, axis=-1),
                               np.linalg.norm(ribbon-ONE, axis=-1), atol=3e-14)
    return dict(sites=n, tags=tags, baseline=mode, perturbation_scale=scale,
                max_baseline_chord=delta, baseline_row_residual=baseline_row_residual,
                optimizer_row_residual=residual, iterations=iterations,
                ribbon_square_average=energy, uniform_frame_variance=variance,
                max_weighted_dispersion_ratio=max(ratios, default=0.),
                small_energy_case=energy <= 1/32,
                coercivity_checks=coercivity_checks,
                max_expansion_error=worst_expansion_error,
                numerical_global_optimality_certified=False)


def main():
    cases = [one_case(n, tags, scale, mode) for n, tags in [(1, 1), (2, 3), (5, 1), (11, 4)]
             for scale in [0., 1e-5, .01, .12, .9]
             for mode in ['exact_symmetric', 'recentered']]
    deps = [DEPENDENCY, ROOT/'scripts/probe_yang_mills_axis_frame.py']
    report = dict(schema_version=1, status='coupled_frame_checks_passed', seed=20261113,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependency_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                     for p in deps},
                  analytic_statement='If K has diagonal 1, chord(K)<=1/8, and constant-frame positive row alignment, while h has positive T-row alignment and score_T(h)<=score_T(1), then D_w(h)<=32*(E+E_w). Here E=average_(x,y,k) distance(T_xyk,K_xyk)^2, E_w=sum_x w_x Erow_x, and Erow includes incoming and outgoing transports equally. The constant is independent of site and tag counts and of normalized nonnegative weights.',
                  scope='Finite noncommuting transport arrays; full theorem not yet Lean checked. Tests check explicit sufficient conditions, not numerical global optimality. Exact symmetric baselines have exact constant stationarity algebraically; recentered baselines are stationary to recorded floating-point residuals.',
                  actual_patch_bridge='For source h_s, target h_t and connector p, set a_x=h_t(x)*p_x^-1, T=via(a,U), K=via(h_t,W). Then h_s*p*h_t^-1 minimizes the T score and constant 1 minimizes the K score when the two original frames minimize their scores. distance(T_xyk,K_xyk)=chord(A_xyk*p_y*B_xyk^-1*p_x^-1).',
                  full_coupled_stability_lean_verified=False,
                  uniform_actual_law_moment_proved=False,
                  mass_gap_proved=False, cases=cases)
    out = ROOT/'data/yang_mills_coupled_frames_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], cases=len(cases),
                          coercivity_checks=sum(c['coercivity_checks'] for c in cases),
                          max_ratio=max(c['max_weighted_dispersion_ratio'] for c in cases),
                          output=str(out)), indent=2))


if __name__ == '__main__':
    main()
