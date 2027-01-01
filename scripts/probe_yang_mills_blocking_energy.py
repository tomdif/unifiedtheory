#!/usr/bin/env python3
"""Check actual-noise scalar calculations and conditional moment budgets.

The four-noise calculation uses the SU2 blocking noise in the pinned code.
The budget recursions are tests of a sufficient majorant, not simulations
or a refutation of the selected Yang-Mills history.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ive, logsumexp

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def mul(a, b):
    return np.r_[a[0]*b[0]-np.dot(a[1:], b[1:]),
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]


def chord_checks():
    rng = np.random.default_rng(2026111304)
    minimum_margin = math.inf
    for _ in range(4000):
        qs = rng.normal(size=(4, 4))
        qs /= np.linalg.norm(qs, axis=1)[:, None]
        product = np.array([1., 0., 0., 0.])
        for q in qs:
            product = mul(product, q)
        theta = math.acos(float(np.clip(product[0], -1, 1)))
        energy = float(np.sum(1-qs[:, 0]))
        optimal = 8*math.sin(theta/8)**2
        assert energy+2e-13 >= optimal
        assert 2*(1-product[0]) <= 8*energy+2e-13
        minimum_margin = min(minimum_margin, energy-optimal)
    for theta in np.linspace(.001, math.pi, 1024):
        q = np.array([math.cos(theta/4), math.sin(theta/4), 0, 0])
        product = mul(mul(q, q), mul(q, q))
        assert abs(product[0]-math.cos(theta)) < 2e-14
        assert abs(4*(1-q[0])-8*math.sin(theta/8)**2) < 2e-14
    return dict(noncommuting_cases=4000, aligned_equality_cases=1024,
                minimum_random_energy_margin=minimum_margin)


def log_z(v):
    if abs(v) < 1e-14:
        return 0.
    x = abs(v)
    return -v+x+math.log(2*float(ive(1, x))/x)


def tilt_checks():
    nodes, weights = np.polynomial.legendre.leggauss(512)
    theta = (nodes+1)*math.pi/2
    log_haar = np.log(weights)+2*np.log(np.sin(theta))
    price = 2*np.sin(theta/2)**2
    rows = []
    for alpha in [1., 16., 256.]:
        for lam in [-.2, 0., .1, .49, .5, .8]:
            log_direct = float(logsumexp(log_haar+(2*lam-1)*alpha*price)
                               -logsumexp(log_haar-alpha*price))
            log_exact = log_z((1-2*lam)*alpha)-log_z(alpha)
            assert abs(log_direct-log_exact) < 1e-9
            rows.append(dict(alpha=alpha, coefficient_over_alpha=lam,
                             log_moment=log_exact, quadrature_error=abs(log_direct-log_exact)))
    return rows


def noise_rates():
    rows = []
    for lam in [.01, .05, .1, .12, .124, .125, .126, .13, .15, .2, .5, 1., 2.]:
        if lam <= 1/8:
            theta = 0.
        else:
            # Divide the stationary equation by sin(theta/4). The identity
            # sin(4x)/sin(x)=4 cos(x) cos(2x) avoids its zero at theta=0.
            theta = brentq(lambda x: 8*lam*math.cos(x/4)*math.cos(x/2)-1,
                           0., math.pi, xtol=1e-14)
        rate = 4*lam*math.sin(theta/2)**2-8*math.sin(theta/8)**2
        assert rate >= -1e-14
        assert (rate > 0) == (lam > 1/8)
        grid = np.linspace(0, math.pi, 10001)
        grid_rates = 4*lam*np.sin(grid/2)**2-8*np.sin(grid/8)**2
        assert float(np.max(grid_rates)) <= rate+1e-12
        row = dict(coefficient_over_alpha=lam, optimizing_angle=theta,
                   exponential_rate_per_alpha=max(0., rate))
        if lam < 1/8:
            row['gaussian_limit_moment'] = (1-8*lam)**-1.5
        else:
            row['uniform_moment_obstructed_for_flat_prediction'] = True
        rows.append(row)
    return rows


def incidence_checks():
    rows = []
    for n in range(1, 6):
        loads = Counter()
        for x in itertools.product(range(n), repeat=4):
            for i, j in itertools.combinations(range(4), 2):
                xi, xj = list(x), list(x)
                xi[i], xj[j] = (x[i]+1) % n, (x[j]+1) % n
                loads.update([(x, i), (tuple(xi), j), (tuple(xj), i), (x, j)])
        assert set(loads.values()) == {6}
        assert len(loads) == 4*n**4 and sum(loads.values()) == 24*n**4
        rows.append(dict(period=n, edges=len(loads), edge_load=6,
                         repeated_edges_retained=(n == 1)))
    return rows


def iteration_budgets():
    rows = []
    kappa, load = 1., 6
    b = 8*load/kappa
    for amplification in [.25, .5, 1., 2., 10**4]:
        for power in [1, 2]:
            for depth in [16, 64, 256, 1024]:
                beta = lambda m: 100+m**power
                log_tau = math.log(4.)
                for m in range(depth-1, -1, -1):
                    log_tau = (math.log(beta(m)/beta(m+1))
                               +float(np.logaddexp(math.log(amplification)+log_tau, math.log(b))))
                rows.append(dict(prediction_energy_amplification=amplification,
                                 beta_model_power=power, depth=depth,
                                 log_base_coefficient_ceiling=-log_tau))
    return rows


def young_budgets():
    rng = np.random.default_rng(551913)
    for _ in range(1000):
        a, b = 10**rng.uniform(-5, 5, size=2)
        epsilon = b/a
        assert math.isclose(a*(1+epsilon), a+b, rel_tol=1e-13)
        assert math.isclose(b*(1+1/epsilon), a+b, rel_tol=1e-13)
    return dict(cases=1000, optimized_inverse_coefficient='A/s_in+8*max_edge_load/kappa',
                strict_slack_required=True, moment_prefactor_not_controlled_by_radius_alone=True)


def main():
    local = ['external/yang_mills/BlockingEnergyMoment.lean',
             'external/yang_mills/CoarsePlaquetteGeometry.lean',
             'external/yang_mills/LocalKernelNoise.lean',
             'external/yang_mills/PushedLaw.lean']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/Lattice/Scale.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='passed', script_sha256=sha(Path(__file__)),
                  reviewed_local_sha256={p:sha(ROOT/p) for p in local},
                  reviewed_upstream_sha256={p:sha(PIN/p) for p in upstream},
                  upstream_revision='55ba9fc36293b3f4d52c6b1f813169a0be76ee98',
                  chord_checks=chord_checks(), exact_one_link_tilts=tilt_checks(),
                  four_noise_rates=noise_rates(), incidence_checks=incidence_checks(),
                  optimized_young_budgets=young_budgets(), iteration_budgets=iteration_budgets(),
                  actual_su2_noise_formula=True, actual_full_law_simulated=False,
                  noise_threshold_lean_verified=False, selected_history_refuted=False,
                  iteration_stable_source_moment_proved=False, mass_gap_proved=False,
                  limitations=['The flat-prediction four-noise threshold is an analytic kernel calculation, not a selected-history counterexample.',
                               'Recurrences test a sufficient pointwise-majorant budget; failure does not refute sharper averaged or law-dependent estimates.',
                               'The sample coupling sequences are numerical models, not constructed schedules.',
                               'An admissible exponent alone does not control the moment prefactor through a chain.'])
    (ROOT/'data/yang_mills_blocking_energy_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], noise_rate_cases=len(record['four_noise_rates']),
                         iteration_cases=len(record['iteration_budgets']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
