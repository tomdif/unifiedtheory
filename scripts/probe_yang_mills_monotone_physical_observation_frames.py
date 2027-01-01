#!/usr/bin/env python3
"""Exact weighted Markov-chain diagnostics for actual frame identities.

The finite models test operator algebra and probability bookkeeping.
They do not implement the accepted nonlinear RG or prove a mass gap.
"""
from itertools import combinations, product
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
R = sp.Rational


def psd(a):
    assert a == a.T
    for n in range(1, a.rows+1):
        for ids in combinations(range(a.rows), n):
            assert a.extract(ids, ids).det() >= 0


def scalar(a):
    return sp.factor(a[0])


def weighted_norm(x, q):
    return scalar(x.conjugate().T*q*x)


def setup():
    walsh = sp.Matrix([[1, 1, 1, 1], [1, 1, -1, -1],
                       [1, -1, 1, -1], [1, -1, -1, 1]])/2
    heat = walsh*sp.diag(1, R(1, 2), R(1, 3), R(1, 4))*walsh.T
    channels = {
        3: sp.Matrix([[R(1,2), R(1,4), R(1,8), R(1,8)],
                      [R(1,5), R(2,5), R(1,5), R(1,5)],
                      [R(1,6), R(1,6), R(1,2), R(1,6)],
                      [R(1,8), R(1,4), R(1,4), R(3,8)]]),
        2: sp.Matrix([[R(1,2), R(1,3), R(1,6)],
                      [R(1,4), R(1,4), R(1,2)],
                      [R(1,6), R(1,2), R(1,3)],
                      [R(1,3), R(1,6), R(1,2)]]),
        1: sp.Matrix([[R(3,4), R(1,4)], [R(1,3), R(2,3)],
                      [R(2,5), R(3,5)]])}
    pi = sp.eye(4)/4
    q = {3: sp.ones(1,4)/4}
    j = {3: heat}
    assert all(x > 0 for x in heat)
    for k in (3, 2, 1):
        p = channels[k]
        assert all(x > 0 for x in p)
        assert p*sp.ones(p.cols,1) == sp.ones(p.rows,1)
        q[k-1] = q[k]*p
        j[k-1] = j[k]*p
    weights = {m: sp.diag(*list(qm)) for m,qm in q.items()}
    adj = {m: weights[m].inv()*jm.T*pi for m,jm in j.items()}
    frames = {m: j[m]*adj[m] for m in j}
    for m in j:
        psd(frames[m]); psd(sp.eye(4)-frames[m])
        assert j[m]*sp.ones(j[m].cols,1) == sp.ones(4,1)
    return channels, q, weights, j, adj, frames, pi


def increment_cases(data):
    channels,q,weights,j,adj,frames,pi = data
    phi = sp.Matrix([1, -1, 1, -1])
    rows = []
    for k in (1, 2, 3):
        m = k-1
        p = channels[k]
        pstar = weights[m].inv()*p.T*weights[k]
        yk,ym = adj[k]*phi,adj[m]*phi
        assert ym == pstar*yk and j[m] == j[k]*p
        psd(frames[k]-frames[m])
        variance = sum(q[k][i]*p[i,b]*(yk[i]-ym[b])**2
                       for i in range(p.rows) for b in range(p.cols))
        increment = weighted_norm(yk,weights[k])-weighted_norm(ym,weights[m])
        assert variance == increment == scalar(phi.T*pi*(frames[k]-frames[m])*phi)
        conditional_residual = weighted_norm(yk-p*ym,weights[k])
        output_noise = weighted_norm(ym,weights[m])-weighted_norm(p*ym,weights[k])
        assert conditional_residual >= 0 and output_noise >= 0
        assert conditional_residual+output_noise == increment
        rows.append(dict(kind='exact_weighted_actual_chain_adjoint_and_frame_increment',
                         coarse_level=m, fine_level=k,
                         coarse_density=[str(x) for x in q[m]],
                         source_observation_increment=str(increment),
                         conditional_residual=str(conditional_residual),
                         output_noise_variance=str(output_noise),
                         no_unweighted_adjoint_substitution=True))
    assert frames[2]*frames[3] != frames[3]*frames[2]
    return rows


def variational_cases(data):
    channels,q,weights,j,adj,frames,pi = data
    phi = sp.Matrix([1, sp.I, -1, -sp.I])
    assert weighted_norm(phi,pi) == 1
    rows = []
    for alpha in (R(1,2),R(1,7),R(1,31),R(1,4096)):
        values = []
        budget_gains = []
        for m in range(4):
            d = adj[m]*j[m]
            y = adj[m]*phi
            g = (d+alpha*sp.eye(d.rows)).inv()*y
            value = 1-scalar(y.conjugate().T*weights[m]*g)
            direct = weighted_norm(phi-j[m]*g,pi)+alpha*weighted_norm(g,weights[m])
            physical = alpha*scalar(phi.conjugate().T*pi*(frames[m]+alpha*sp.eye(4)).inv()*phi)
            assert value == direct == physical and value >= 0
            if m < 3:
                pulled = channels[m+1]*g
                assert j[m+1]*pulled == j[m]*g
                gain = weighted_norm(g,weights[m])-weighted_norm(pulled,weights[m+1])
                assert gain >= 0
                pulled_objective = weighted_norm(phi-j[m+1]*pulled,pi)+alpha*weighted_norm(pulled,weights[m+1])
                assert value-pulled_objective == alpha*gain
                budget_gains.append(str(gain))
            values.append(value)
        assert all(values[m+1] <= values[m] for m in range(3))
        rows.append(dict(kind='exact_complex_source_regularization_and_budget_preserving_refinement',
                         alpha=str(alpha), errors=[str(x) for x in values],
                         pullback_L2_budget_gains=budget_gains,
                         noncommuting_positive_frames=True))
    return rows


def history_case(data):
    channels,q,weights,j,adj,frames,pi = data
    phi = sp.Matrix([1, -1, 1, -1])
    ys = {m: adj[m]*phi for m in range(4)}
    sizes = [q[m].cols for m in range(4)]
    history = {}
    for path in product(*(range(n) for n in sizes)):
        probability = q[3][path[3]]
        for k in (3,2,1): probability *= channels[k][path[k],path[k-1]]
        history[path] = probability
    assert sum(history.values()) == 1
    conditionings = 0
    for m in range(3):
        for prefix in product(*(range(sizes[k]) for k in range(m+1))):
            matching = [(path,p) for path,p in history.items() if path[:m+1] == prefix]
            mass = sum(p for _,p in matching)
            assert mass > 0
            for k in range(m+1,4):
                conditional = sum(p*ys[k][path[k]] for path,p in matching)/mass
                assert conditional == ys[m][prefix[-1]]
                conditionings += 1
    delta = {m: {path:ys[m+1][path[m+1]]-ys[m][path[m]] for path in history}
             for m in range(3)}
    for a,b in combinations(range(3),2):
        assert sum(p*delta[a][path]*delta[b][path] for path,p in history.items()) == 0
    increments = [sum(p*delta[m][path]**2 for path,p in history.items()) for m in range(3)]
    assert sum(increments) == weighted_norm(ys[3],weights[3])-weighted_norm(ys[0],weights[0])
    return [dict(kind='exact_full_history_martingale_not_just_single_level_tower',
                 positive_history_states=len(history), exact_conditional_checks=conditionings,
                 orthogonal_increments=[str(x) for x in increments],
                 total_information_gain=str(sum(increments)))]


def incompleteness_guard():
    # Abstract positive frames only: this guard is not a nonlinear RG model.
    phi = sp.Matrix([0,R(3,5),R(4,5)])
    hidden = R(16,25)
    rows = []
    for alpha in (R(1,2),R(1,7),R(1,101)):
        values = []
        for m in (1,2,4,8):
            r = 1-R(1,2**m)
            frame = sp.diag(1,r*r,0)
            value = alpha*scalar(phi.T*(frame+alpha*sp.eye(3)).inv()*phi)
            assert value == R(9,25)*alpha/(r*r+alpha)+hidden
            assert value >= hidden
            values.append(value)
        assert all(values[i+1] < values[i] for i in range(3))
        rows.append(dict(alpha=str(alpha), values=[str(x) for x in values]))
    return [dict(kind='monotone_frames_and_commuting_infima_do_not_prove_completeness',
                 limiting_invisible_squared_norm=str(hidden),
                 exact_iterated_infima='16/25 in either order', samples=rows,
                 actual_Yang_Mills_counterexample=False,
                 full_future_time_covariance_not_simulated=True)]


def run():
    data = setup()
    cases = increment_cases(data)+variational_cases(data)+history_case(data)+incompleteness_guard()
    return dict(status='PASS',high_level_cases=len(cases),cases=cases,
                exact_rational_and_symbolic=True,
                actual_nonlinear_RG_simulated=False,
                continuum_observation_completeness_proved=False,
                physical_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    target = ROOT/'tmp/ym-monotone-physical-observation-frames-diagnostic.json'
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'high_level_cases':result['high_level_cases'],
                      'output':str(target)}))
