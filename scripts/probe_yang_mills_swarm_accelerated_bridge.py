#!/usr/bin/env python3
"""Chebyshev / parity-cone bridge: algebra, original graph, finite path tests."""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection


def chebyshev_apply(apply_S, vector, b, degree):
    theta = math.acosh(2/b-1)
    if degree == 0:
        return vector.copy()
    previous = vector.copy()
    current = 2*apply_S(vector)/b-vector
    for _ in range(2, degree+1):
        nxt = 2*(2*apply_S(current)/b-current)-previous
        previous, current = current, nxt
    return current/math.cosh(degree*theta)


def projection_filters():
    rng = np.random.default_rng(2026111801)
    rows = []
    for dimension, count in ((9, 3), (11, 4), (13, 6)):
        I = np.eye(dimension); Q = []
        for j in range(count):
            frame, _ = linalg.qr(rng.normal(size=(dimension-1, dimension-1)))
            q = np.zeros_like(I); q[0, 0] = 1
            rank = 2+j % 3
            q[1:, 1:] = frame[:, :rank]@frame[:, :rank].T
            Q.append(q)
        H = sum((I-q for q in Q), start=np.zeros_like(I))
        gamma = float(linalg.eigvalsh(H[1:, 1:])[0])
        R = I.copy()
        for q in Q:
            R = q@R
        S = R.T@R
        g = count-1; b = g*g/(g*g+gamma)
        assert linalg.eigvalsh(S[1:, 1:])[-1] <= b+2e-12
        checks = []
        for degree in (1, 2, 5, 8):
            result = chebyshev_apply(lambda v: S@v, I, b, degree)
            norm = float(linalg.norm(result[1:, 1:], 2))
            bound = 1/math.cosh(degree*math.acosh(2/b-1))
            assert norm <= bound+3e-12
            assert abs(result[0, 0]-1) < 3e-12
            eig, vec = linalg.eigh(S)
            scalar = np.polynomial.chebyshev.chebval(2*eig/b-1, [0]*degree+[1])
            spectral = (vec*(scalar/math.cosh(degree*math.acosh(2/b-1))))@vec.T
            error = float(linalg.norm(result-spectral, 2))
            assert error < 3e-11
            checks.append(dict(degree=degree, norm=norm, bound=bound, spectral_error=error))
        rows.append(dict(dimension=dimension, projections=count, exact_auxiliary_gap=gamma,
                         sweep_norm_squared=float(linalg.norm(R[1:, 1:], 2)**2),
                         sweep_bound=b, polynomial_checks=checks))
    return rows


def endpoint_and_nonnormal():
    rows = []
    for c in (.2, .7, .99):
        s = math.sqrt(1-c*c)
        Q0 = np.diag([1., 1., 0.])
        Q1 = np.zeros((3, 3)); Q1[0, 0] = 1
        Q1[1:, 1:] = np.outer([c, s], [c, s])
        R = Q1@Q0; S = R.T@R; b = c*c
        checks = []
        for degree in (1, 2, 5, 12):
            result = chebyshev_apply(lambda v: S@v, np.eye(3), b, degree)
            observed = float(linalg.norm(result[1:, 1:], 2))
            bound = 1/math.cosh(degree*math.acosh(2/b-1))
            assert abs(observed-bound) < 4e-13
            checks.append(dict(degree=degree, centered_norm=observed, exact_bound=bound))
        rows.append(dict(c=c, saturation_checks=checks))
    c = .99; s = math.sqrt(1-c*c)
    R0 = np.array([[c*c, 0.], [c*s, 0.]])
    incorrect = (2*(R0/c)@(R0/c)-np.eye(2))/(2/c**2-1)
    norm = float(linalg.norm(incorrect, 2))
    formula = math.sqrt(1+2*c*s)/(2/c**2-1)
    falsely_predicted = 1/(2/c**2-1)
    assert abs(norm-formula) < 3e-14
    assert norm > 1 and norm > falsely_predicted
    counter = dict(c=c, actual_filtered_norm=norm, exact_formula=formula,
                   false_interval_bound=falsely_predicted,
                   scope='Genuine product of two projections; not a Wilson no-go.')
    return rows, counter


def rectangular_graph(n, W):
    points = list(itertools.product(range(n), range(n), range(n), range(W)))
    keys = [(x, mu) for x in points for mu in range(3)]
    edge = {key: i for i, key in enumerate(keys)}
    lengths = [n, n, n, W]
    def shift(x, changes):
        y = list(x)
        for d, step in changes:
            y[d] = (y[d]+step) % lengths[d]
        return tuple(y)
    neighbors = []
    colors = []
    for x, mu in keys:
        ns = {edge[shift(x, [(3, step)]), mu] for step in (-1, 1)}
        for nu in range(3):
            if nu == mu:
                continue
            ns.update(edge[shift(x, [(nu, step)]), mu] for step in (-1, 1))
            ns.update([edge[x, nu], edge[shift(x, [(mu, 1)]), nu],
                       edge[shift(x, [(nu, -1)]), nu],
                       edge[shift(x, [(mu, 1), (nu, -1)]), nu]])
        assert len(ns) == 14
        neighbors.append(ns)
        colors.append(6*(x[3] % 2)+2*mu+sum(x[d] for d in range(3) if d != mu) % 2)
    colors = np.array(colors)
    assert all(i in neighbors[j] and colors[i] != colors[j]
               for i, ns in enumerate(neighbors) for j in ns)
    return keys, edge, neighbors, colors


def parity_cones():
    rows = []
    for n in (4, 6):
        W = 20
        keys, edge, neighbors, colors = rectangular_graph(n, W)
        layers = [np.where(colors == color)[0].tolist() for color in range(12)]
        order = list(range(12))+list(reversed(range(12)))
        for time in (0, 1):
            full = {i for i, (x, mu) in enumerate(keys) if x[3] == time}
            single = {edge[(0, 0, 0, time), 0]}
            checks = []
            for degree in (1, 2, 3):
                for support_name, support in [('whole_slice', full), ('single_link', single)]:
                    kept = set()
                    for color in order*degree:
                        active = {i for i in layers[color]
                                  if i in support or i in kept or neighbors[i] & kept}
                        kept |= active
                    distances = [min((keys[i][0][3]-time) % W,
                                     (time-keys[i][0][3]) % W) for i in kept]
                    radius = max(distances, default=0)
                    assert radius <= 2*degree
                    if support_name == 'whole_slice':
                        assert radius == 2*degree-time
                    checks.append(dict(degree=degree, support=support_name,
                                       kept_centers=len(kept), temporal_radius=radius,
                                       proved_radius=2*degree))
            rows.append(dict(spatial_side=n, time_length=W, source_time=time,
                             variables=len(keys), parity_cone_checks=checks))
    return rows


def pair_binary_angle(beta, A, B):
    values = np.array([-1., 1.])
    weight = np.exp(beta*values[:, None]*values[None, :]
                    +A*values[:, None]+B*values[None, :])
    weight /= weight.sum()
    mx = float(values@weight.sum(axis=1)); my = float(values@weight.sum(axis=0))
    cov = float(np.sum(weight*values[:, None]*values[None, :])-mx*my)
    return abs(cov)/math.sqrt((1-mx*mx)*(1-my*my))


def exact_trace_filters():
    W = 12
    indices = np.array(list(itertools.product(range(2), repeat=W)))
    spins = 2*indices-1
    shape = (2,)*W
    rows = []
    for beta, external_field in ((.1, .4), (.4, 1.6), (.8, 3.2), (.4, 0.)):
        # First three are the original pinned Wilson word with four spatial
        # plaquettes and all remaining links I. Fourth is a binary reference.
        score = external_field*spins.sum(axis=1)+beta*(spins*np.roll(spins, -1, axis=1)).sum(axis=1)
        mass = np.exp(score-score.max()); mass /= mass.sum()
        omega = np.sqrt(mass); tensor_mass = mass.reshape(shape); tensor_root = omega.reshape(shape)
        def apply_Q(v, axis):
            tensor = v.reshape(shape)
            numerator = np.sum(tensor_root*tensor, axis=axis, keepdims=True)
            denominator = np.sum(tensor_mass, axis=axis, keepdims=True)
            return (tensor_root*numerator/denominator).ravel()
        order = list(range(0, W, 2))+list(range(1, W, 2))
        palindrome = order+list(reversed(order))
        def apply_S(v):
            for axis in palindrome:
                v = apply_Q(v, axis)
            return v
        kappa = max(pair_binary_angle(beta, external_field+beta*x,
                                       external_field+beta*y) for x in (-1, 1) for y in (-1, 1))
        gamma = 1-2*kappa
        assert gamma > 0
        b = 4/(4+gamma); theta = 2*math.asinh(math.sqrt(gamma)/2)
        checks = []
        f0 = spins[:, 0]-mass@spins[:, 0]
        right = f0*omega
        for degree in (1, 2):
            separation = 2*degree+1
            left = (spins[:, separation]-mass@spins[:, separation])*omega
            filtered = chebyshev_apply(apply_S, right, b, degree)
            identity_error = abs(float(left@filtered-left@right))
            bound = 1/math.cosh(degree*theta)
            norm = float(np.linalg.norm(filtered)/np.linalg.norm(right))
            assert identity_error < 3e-12
            assert norm <= bound+3e-12
            checks.append(dict(degree=degree, separation=separation,
                               exact_covariance=float(left@right),
                               lightcone_identity_error=identity_error,
                               filtered_norm=norm, Chebyshev_bound=bound))
        values = np.array([-1., 1.])
        K = np.exp(external_field*values[:, None]/2
                   +beta*values[:, None]*values[None, :]+external_field*values[None, :]/2)
        ev = linalg.eigvalsh(K)
        physical_rate = -math.log(ev[0]/ev[1])
        certified_rate = math.asinh(math.sqrt(gamma)/2)
        assert physical_rate >= certified_rate
        rows.append(dict(beta=beta, external_field=external_field, states=len(mass),
                         original_pinned_Wilson_word=external_field == 4*beta,
                         exact_binary_pair_angle=kappa, auxiliary_gap_lower=gamma,
                         exact_transfer_rate=physical_rate, accelerated_bound=certified_rate,
                         filtered_trace_checks=checks))
    return rows


def scaling_checks():
    # Zero-field binary time chain: exact heatbath gap1-tanh(2J), exact
    # transfer ratio p=tanh J. This model is a calibration, not pure YM.
    rows = []
    for a in (.3, .1, .03, .01, .003):
        p = math.exp(-a)
        gamma = (1-p)**2/(1+p*p)
        linear = math.log1p(gamma/4)/(2*a)
        accelerated = math.asinh(math.sqrt(gamma)/2)/a
        exact = -math.log(p)/a
        assert 0 < linear < accelerated < exact+1e-13
        rows.append(dict(a=a, exact_physical_gap=exact, exact_auxiliary_gap=gamma,
                         linear_bridge=linear, accelerated_bridge=accelerated,
                         accelerated_limit=1/(2*math.sqrt(2))))
    return rows


def weighted_failure():
    indices = np.array(list(itertools.product(range(2), repeat=3)))
    spins = 2*indices-1; I = np.eye(8)
    weights = np.array([1., 1., .001])
    rows = []
    for beta in (1., 2., 3.):
        field = 5*beta
        score = beta*(spins[:, 0]*spins[:, 1]+spins[:, 0]*spins[:, 2]+spins[:, 0])+field*spins[:, 2]
        mass = np.exp(score-score.max()); mass /= mass.sum()
        P = [I-conditional_projection(indices, mass, (i,)) for i in range(3)]
        H = sum(P, start=np.zeros_like(I)); nu = float(linalg.eigvalsh(H)[1])
        Hw = sum((w*p for w, p in zip(weights, P)), start=np.zeros_like(I))
        squared_weights = sum((w*w*p for w, p in zip(weights, P)), start=np.zeros_like(I))
        error_form = Hw@Hw-nu*squared_weights
        negative = float(linalg.eigvalsh(error_form)[0])
        u = math.tanh(beta); m = math.tanh(2*beta)
        good_gap = 1-u*math.sqrt(1-m*m)/math.sqrt(1-u*u*m*m)
        bad_gap = 1-u
        assert nu > bad_gap and negative < -.001
        rows.append(dict(beta=beta, field=field, actual_unweighted_gap=nu,
                         limiting_good_pair_gap=good_gap, bad_pair_gap=bad_gap,
                         positive_weights=weights.tolist(), false_weighted_form_minimum=negative))
    return rows


def main():
    with threadpool_limits(limits=1):
        projections = projection_filters()
        endpoint, nonnormal = endpoint_and_nonnormal()
        cones = parity_cones()
        traces = exact_trace_filters()
        scaling = scaling_checks()
        weighted = weighted_failure()
    result = dict(status='PASS', high_level_checks=len(projections)+len(endpoint)+1+len(cones)+len(traces)+len(scaling)+len(weighted),
                  general_projection_filters=projections, endpoint_saturation=endpoint,
                  nonnormal_counterexample=nonnormal, original_parity_cones=cones,
                  exact_finite_trace_filters=traces, square_root_scaling=scaling,
                  positive_heatbath_weighted_counterexamples=weighted,
                  actual_theorem='gap_phys >= asinh(sqrt(gamma)/14)/a for a certified uniform original path heatbath gap gamma.',
                  large_beta_auxiliary_gap_verified=False, physical_continuum_mass_gap_proved=False)
    destination = ROOT/'tmp'/'ym-swarm-accelerated-bridge-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=result['high_level_checks'],
                         diagnostic=str(destination)), indent=2))


if __name__ == '__main__':
    main()
