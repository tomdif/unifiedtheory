#!/usr/bin/env python3
"""Actual product-path star words and exact finite correlation diagnostics."""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive, logsumexp
from threadpoolctl import threadpool_limits


def qm(a, b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:], a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]


def inv(q):
    return q*np.array([1., -1, -1, -1])


def setup(beta, side=6, bias=0.):
    origin = (0, 0, 0, 0)
    axes = [np.eye(4, dtype=int)[i] for i in (1, 2, 3)]
    free = [(origin, 0)] + [(tuple(e), 0) for e in axes]
    k = math.sqrt(2)*beta
    c = float(ive(2, k)/ive(1, k)/math.sqrt(2))
    d = np.r_[bias, -c*np.ones(3)]
    direction = d/np.linalg.norm(d)
    normals = []
    for candidate in np.eye(4):
        v = candidate-(candidate@direction)*direction
        for n in normals: v -= (v@n)*n
        if np.linalg.norm(v) > 1e-10: normals.append(v/np.linalg.norm(v))
        if len(normals) == 2: break
    n1, n2 = normals
    collar = {}
    for j, e in enumerate(axes):
        v = math.cos(2*math.pi*j/3)*n1 + math.sin(2*math.pi*j/3)*n2
        collar[(tuple((-e) % side), 0)] = d/3 + math.sqrt(1-(d@d)/9)*v
        collar[(tuple((2*e) % side), 0)] = np.eye(4)[j+1]
        for l, f in enumerate(axes):
            if j < l:
                collar[(tuple((e+f) % side), 0)] = np.array([1., 0, 0, 0])
            if j != l:
                collar[(tuple((e-f) % side), 0)] = np.array([-1., 0, 0, 0])
    assert not set(free) & set(collar)
    assert max(abs(q@q-1) for q in collar.values()) < 1e-14

    def shift(x, mu, sign=1):
        y = list(x); y[mu] = (y[mu]+sign) % side; return tuple(y)

    words = []
    for x in itertools.product(range(side), repeat=4):
        for mu in range(3):
            for nu in range(mu+1, 3):
                word = [((x, mu), 1), ((shift(x, mu), nu), 1),
                        ((shift(x, nu), mu), -1), ((x, nu), -1)]
                if any(e in free for e, _ in word): words.append(('spatial', word))
            word = [((x, mu), 1), ((shift(x, 3), mu), -1)]
            if any(e in free for e, _ in word): words.append(('temporal', word))
    return free, collar, words, d, shift


def original_case(beta, seed, bias=0.):
    free, collar, words, d, shift = setup(beta, bias=bias)
    assert sum(kind == 'spatial' for kind, _ in words) == 14
    assert sum(kind == 'temporal' for kind, _ in words) == 7
    rng = np.random.default_rng(seed)
    values = rng.normal(size=(4, 4)); values /= np.linalg.norm(values, axis=1)[:, None]
    field = dict(collar); field.update(zip(free, values))

    def get(e): return field.get(e, np.array([1., 0, 0, 0]))
    def word_value(word, gauges=None):
        out = np.array([1., 0, 0, 0])
        for (x, mu), sign in word:
            q = get((x, mu))
            if gauges is not None:
                q = qm(qm(gauges[x], q), inv(gauges[shift(x, mu)]))
            out = qm(out, q if sign == 1 else inv(q))
        return out

    actual = sum(word_value(word)[0] for _, word in words)
    reduced = sum(values[0]@values[j]+values[j, j] for j in range(1, 4)) + d@values[0]
    assert abs(actual-reduced) < 1e-12
    reflected = values*np.array([-1., 1, 1, 1])
    reflected_reduced = sum(reflected[0]@reflected[j]+reflected[j, j] for j in range(1, 4))+d@reflected[0]
    assert abs(reflected_reduced-reduced+2*bias*values[0, 0]) < 1e-12
    loops = []
    for idx, direction in [(0, -1), (1, 1)]:
        current = free[idx][0]
        word = []
        for mu, sign in [(0, 1), (1, direction), (1, direction),
                         (0, -1), (1, -direction), (1, -direction)]:
            base = current if sign == 1 else shift(current, mu, -1)
            word.append(((base, mu), sign))
            current = shift(current, mu, sign)
        assert current == free[idx][0]
        value = word_value(word)[0]
        assert abs(value-values[idx, 0]) < 1e-12
        vertices = {v for (x, mu), _ in word for v in (x, shift(x, mu))}
        gauges = {x: rng.normal(size=4) for x in vertices}
        gauges = {x: q/np.linalg.norm(q) for x, q in gauges.items()}
        invariant_error = abs(word_value(word, gauges)[0]-value)
        assert invariant_error < 1e-12
        loops.append({'free_link': idx, 'word_length': len(word), 'gauge_error': invariant_error})
    return {'beta': beta, 'root_bias': bias, 'original_spatial_faces': 14, 'original_temporal_bonds': 7,
            'density_word_error': abs(actual-reduced), 'invariant_sign_loops': loops}


def binary_octahedral_nodes():
    rows = [v for v in np.r_[np.eye(4), -np.eye(4)]]
    rows.extend(np.array(s)/2 for s in itertools.product([-1., 1.], repeat=4))
    for i, j in itertools.combinations(range(4), 2):
        for s, t in itertools.product([-1., 1.], repeat=2):
            v = np.zeros(4); v[i] = s/math.sqrt(2); v[j] = t/math.sqrt(2); rows.append(v)
    nodes = np.array(rows)
    assert nodes.shape == (48, 4)
    return nodes


def finite_operator_case(beta, bias=0.):
    nodes = binary_octahedral_nodes(); n = len(nodes)
    k = math.sqrt(2)*beta
    d = np.r_[bias, -float(ive(2, k)/ive(1, k)/math.sqrt(2))*np.ones(3)]
    probabilities, logz = [], []
    for j in range(3):
        score = beta*(nodes+np.eye(4)[j+1])@nodes.T
        normalizer = logsumexp(score, axis=1)
        probabilities.append(np.exp(score-normalizer[:, None]))
        logz.append(normalizer-math.log(n))
    logp = beta*nodes@d + sum(logz)
    p = np.exp(logp-logsumexp(logp))
    sign = np.sign(nodes[:, 0])
    if bias == 0: assert abs(p@sign) < 1e-13
    centered_f = sign-p@sign
    f = centered_f/math.sqrt(p@(centered_f*centered_f))
    marginal_leaf = p@probabilities[0]
    centered_g = sign-marginal_leaf@sign
    g = centered_g/math.sqrt(marginal_leaf@(centered_g*centered_g))
    correlation = float((p*f)@probabilities[0]@g)
    triples = np.array(list(itertools.product(range(n), repeat=3)))
    gram = np.zeros((n, n)); predicted_norm = 0.
    for begin in range(0, len(triples), 2048):
        ind = triples[begin:begin+2048]
        conditional = np.ones((n, len(ind)))
        for j in range(3): conditional *= probabilities[j][:, ind[:, j]]
        marginal = p@conditional
        c = np.sqrt(p)[:, None]*conditional/np.sqrt(marginal)[None, :]
        gram += c@c.T
        predicted_norm += float(np.sum(((p*f)@conditional)**2/marginal))
    eigenvalues = np.linalg.eigvalsh(gram)
    assert abs(eigenvalues[-1]-1) < 1e-12
    angle = math.sqrt(max(0., float(eigenvalues[-2])))
    assert angle >= correlation-1e-12
    heatbath_test = max(0., 1-predicted_norm)
    assert heatbath_test <= float(2-2*correlation)+1e-12
    return {'beta': beta, 'root_bias': bias, 'nodes_per_link': n, 'leaf_configurations': len(triples),
            'central_sign_mean': float(p@sign), 'leaf_sign_mean': float(marginal_leaf@sign),
            'normalized_shared_sign_correlation': correlation,
            'exact_finite_two_block_angle': angle,
            'four_single_link_rayleigh_upper': heatbath_test,
            'scope': 'Complete finite original-word cubature; continuous theorem is analytical.'}


def envelope_case(beta):
    logp = 4*math.log(12)+2+2*math.sqrt(3)+1.5*math.log(beta)+4.5*math.log1p(2*beta)-3*beta/64
    logv = math.log(12)+.5+1.5*math.log1p(2*beta)-beta/16
    log_error = float(logsumexp([logp, logv]))
    assert log_error < -85*math.log(2)
    h = 1/256
    biased_log_error = math.log(2)+4*beta*h+log_error
    assert biased_log_error < 0
    rare_log_bound = -beta*h/2-math.log1p(-math.exp(logp))
    return {'beta': beta, 'log_middle_band_bound': logp, 'log_leaf_error_bound': logv,
            'log_disagreement_bound': log_error, 'analytic_beta4096_binary_certificate': 'eta<2^-85',
            'biased_log_correlation_error_bound': biased_log_error,
            'biased_log_rare_sign_probability_bound': rare_log_bound}


def main():
    with threadpool_limits(limits=1):
        original = [original_case(beta, 800+i) for i, beta in enumerate([.5, 4., 32., 256.])]
        original += [original_case(beta, 900+i, 1/256) for i, beta in enumerate([32., 512.])]
        finite = [finite_operator_case(beta) for beta in [4., 8., 16., 24.]]
        finite += [finite_operator_case(beta, 1/256) for beta in [16., 24.]]
        envelope = [envelope_case(beta) for beta in [4096., 8192., 16384.]]
    result = {'status': 'PASS', 'high_level_checks': len(original)+len(finite)+len(envelope),
              'original_product_path_words': original, 'complete_finite_angles': finite,
              'exponential_envelopes': envelope, 'physical_continuum_mass_gap_proved': False}
    path = Path(__file__).resolve().parents[1]/'tmp/ym-product-star-overlap-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'PASS', 'high_level_checks': result['high_level_checks'], 'path': str(path)}))


if __name__ == '__main__': main()
