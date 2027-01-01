#!/usr/bin/env python3
"""Original factor cutwidth and normalized continuous-path proof diagnostics."""
import itertools
import json
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits


def geometry(side):
    links = [(sp + (t,), mu) for t in range(side)
             for sp in itertools.product(range(side), repeat=3) for mu in range(3)]
    index = {e: i for i, e in enumerate(links)}
    words = []

    def shift(x, mu):
        y = list(x)
        y[mu] += 1
        return tuple(y)

    for t in range(side):
        for sp in itertools.product(range(-1, side), repeat=3):
            x = sp + (t,)
            for mu in range(3):
                for nu in range(mu + 1, 3):
                    word = [((x, mu), 1), ((shift(x, mu), nu), 1),
                            ((shift(x, nu), mu), -1), ((x, nu), -1)]
                    if any(e in index for e, _ in word):
                        words.append(word)
    for sp in itertools.product(range(side), repeat=3):
        for t in range(-1, side):
            for mu in range(3):
                words.append([((sp + (t,), mu), 1), ((sp + (t + 1,), mu), -1)])
    factors = [sorted({index[e] for e, _ in word if e in index}) for word in words]
    delta = np.zeros(len(links) + 2, dtype=int)
    incidence = np.zeros(len(links), dtype=int)
    for factor in factors:
        incidence[factor] += 1
        if len(factor) > 1:
            delta[factor[0] + 1] += 1
            delta[factor[-1] + 1] -= 1
    assert np.all(incidence == 6)
    crossing = np.cumsum(delta)[:len(links) + 1]
    assert crossing[-1] == crossing[0] == 0
    assert crossing.max() <= 3 * side ** 3 + 6 * (side + 1) ** 2
    return links, index, words, factors, crossing


def qm(a, b):
    return np.r_[a[0] * b[0] - a[1:] @ b[1:],
                 a[0] * b[1:] + b[0] * a[1:] + np.cross(a[1:], b[1:])]


def pointwise_case(side, beta, seed):
    links, index, words, factors, crossing = geometry(side)
    rng = np.random.default_rng(seed)
    exterior = {e for word in words for e, _ in word if e not in index}

    def unit():
        q = rng.normal(size=4)
        return q / np.linalg.norm(q)

    collar = {e: unit() for e in sorted(exterior)}
    x = np.array([unit() for _ in links])
    y = np.array([unit() for _ in links])

    def action_terms(field):
        terms = []
        for word in words:
            q = np.array([1., 0, 0, 0])
            for e, sign in word:
                a = field[index[e]] if e in index else collar[e]
                q = qm(q, a if sign == 1 else a * [1, -1, -1, -1])
            terms.append(beta * (1 - q[0]))
        return np.array(terms)

    sx, sy = action_terms(x), action_terms(y)
    nested = []
    for cut in [1, len(links) // 3, len(links) // 2, len(links) - 1]:
        z, v = x.copy(), y.copy()
        z[:cut], v[:cut] = y[:cut], x[:cut]
        difference = sx + sy - action_terms(z) - action_terms(v)
        mask = np.array([min(f) < cut <= max(f) for f in factors])
        cancellation = float(np.max(np.abs(difference[~mask])))
        assert cancellation < 1e-12
        log_ratio = -float(difference.sum())
        envelope = 4 * beta * int(crossing[cut])
        assert log_ratio <= envelope + 1e-10
        assert int(mask.sum()) == crossing[cut]
        nested.append({'cut': cut, 'crossing_factors': int(mask.sum()),
                       'uncrossed_cancellation_error': cancellation,
                       'actual_log_density_ratio': log_ratio, 'proved_ceiling': envelope})
    return {'side': side, 'beta': beta, 'scope': 'Pointwise actual quaternion words; no Gibbs sampling claim.',
            'cuts': nested}


def complete_chain(length, beta, alphabet):
    q = np.r_[np.eye(4), -np.eye(4)] if alphabet == 8 else np.array([[1., 0, 0, 0], [-1., 0, 0, 0]])
    states = np.array(list(itertools.product(range(alphabet), repeat=length)))
    values = q[states]
    # Four disjoint spatial staple words at each free link: I,i,j,k for Q8,
    # and four identities for the binary cubature. Fixed temporal endpoints are I.
    staple = np.ones(4) if alphabet == 8 else np.array([4., 0, 0, 0])
    log_weight = beta * np.einsum('nti,i->n', values, staple)
    log_weight += beta * np.sum(values[:, :-1] * values[:, 1:], axis=(1, 2))
    log_weight += beta * (values[:, 0, 0] + values[:, -1, 0])
    probability = np.exp(log_weight - log_weight.max())
    probability /= probability.sum()
    count = len(states)
    h = np.zeros((count, count))
    maximum_conditional_ratio = 1.
    strides = alphabet ** np.arange(length - 1, -1, -1)
    for i in range(length):
        blocks = {}
        for row, state in enumerate(states):
            key = tuple(np.delete(state, i))
            blocks.setdefault(key, []).append(row)
        projection = np.zeros_like(h)
        marginal = np.bincount(states[:, i], weights=probability, minlength=alphabet)
        for rows in blocks.values():
            conditional = probability[rows] / probability[rows].sum()
            vector = np.sqrt(conditional)
            projection[np.ix_(rows, rows)] = np.outer(vector, vector)
            maximum_conditional_ratio = max(maximum_conditional_ratio,
                float(np.max(marginal[states[rows, i]] / conditional)))
        h += np.eye(count) - projection
    spectrum = np.linalg.eigvalsh(h)
    gap = float(spectrum[1])
    ceiling = 4 * beta * 6
    assert np.log(maximum_conditional_ratio) <= ceiling + 1e-12
    maximum_swap_log = 0.
    for cut in range(1, length):
        left = (states[:, :cut] @ strides[:cut])[:, None]
        right = (states[:, cut:] @ strides[cut:])[None, :]
        zindex = left.T + right.T
        vindex = left + right
        ratio = log_weight[:, None] + log_weight[None, :] - log_weight[zindex] - log_weight[vindex]
        maximum_swap_log = max(maximum_swap_log, float(ratio.max()))
    assert maximum_swap_log <= 4 * beta + 1e-12
    lower = np.exp(-4 * beta * (1 + 6)) / length
    assert gap >= lower - 1e-12
    return {'length': length, 'beta': beta, 'quadrature_size': alphabet,
            'states': count, 'actual_finite_gap': gap, 'proved_lower_bound': lower,
            'maximum_cut_log_ratio': maximum_swap_log,
            'maximum_log_marginal_conditional_ratio': np.log(maximum_conditional_ratio),
            'scope': 'Complete finite original-word cubature, not the continuous spectrum.'}


def main():
    geometry_cases = []
    for side in [2, 3, 4, 5, 8, 14]:
        links, _, words, _, crossing = geometry(side)
        geometry_cases.append({'side': side, 'free_links': len(links), 'touching_factors': len(words),
                               'exact_cutwidth': int(crossing.max()),
                               'proved_geometric_upper': 3 * side ** 3 + 6 * (side + 1) ** 2})
    pointwise = [pointwise_case(side, beta, 710 + i) for i, (side, beta) in
                 enumerate([(2, .2), (2, 2.), (3, .2), (3, 2.)])]
    with threadpool_limits(limits=1):
        finite = [complete_chain(*args) for args in [(6, .3, 2), (6, 1.5, 2), (3, .1, 8), (3, .7, 8)]]
    result = {'status': 'PASS', 'high_level_checks': len(geometry_cases) + len(pointwise) + len(finite),
              'original_geometry': geometry_cases, 'pointwise_original_words': pointwise,
              'complete_finite_conditionals': finite, 'physical_continuum_mass_gap_proved': False}
    path = Path(__file__).resolve().parents[1] / 'tmp/ym-patch-cutwidth-diagnostic.json'
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'PASS', 'high_level_checks': result['high_level_checks'], 'path': str(path)}))


if __name__ == '__main__':
    main()
