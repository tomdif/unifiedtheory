"""Exact exponent checks and finite models for the collective observation note."""
from fractions import Fraction as F
from itertools import combinations, product
import json

import numpy as np


def rate_test():
    p, r = F(129, 100), F(17, 40)
    out = (3 - 5*p/2, 3*r - p, -p, 3 - 2*p - r, 3 - 3*p + 2*r,
           3 - 3*p + 3*r/2, 3 - 4*p + 3*r, 3*r - 2*p)
    assert out == tuple(F(n, 10000) for n in
                        (-2250, -150, -12900, -50, -200, -2325, -8850, -13050))
    assert out[-1] + 3 - 4*r == out[3]
    assert out[-1] + 3 - 3*r == F(42, 100)
    left, right = F(9, 7), F(3, 2)
    for q in (left, right):
        lower = 3 - 2*q
        for upper in (q/3, (3*q - 3)/2, (4*q - 3)/3):
            assert upper >= lower
            if q == right:
                assert upper > lower
    return [str(t) for t in out]


def prediction(prior, signal, channel):
    weighted = prior[:, None] * channel
    p = weighted.sum(axis=0)
    means = weighted.T @ signal / p[:, None]
    norms = np.sum((means - prior @ signal)**2, axis=1)
    return p @ norms


def check_sparse_sign(seed):
    rng = np.random.default_rng(seed)
    # Five states, three primary probes and one supplementary binary trial.
    prior = rng.dirichlet(np.ones(5))
    f = rng.uniform(-1, 1, 5)
    f -= prior @ f
    face = rng.uniform(-1, 1, (5, 3))
    w = rng.uniform(-1, 1, 3)
    d = face - w[None, :]
    supplement = rng.uniform(.18, .82, 5)
    mean = (1 + face) / 32
    center = (1 + w) / 32
    prob = rng.uniform(.001, .16)
    exact = numerator = lower_cost = 0.
    for mask in product((False, True), repeat=3):
        indices = np.flatnonzero(mask)
        j = len(indices)
        mask_p = prob**j * (1-prob)**(3-j)
        xi_var = 1 / (32**2 * (1-center**2))
        for secondary in (False, True):
            pm = mask_p * (prob**2 if secondary else 1-prob**2)
            trial_probs = (supplement, 1-supplement) if secondary else (np.ones(5),)
            orth_bound = direct = 0.
            for trial in trial_probs:
                for k in range(j+1):
                    for subset in combinations(indices, k):
                        monomial = np.prod(d[:, list(subset)], axis=1)
                        c = (prior * f * trial) @ monomial
                        orth_bound += c*c * np.prod(xi_var[list(subset)])
                for sign in product((-1, 1), repeat=j):
                    a = np.array(sign, dtype=float)
                    m = np.prod((1+mean[:, indices]*a)/2, axis=1)
                    ref = np.prod((1+center[indices]*a)/2)
                    likelihood = trial * m / ref
                    cov = (prior*f) @ likelihood
                    direct += ref * cov**2
                    exact += pm * ref * cov**2 / (prior @ likelihood)
            assert abs(orth_bound - direct) < 1.e-13
            numerator += pm * direct
            lower_cost += pm * orth_bound / ((.18 if secondary else 1) * (.85**j))
    assert exact <= lower_cost + 1.e-13
    assert numerator >= 0
    # Ordered tensor powers agree with the two-copy inner products.
    for k in (1, 2, 3, 4):
        v = np.array([np.prod(d[:, indices], axis=1)
                      for indices in product(range(3), repeat=k)])
        z = v @ (prior * f)
        expected = (prior*f) @ ((d @ d.T)**k) @ (prior*f)
        assert abs(z @ z - expected) <= 1.e-11
    return 16


def check_walls(seed):
    rng = np.random.default_rng(seed)
    wall = rng.dirichlet(np.ones(3))
    cell = [rng.dirichlet(np.ones(4), size=3) for _ in range(2)]
    # The two interior records are conditionally independent at every wall.
    rate = rng.uniform(.01, .25)
    trials = [rng.dirichlet(np.ones(3), size=(3, 4)) for _ in range(2)]
    ch = [np.concatenate((np.full((3, 4, 1), 1-rate), rate*a), axis=2)
          for a in trials]
    given = [np.einsum("ij,ijk->ik", a, y) for a, y in zip(cell, ch)]
    both = np.array([np.kron(a, b) for a, b in zip(*given)])
    law = wall @ both
    cost = np.sum(wall[:, None] * both * np.log(both / law))
    chi = sum(np.sum(wall[:, None] * (x - wall @ x)**2 / (wall @ x)) for x in given)
    assert 0 <= cost + 1.e-13 <= chi + 2.e-13
    f = rng.uniform(-1, 1, (3, 2))
    total = prediction(wall, f, both)
    for first, last in ((0, 1), (1, 0)):
        gain = prediction(wall, f, given[first])
        info = 0.
        for y in given[first].T:
            p = wall @ y
            posterior = wall * y / p
            gain += p * prediction(posterior, f, given[last])
            info += p * np.sum(posterior * np.log(posterior/wall))
        assert abs(gain - total) < 1.e-13
        assert info <= cost + 1.e-13
    for b in range(3):
        prior = np.kron(cell[0][b], cell[1][b])
        channel = np.kron(ch[0][b], ch[1][b])
        weighted = prior[:, None] * channel
        cov = (weighted / weighted.sum(axis=0)) @ weighted.T - np.outer(prior, prior)
        gram = cov / np.sqrt(np.outer(prior, prior))
        assert np.linalg.eigvalsh(gram)[-1] <= rate + 1.e-12
    return 8


def check_row(seed):
    rng = np.random.default_rng(seed)
    count = 0
    for j in (2, 4, 6, 8):
        a = rng.uniform(.01, 1, (j, 5, 5))
        row = np.eye(5)
        holder = 1.
        for x in a:
            row = row @ x
            holder *= np.trace(np.linalg.matrix_power(x @ x.T, j//2))**(1/j)
        assert 0 <= np.trace(row) <= holder*(1+1.e-12)
        count += 1
    return count


if __name__ == "__main__":
    print(json.dumps({
        "rate_exponents": rate_test(),
        "conditional_sign_and_tensor_cases": sum(check_sparse_sign(s) for s in range(48)),
        "wall_information_and_prediction_checks": sum(check_walls(s) for s in range(48)),
        "even_row_trace_checks": sum(check_row(s) for s in range(48)),
        "scope": "Exact rates and finite numerical examples only. No Wilson pressure bound."
    }, indent=2))
