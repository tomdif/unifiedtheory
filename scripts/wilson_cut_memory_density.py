"""Check alternating cut updates by enumeration of positive two-state rings."""
import argparse
from collections import Counter
from itertools import product
import json
from math import log
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_cut_memory_density.json"
TOL = 2e-10


def near(left, right):
    assert np.max(np.abs(np.asarray(left)-np.asarray(right))) < TOL


def relative_entropy(p, q):
    near(p.sum(), 1)
    near(q.sum(), 1)
    assert np.min(p) >= 0
    active = p > 0
    assert np.min(q[active]) > 0
    answer = float(p[active]@np.log(p[active]/q[active]))
    assert answer >= -TOL
    return max(answer, 0.)


def rounded(x):
    return round(float(x), 9)


def ring(n, rho, a, counts):
    # K is one cut spacing. Counting measure on each sign is used throughout.
    q = np.array([[1+rho, 1-rho], [1-rho, 1+rho]])/2
    k = np.linalg.matrix_power(q, a)
    k2 = k@k
    z = 1+rho**(n*a)
    near(np.trace(np.linalg.matrix_power(k, n)), z)
    x = np.asarray(list(product(range(2), repeat=n)))
    m = n//2
    codes = 2**np.arange(m-1, -1, -1)
    even, odd = x[:, ::2]@codes, x[:, 1::2]@codes
    edge = k[x, np.roll(x, -1, axis=1)]
    skip = k2[x, np.roll(x, -2, axis=1)]
    weight = edge.prod(axis=1)/z
    near(weight.sum(), 1)
    counts["configurations"] += len(x)
    p = np.zeros((2**m, 2**m))
    p[even, odd] = weight
    pi, nu = p.sum(axis=1), p.sum(axis=0)
    draw_odd, draw_even = p/pi[:, None], p.T/nu[:, None]
    bridges = edge*np.roll(edge, -1, axis=1)/skip
    near(draw_odd[even, odd], bridges[:, ::2].prod(axis=1))
    near(draw_even[odd, even], bridges[:, 1::2].prod(axis=1))
    transition = draw_odd@draw_even
    equilibrium = pi[:, None]*transition
    near(equilibrium, equilibrium.T)
    near(transition.sum(axis=1), 1)
    root = np.sqrt(pi)
    spec = np.linalg.eigvalsh(equilibrium/np.outer(root, root))
    assert spec[0] >= -TOL and spec[-1] < 1+TOL
    cross = relative_entropy(p, np.outer(pi, nu))
    near(cross, log(z)+n*(weight@(np.log(edge[:, 0])-np.log(skip[:, 0]))))
    pressure = n*log(np.trace(k))-log(z)
    assert cross <= pressure+TOL
    # F uses both parities. Compare conditioning by direct Bayes and by T^j E.
    spin = 2*x-1
    f = spin[:, ::2]*spin[:, 1::2]
    g = (f-2*np.roll(f, -1, axis=1)+np.roll(f, -2, axis=1))/4
    eg = np.stack([np.bincount(even, weights=weight*col)/pi for col in g.T], axis=1)
    words = np.asarray(list(product((-1, 1), repeat=m)))
    coin = np.prod((1+g[:, :, None]*words.T[None, :, :])/2, axis=1)
    near(coin.sum(axis=1), 1)
    law = weight@coin
    deficit = relative_entropy(law, np.full_like(law, 2.**(-m)))
    baseline = np.outer(pi, pi)
    previous = cross
    previous_diagonal = None
    rows = []
    for j in range(1, 5):
        tj = np.linalg.matrix_power(transition, j)
        pair = pi[:, None]*tj
        next_pair = pair@transition
        info = relative_entropy(pair, baseline)
        assert info <= previous+TOL
        previous = info
        # Direct conditional mutual information for the stationary triple.
        triple = pair[:, :, None]*transition[None, :, :]
        cond_product = next_pair[:, None, :]*equilibrium[None, :, :]/pi[None, None, :]
        drop = relative_entropy(triple, cond_product)
        near(drop, info-relative_entropy(next_pair, baseline))
        trace = np.trace(tj@tj)
        near(trace, np.sum(pair**2/baseline))
        near(trace, np.sum(spec**(2*j)))
        assert info <= log(trace)+TOL
        density = pair/baseline
        diagonal = np.diag(density)
        assert diagonal.min() >= 1-TOL
        assert np.max(density**2-np.outer(diagonal, diagonal)) < TOL
        if previous_diagonal is not None:
            assert np.max(diagonal-previous_diagonal) < TOL
        previous_diagonal = diagonal
        log_density = np.log(density)
        log_diagonal = float(pi@np.log(diagonal))
        moment = float(pi@np.sqrt(diagonal))
        assert info <= log_diagonal+TOL
        double_diagonal = np.diag(tj@tj)/pi
        near(double_diagonal, (density**2)@pi)
        near(pi@double_diagonal, trace)
        double_log = float(pi@np.log(double_diagonal))
        assert info <= double_log+TOL and double_log <= log(trace)+TOL
        assert double_log <= log_diagonal+TOL
        assert np.sum(pair*np.sqrt(density)) <= pi@np.sqrt(double_diagonal)+TOL
        assert np.sum(pair*np.sqrt(density)) <= moment+TOL
        assert 2*log(moment) <= pressure+TOL
        near(np.sum(pair*np.exp(-log_density)), 1)
        for threshold in (0., pressure/4, pressure, pressure+1):
            tail = pair[log_density > threshold].sum()
            assert tail <= np.exp((pressure-threshold)/2)+TOL
            assert info <= threshold+max(0., pressure+3-threshold)*tail+2*np.exp(-1.5)+TOL
            counts["tail_thresholds"] += 1
        full_final = weight[:, None]*tj[even]
        prediction = (full_final.T@g)/pi[:, None]
        near(prediction, tj@eg)
        squares = pi@prediction**2
        near(squares, squares[0])
        bit_info = relative_entropy(coin.T@full_final, np.outer(law, pi))
        assert bit_info <= info+TOL
        assert m*squares[0]/2 <= deficit+bit_info+TOL
        counts["conditional_losses"] += 1
        counts["bit_predictions"] += m
        rows.append(dict(sweep=j, information=rounded(info), loss=rounded(drop),
                         log_return=rounded(log(trace)), mean_log_double_return=rounded(double_log),
                         twice_log_half_moment=rounded(2*log(moment)), bit_information=rounded(bit_info),
                         prediction_square=rounded(squares[0])))
    counts["rings"] += 1
    return dict(cuts=n, spacing=a, rho=rho, pressure_bound=rounded(pressure),
                parity_information=rounded(cross), bit_deficit=rounded(deficit), sweep_tests=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rows = [ring(n, rho, a, counts)
            for n, rho, a in product((4, 6, 8, 10), (.20, .65, .94), (1, 2))]
    result = {"scope": "Enumeration of two-state rings only. No Wilson scaling conclusion.",
              "counts": counts, "examples": rows}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
