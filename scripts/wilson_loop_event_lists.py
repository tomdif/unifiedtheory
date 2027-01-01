"""Enumerate rectangle lists on small alphabets. Check the deterministic message."""
import argparse
from collections import Counter
import json
from math import exp, log
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_loop_event_lists.json"
TOL = 2.e-10


def rounded(x):
    return round(float(x), 9)


def entropy(p):
    r = p[p > 0.]
    return -float(r@np.log(r))


def mi(xy):
    return entropy(xy.sum(axis=0))+entropy(xy.sum(axis=1))-entropy(xy)


def score(p, channel, alpha, beta):
    law = p[:, :, None]*channel
    assert np.max(np.abs(law.sum(axis=2)-p)) < TOL
    return (alpha*mi(law.sum(axis=1))+beta*mi(law.sum(axis=0))
            -mi(law.reshape((p.size, -1))))


def rectangles(p, alpha, beta):
    def sets(size):
        return np.array([[(i >> k) & 1 for k in range(size)]
                         for i in range(1, 2**size)], dtype=float)
    x, y = sets(p.shape[0]), sets(p.shape[1])
    masks = np.einsum("ij,kl->ikjl", x, y).reshape(-1, p.size)
    costs = np.outer((x@p.sum(axis=1))**alpha, (y@p.sum(axis=0))**beta)
    return masks, costs.ravel()


def exhaustive_union(p, masks, costs, h, counts):
    # Each subset of the Cartesian product gets the minimum total cost of
    # rectangles whose union is exactly this subset. Use every rectangle.
    n = len(p)
    codes = (masks@(2**np.arange(n))).astype(int)
    price = np.full(2**n, np.inf)
    price[0] = 0
    for code, cost in zip(codes, costs):
        old = price.copy()
        np.minimum.at(price, np.arange(2**n) | code, old+cost)
    assert np.isfinite(price).all()
    mass = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1)@p
    for t in (.025, .08, .15, .25, .5, 1., 2., 4., 8.):
        actual = np.max(mass[price <= exp(-t)])
        assert np.sum(p[h > t]) <= actual+TOL
        assert actual <= np.sum(p[h > t/2])+exp(-t/2)+TOL
        counts["maximum_cover_tests"] += 1
    counts["unions_enumerated"] += len(price)


def model(p, alpha, beta, rng, counts):
    p = p/p.sum()
    assert p.min() > 0
    masks, costs = rectangles(p, alpha, beta)
    flat = p.ravel()
    active = np.ones(flat.size, dtype=bool)
    h = np.zeros_like(flat)
    selected = np.zeros_like(flat, dtype=int)
    steps = 0
    ratio = float("inf")
    while True:
        all_ratios = (masks@(flat*active))/costs
        j = np.argmax(all_ratios)
        assert all_ratios[j] <= ratio+TOL
        ratio = all_ratios[j]
        if ratio <= 1.+1.e-13:
            break
        steps += 1
        block = active & (masks[j] > 0)
        assert block.any()
        h[block] = log(ratio)
        selected[block] = steps
        active[block] = False
    for t in np.unique(h):
        assert np.max((masks@(flat*(h <= t)))/costs) <= exp(t)+TOL
    weights = np.exp(-h)/(1+h)**2
    assert np.max(masks@(flat*weights)/costs) <= 2+TOL
    mean = float(h@flat)
    u = np.eye(steps+1)[selected].reshape(p.shape+(steps+1,))
    det = score(p, u, alpha, beta)
    assert det >= mean-1/exp(1)-TOL
    assert det <= (alpha+beta-1)*mi(p)+TOL
    c = max(alpha, beta)
    for tau in (.05, .4, .85):
        reduced = score(p, u, alpha*(1-tau), beta*(1-tau))
        assert reduced <= mean+2*log(1+mean)+log(2/tau**2)+TOL
        if det > 0:
            assert det <= reduced+tau*c*mi(p)/(1-c)+TOL
            counts["positive_witness_comparisons"] += 1
        for _ in range(6):
            channel = rng.exponential(size=p.shape+(4,))**5
            channel /= channel.sum(axis=2)[:, :, None]
            test = score(p, channel, alpha, beta)
            shrunk = score(p, channel, alpha*(1-tau), beta*(1-tau))
            assert shrunk <= mean+2*log(1+mean)+log(2/tau**2)+TOL
            if test >= 0:
                assert test <= shrunk+tau*c*mi(p)/(1-c)+TOL
            assert test <= (alpha+beta-1)*mi(p)+TOL
            counts["random_channels"] += 1
    if p.size <= 9:
        exhaustive_union(flat, masks, costs, h, counts)
    counts["distributions"] += 1
    counts["rectangles"] += len(costs)
    counts["selected_events"] += steps
    return dict(side=len(p), exponents=[rounded(alpha), rounded(beta)], steps=steps,
                information=rounded(mi(p)), greedy_mean=rounded(mean), witness=rounded(det))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    rng = np.random.default_rng(183122)
    counts = Counter()
    records = []
    for n in (2, 3, 4, 5):
        families = [np.ones((n, n)), np.eye(n)+.0001,
                    rng.exponential(size=(n, n))**3, rng.exponential(size=(n, n))**7]
        for p in families:
            for alpha, beta in ((.5, 5/6), (.66, .66), (.92, .71)):
                records.append(model(p, alpha, beta, rng, counts))
    result = {"scope": "Finite positive arrays only. No estimate of large Wilson event lists.",
              "counts": counts, "examples": records}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if options.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
