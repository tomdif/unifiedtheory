"""Controls for conditional stars of parallel Wilson links. No global gap test."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_parallel_link_checks.json"


def unit(x):
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def near(a, b):
    assert np.max(np.abs(np.asarray(a)-np.asarray(b))) < 2e-10


def pins(counts, rng):
    # At fixed time, transverse links are the identity.
    # Check all actual incident plaquettes by enumerating the spatial edges.
    e = np.eye(3, dtype=int)
    a = np.eye(4)
    z = (0, 0, 0)
    free = [z]+[tuple(i) for i in e]
    ex = {}
    target = -a[:3].sum(axis=0)/sqrt(2)
    for j in range(3):
        q = unit(a[(j+1) % 3]-a[(j+2) % 3])
        ex[tuple(-e[j])] = target/3+sqrt(5/6)*q
        ex[tuple(2*e[j])] = a[j]
        for k in range(3):
            if j != k:
                ex[tuple(e[j]+e[k])] = a[3]
                ex[tuple(e[j]-e[k])] = -a[3]
    near(np.linalg.norm(list(ex.values()), axis=-1), 1.)
    assert not (set(free) & set(ex))
    edges = {tuple(sorted([x, tuple(np.asarray(x)+s*axis)]))
             for axis, s, x in product(e, (-1, 1), free)}
    assert len(edges) == 21
    internal = {edge for edge in edges if set(edge) <= set(free)}
    assert len(internal) == 3 and all(z in edge for edge in internal)
    for i, x in enumerate(free):
        field = sum(ex[y] for edge in edges if x in edge for y in edge if y in ex)
        near(field, target if i == 0 else a[i-1])
        counts["reconstructed_fields"] += 1
    spins = unit(rng.standard_normal((256, 4, 4)))
    vals = dict(ex)
    vals.update({k: spins[:, j] for j, k in enumerate(free)})
    exact = sum(np.sum(vals[x]*vals[y], axis=-1) for x, y in edges)
    u, v = spins[:, 0], spins[:, 1:]
    near(exact, u@target+np.sum((u[:, None, :]+a[:3])*v, axis=(1, 2)))
    counts["plaquette_objectives"] = len(u)
    for sign in (-1, 1):
        x = sign*a[3]
        y = unit(a[:3]+x)
        near(x@target+np.sum((a[:3]+x)*y), 3*sqrt(2))
        counts["maxima"] += 1
    # Bound the worse of the two conditional hemisphere maxima.
    field = v.sum(axis=1)+target
    best = np.linalg.norm(field, axis=1)
    boundary = np.linalg.norm(field[:, :3], axis=1)
    plus = np.where(field[:, 3] >= 0, best, boundary)
    minus = np.where(field[:, 3] <= 0, best, boundary)
    near(np.minimum(plus, minus), boundary)
    assert np.all(boundary+np.sum(v*a[:3], axis=(1, 2)) <= 3*sqrt(2)-3/25)
    counts["hemisphere_minima"] += len(v)
    coords = np.linspace(-1, 1, 2001)
    loss = sqrt(2)+coords/sqrt(2)-np.sqrt(2+2*coords)
    near(loss, (np.sqrt(1+coords)-1)**2/sqrt(2))
    assert np.all(loss+1e-12 >= (3/25)*coords**2)
    counts["barrier_points"] = len(coords)


def disk(counts, rng):
    x, y = [unit(rng.standard_normal((4000, 2)))*np.sqrt(rng.random((4000, 1)))
            for _ in range(2)]
    v = y-x
    for t in [0.0001, 0.01, 0.2, 0.5, 0.8, 0.99, 0.9999]:
        z = x+t*v
        r = np.sqrt(1-np.sum(z*z, axis=1))
        h = t*(1-t)
        d2 = np.sum(v*v, axis=1)+(np.sum(v*z, axis=1)/r)**2
        assert np.all(d2*h <= 1)
        assert np.all(4*h*h*d2 <= r*r)
        assert np.all(2*h**1.5*d2 <= r)
        counts["lifted_chords"] += len(r)
    for t in np.linspace(0, 5, 101):
        s = np.linspace(-1, 1, 101)
        r = np.sqrt(1+t*t+2*t*s)
        diff = r-(1+t*s if t <= 1 else t+s)
        bound = t*t/2 if t <= 1 else 1/(2*t)
        assert min(diff) >= -1e-13 and max(diff) <= bound+1e-13
        counts["leaf_chords"] += len(s)


def price(counts):
    for k in range(300):
        p = Q(k, 100)
        assert 4*(Q(6, 10)+p/(10*(5-p))) < 6-p
        counts["stationary_thresholds"] += 1
    for p in map(Q, [1, 2, Q(29, 10), Q(299, 100), 3]):
        for j in range(1001):
            cost = p+(12-p)*j/1000
            assert 2*p*(5-p/3) <= 2*cost*(5-cost/3)
            counts["price_ratios"] += 1
    # A strict cutoff is essential at the endpoint of this estimate.
    assert 4*(Q(6, 10)+Q(3, 20)) == 3
    counts["endpoint_equality"] += 1


def limiting_gaps(counts):
    result = {}
    for m in range(1, 7):
        h = 6*np.eye(m+1)
        h[0, 1:] = h[1:, 0] = -1
        cov = np.linalg.inv(h)
        rho = cov[0, 1:].sum()/sqrt(cov[0, 0]*cov[1:, 1:].sum())
        near(rho, sqrt(m)/6)
        near(np.linalg.eigvalsh(h/6)[0], 1-rho)
        result[str(m)] = {"conditional_gap_limit": round(1-rho, 10),
                          "moment_orders_strictly_below": str(Q(24, m-2))
                          if m > 2 else "infinity"}
        counts["gaussian_precisions"] += 1
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rng = np.random.default_rng(30122026)
    pins(counts, rng)
    disk(counts, rng)
    price(counts)
    output = {"counts": counts, "by_leaf_count": limiting_gaps(counts),
              "scope": "Finite checks of geometry, algebra and Gaussian limits only."}
    record = json.dumps(output, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
