"""Finite tests for weighted heat and a boundary change in an interacting ring."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_tapered_heat_checks.json"


def near(x, y, atol=1e-10):
    assert np.max(np.abs(np.asarray(x)-np.asarray(y))) <= atol


def projections(size, coupling):
    # The signs give a finite reversible nearest-neighbor model.
    states = np.asarray(list(product((-1., 1.), repeat=size)))
    count = len(states)
    mu = np.exp(coupling*np.sum(states*np.roll(states, 1, axis=1), axis=1))
    mu /= mu.sum()
    root = np.sqrt(mu)
    residuals = []
    indices = np.arange(count)
    for i in range(size):
        flip = indices ^ (1 << (size-1-i))
        kernel = np.zeros((count, count))
        kernel[indices, indices] = mu/(mu+mu[flip])
        kernel[indices, flip] = root*root[flip]/(mu+mu[flip])
        q = np.eye(count)-kernel
        near(q@q, q)
        near(q@root, 0.)
        for j in range(i):
            if 1 < i-j < size-1:
                near(q@residuals[j], residuals[j]@q)
        residuals.append(q)
    return np.stack(residuals), root*states[:, 0]


def semigroup(h):
    x, u = np.linalg.eigh(h)
    assert x.min() > -1e-9
    return lambda t: (u*np.exp(-t*x))@u.T


def weighted(count, q, rng):
    for _ in range(100):
        a = rng.random(len(q))
        w = rng.random(len(q))
        f = rng.standard_normal(q.shape[1])
        f /= np.linalg.norm(f)
        g = q@f
        m = g@g.T
        wprime = -2*((a*w*w)@g)@(a@g)
        b = (w[:, None]-w[None, :])**2
        source = ((a*w)@g)@((a*w)@g)
        near(wprime, -2*source-np.sum(np.outer(a, a)*b*m))
        adj = np.roll(np.eye(len(q)), 1, axis=0)
        adj += adj.T
        budget = np.sum(a*np.diag(m)*((adj*b)@a))
        assert wprime+2*source <= budget+1e-10
        count["weighted_identities"] += 1


def compare(count, q, f, distance, coupling):
    d = np.minimum(np.arange(len(q)), len(q)-np.arange(len(q)))
    rates = (d < distance).astype(float)
    h, k = q.sum(axis=0), np.tensordot(rates, q, axes=1)
    x = y = f
    first_vec = first_scalar = None
    for m in range(1, 2*distance+3):
        x, y = h@x, k@y
        if np.linalg.norm(x-y) > 1e-9 and first_vec is None:
            first_vec = m
        if abs(f@(x-y)) > 1e-9 and first_scalar is None:
            first_scalar = m
    assert first_vec == distance+1
    assert first_scalar == 2*distance+1
    # Compare direct heat difference with the integral of the perturbed source.
    t = .7
    full, stopped = semigroup(h), semigroup(k)
    left = (full(t)-stopped(t))@f
    nodes, weights = np.polynomial.legendre.leggauss(18)
    right = np.zeros_like(f)
    for u, w in zip(nodes, weights):
        s = (u+1)*t/2
        right += w*t/2*stopped(t-s)@(k-h)@full(s)@f
    near(left, right)
    count["duhamel_integrals"] += 1
    base = np.maximum(1-d/distance, 0.)**4
    assert np.all(base <= rates)
    for a in (.001, .01, .2, .75):
        ht = np.tensordot(base+a*(1-base), q, axes=1)
        delta = h-np.tensordot(base, q, axes=1)
        eps = 1e-5
        ht_heat = semigroup(ht)
        diff = (semigroup(ht+eps*delta)(t)-semigroup(ht-eps*delta)(t))/(2*eps)
        rhs = 0.
        for u, w in zip(nodes, weights):
            s = (u+1)*t/2
            rhs -= w*t/2*(ht_heat(t-s)@f)@delta@(ht_heat(s)@f)
        near(f@diff@f, rhs, 5e-9)
        count["parameter_derivatives"] += 1
    return dict(distance=int(distance), coupling=coupling, vector_order=first_vec,
                scalar_order=first_scalar, heat_error=round(float(np.linalg.norm(left)), 11),
                pairing_error=round(abs(float(f@left)), 11))


def endpoint(count, rng):
    for u in np.geomspace(1e-12, 1., 19):
        x = np.r_[np.zeros(50), rng.random(950)**4]
        y = np.minimum(1., x+rng.random(len(x))*min(u/4, .1))
        v, w = x**4, y**4
        a = v+u*(1-v)
        b = w+u*(1-w)
        assert np.all(b <= 2*a)
        p, t = u*(1-v)/a, u*(1-w)/b
        near(a*(1-p), v)
        near(p-t, u*(w-v)/(a*b))
        assert np.all(np.sqrt(b)*abs(p-t) <= 8*u**.25*(y-x)+1e-14)
        count["quartic_edges"] += len(x)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    count = Counter()
    rng = np.random.default_rng(30122617)
    endpoint(count, rng)
    records = []
    for b in (.25, .8):
        q, f = projections(7, b)
        weighted(count, q, rng)
        for r in (1, 2, 3):
            records.append(compare(count, q, f, r, b))
    result = {"counts": count, "rings": records,
              "scope": "Reversible sign rings and rate inequalities. No Wilson or continuum simulation."}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
