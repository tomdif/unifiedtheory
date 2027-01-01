"""Finite controls for translation averaging and a noisy record of local signs."""
import argparse
from collections import Counter
from itertools import product
import json
from math import log
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_invariant_product_checks.json"


def near(x, y):
    assert np.max(np.abs(np.asarray(x)-np.asarray(y))) < 2e-10


def geometry(counts):
    # One projected axis of the bad-tuple argument. Enumerate all ordered
    # four-tuples and shifts, without any generic-position convention.
    record = []
    for p in (5, 8, 11):
        coords = np.asarray(list(product(range(p), repeat=4)))
        diag = np.eye(8, dtype=int)*p
        remote = local = 0
        for h in range(p):
            x = np.hstack([coords, (coords+h) % p])
            dist = np.abs(x[:, :, None]-x[:, None, :])
            dist = np.minimum(dist, p-dist)+diag
            keep = dist.min(axis=2).max(axis=1) <= 1
            counts["coordinate_tuples_with_shift"] += len(keep)
            if min(h, p-h) <= 1:
                local += int(keep.sum())
                continue
            remote += int(keep.sum())
            match = (dist[keep].reshape(-1, 2, 4, 2, 4) <= 1).any(axis=(1, 3))
            assert (match.sum(axis=2) >= 1).all()
            assert not np.diagonal(match, axis1=1, axis2=2).any()
            # Boolean transitive closure counts the components.
            reach = match | np.eye(4, dtype=bool)
            for i in range(4):
                reach |= reach[:, :, i, None] & reach[:, None, i, :]
            assert (np.tril(reach, -1).any(axis=2).sum(axis=1) >= 2).all()
        record.append(dict(period=p, remote=remote, local=local))
    return record


def entropy(p):
    v = p[p > 0]
    return float(-v@np.log(v))


def model(n, beta, time, counts):
    x = np.array(list(product((-1., 1.), repeat=n)))
    m = len(x)
    mu = np.exp(beta*np.sum(x*np.roll(x, -1, axis=1), axis=1))
    mu /= mu.sum()
    root = np.sqrt(mu)
    idx = np.arange(m)
    q = []
    for i in range(n):
        y = idx ^ (1 << i)
        p = np.zeros((m, m))
        p[idx, idx] = mu/(mu+mu[y])
        p[idx, y] = root*root[y]/(mu+mu[y])
        q.append(np.eye(m)-p)
    h = sum(q)
    w, v = np.linalg.eigh(h)
    heat = (v*np.exp(-time*w))@v.T
    joint = heat*np.outer(root, root)
    near(joint.sum(axis=1), mu)
    assert joint.min() > -1e-12
    # Real differences on all translates. Use a dihedral invariant projection.
    g = (x-np.roll(x, 1, axis=1))/2
    a = np.zeros((m, m))
    orbit = []
    for s in (x, x[:, ::-1]):
        for j in range(n):
            z = np.roll(s, j, axis=1)
            perm = ((z+1)/2)@(2**np.arange(n-1, -1, -1))
            u = np.eye(m)[perm.astype(int)]
            orbit.append(u)
            a += u/(2*n)
            near(u@heat, heat@u)
    near(a@a, a)
    near(a.T, a)
    for k in (2, 4):
        tuples = np.asarray(list(product(range(n), repeat=k)))
        vectors = np.prod(g[:, tuples], axis=-1)*root[:, None]
        columns = a@vectors
        lhs = np.sum(columns*(heat@columns))/n**k
        rhs = lower = 0.
        for u in orbit:
            overlap = g@(u@g).T/n
            rhs += np.sum(joint*overlap**k)/(2*n)
            lower += np.sum(joint*overlap)**k/(2*n)
        near(lhs, rhs)
        assert rhs >= lower-1e-11
        assert lower >= np.sum(joint*np.outer(g[:, 0], g[:, 0]))**k/(2*n)-1e-11
        counts["projected_jensen"] += 1
    # Invariant resolvent with a non-invariant projection between the two copies.
    p = np.eye(m)-q[0]
    j = np.linalg.inv(np.eye(m)+h)
    k = a@p@j@p@a
    for degree in range(4):
        # A bounded probe in the invariant subspace.
        f = a@np.sin(idx*(1+degree))*root
        loss = (np.eye(m)-a@p)@(j@f)
        near(f@(j-k)@f, 2*f@(np.eye(m)-p)@j@f-
             f@(np.eye(m)-p)@j@(np.eye(m)-p)@f)
        assert loss@loss <= np.linalg.norm(j@f)**2+1e-10
        counts["projection_checks"] += 1
    # U is a conditionally independent bit array. Prediction uses the full final state.
    signs = np.prod((1+g[:, None, :]*x[None, :, :])/2, axis=-1)
    near(signs.sum(axis=1), 1)
    prob = mu@signs
    joint_u = signs.T@joint
    info = entropy(prob)+entropy(mu)-entropy(joint_u.ravel())
    deficit = n*log(2)-entropy(prob)
    estimate = (heat@(g*root[:, None]))/root[:, None]
    prediction = np.sum(mu[:, None]*estimate**2)/n
    assert prediction <= 2*(info+deficit)/n+1e-10
    near(prediction, np.linalg.norm(heat@(g[:, 0]*root))**2)
    counts["information_predictions"] += 1
    return dict(size=n, time=time, coupling=beta, predicted_square=round(float(prediction), 10),
                bit_information=round(info, 10), entropy_deficit=round(deficit, 10))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    records = [model(n, b, t, counts) for n, b, t in product((4, 6), (.15, .8), (.3, 2.))]
    result = {"scope": "Finite sign models and projected geometry only.",
              "counts": counts, "geometry": geometry(counts), "examples": records}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
