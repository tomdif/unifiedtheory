#!/usr/bin/env python3
"""Reconstruct a round seed using its shuffled order alone, then extend it.

Input orientation is past[i, j] = (j strictly precedes i). The inference
and generation interfaces take no validation labels or latent coordinates.
The accepted seed model is a uniform static round slab, 0 < T <= pi.
"""
import itertools
import json
import math
import os
from pathlib import Path

for var in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS",
            "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
import numpy as np
import scipy
from scipy.optimize import brentq, isotonic_regression
from scipy.integrate import quad
from scipy.special import betainc
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from scipy.sparse.linalg import eigsh
from scipy.stats import rankdata


def ordering_fraction(t):
    if t < 0.01:
        # Taylor through t^7, avoids cancellation at the lower endpoint
        return (t**3/15 - 2*t**5/315 + t**7/2835)/np.pi
    return (t**3/3 - t/2 + np.sin(2*t)/4)/(np.pi*t*t)


def unit_rows(x):
    size = np.linalg.norm(x, axis=1)
    if np.any(size < 1e-12):
        raise ValueError("unresolved spatial direction")
    return x/size[:, None]


def directions(rng, n, dim):
    return unit_rows(rng.standard_normal((n, dim)))


def spectrum(past):
    """No dimension, duration, time labels, or angular coordinates supplied."""
    n = len(past)
    h = past.sum(axis=1, dtype=np.int64) - past.sum(axis=0, dtype=np.int64)
    rank = (rankdata(h, method="average")-.5)/n
    # An isotonic fit on all distinct rank gaps. Midranks are half-integers.
    r = np.rint(2*n*rank).astype(np.int32)
    gaps = r[:, None] - r
    np.abs(gaps, out=gaps)
    C = past | past.T
    freq = float(C.sum())/(n*(n-1))
    count = np.bincount(gaps.ravel())
    count[0] -= n  # omit the diagonal
    hits = np.bincount(gaps[C], minlength=len(count))
    keep = count > 0
    g = np.zeros(len(count))
    g[keep] = isotonic_regression(hits[keep]/count[keep], weights=count[keep]).x
    B = g[gaps]
    del gaps
    B *= -1.
    B += C
    del C
    B /= n
    vals, vec = eigsh(B, k=10, which="LA", tol=1.e-9,
                      v0=np.random.default_rng(711).normal(size=n))
    return rank, freq, vals[::-1], vec[:, ::-1]


def infer_dimension(vals, n):
    # Resolution of the eigenvalue cluster. A failed diagnostic abstains.
    gaps = (vals[:8] - vals[1:9])/max(1.e-12, vals[0])
    large = np.flatnonzero(gaps > 1.5/math.log(n+1))
    if not len(large) or large[0] == 0:
        return None
    return int(large[0])+1


def calibrate(f, dim):
    # dim is ambient Euclidean dimension. Sphere dimension is dim - 1.
    if f <= 0:
        raise ValueError("no relations for duration calibration")
    def fraction(t):
        if dim == 4:
            return ordering_fraction(t)
        a = (dim-1)/2
        return quad(lambda u: 2*(1-u)*betainc(a, a, math.sin(t*u/2)**2),
                    0, 1, epsabs=1.e-11)[0]
    target = min(f, fraction(np.pi))
    return brentq(lambda t: fraction(t)-target, 0., np.pi)


def fit(past, dim=None):
    rank, f, vals, vec = spectrum(past)
    if dim is None:
        dim = infer_dimension(vals, len(past))
    if dim is None or vals[dim-1] <= 0 or vals[dim-1]-vals[dim] < 1.e-10:
        raise ValueError("unresolved spatial subspace")
    T = calibrate(f, dim)
    return T, T*rank, unit_rows(vec[:, :dim]), vals


def cone(tnew, wnew, told, wold):
    dt = tnew[:, None] - told
    return (dt > 0) & ((dt > np.pi) | ((wnew @ wold.T) > np.cos(dt)))


def repair(packed_past, raw):
    """Inclusion-least closest downset by bipartite matching.
    Requires a transitive order (all strict ancestors, not just covers).
    """
    pos = np.flatnonzero(raw)
    bad = packed_past[pos] & ~np.packbits(raw)
    conflict = np.any(bad, axis=1)
    if not conflict.any():
        return raw.copy()
    pos = pos[conflict]
    A = np.unpackbits(bad[conflict], axis=1, count=len(raw)).astype(bool)
    neg = np.flatnonzero(A.any(axis=0))
    A = np.ascontiguousarray(A[:, neg])
    match = maximum_bipartite_matching(csr_matrix(A), perm_type="column")
    left = match == -1
    while True:
        right = A[left].any(axis=0)
        more = (~left) & right[match]  # unmatched entries are already in left
        if not more.any():
            break
        left |= more
    assert not np.any(right & ~np.isin(np.arange(len(neg)), match))
    out = raw.copy()
    out[pos], out[neg] = left, right
    assert int((raw != out).sum()) == int((match >= 0).sum())
    return out


def extend(past, fitted, m, rng):
    """Quantile clock, fresh independent directions, and exact downset repair."""
    T, t, w, _ = fitted
    q = T*(1 + (np.arange(m)+.5)/len(past))
    v = directions(rng, m, w.shape[1])
    raw = cone(q, v, t, w)
    packed = np.packbits(past, axis=1)
    cross = np.array([repair(packed, row) for row in raw])
    late = cone(q, v, q, v)
    return q, v, raw, cross, late


def assert_valid(past, cross, late):
    """Check every two-step path using OR of packed strict ancestor rows."""
    n = len(past)
    all_rows = np.block([[past, np.zeros((n, len(late)), bool)], [cross, late]])
    assert not np.diag(all_rows).any() and not (all_rows & all_rows.T).any()
    rows = np.packbits(all_rows, axis=1)
    for i in range(n, len(all_rows)):
        ancestors = np.bitwise_or.reduce(rows[all_rows[i]], axis=0)
        assert not np.any(ancestors & ~rows[i])


def selfcheck():
    # All orders in one natural labeling on four vertices, all 16 masks.
    n = 4
    universe = np.asarray(list(itertools.product((False, True), repeat=n)))
    total = 0
    for bits in itertools.product((False, True), repeat=6):
        p = np.zeros((n, n), dtype=bool)
        p[np.tril_indices(n, -1)] = bits
        if np.any((p @ p) & ~p):
            continue
        ideals = universe[~np.any((universe @ p) & ~universe, axis=1)]
        out = np.array([repair(np.packbits(p, axis=1), x) for x in universe])
        for x, ans in zip(universe, out):
            d = (ideals != x).sum(axis=1)
            assert np.array_equal(ans, np.all(ideals[d == d.min()], axis=0))
            assert np.all((ideals != ans).sum(axis=1) <= 2*d)
            total += 1
        for x, ans in zip(universe, out):
            assert not np.any(ans & ~out[~np.any(x & ~universe, axis=1)])
    assert total == 640
    return total


def joint_benchmark(t, w, T, rho, pred, control, rng, periodic=None):
    # Two independent continuations. No alignment, matching of new events,
    # or shared random directions between generated and validation blocks.
    m, n = pred.shape
    def draw():
        times = rng.uniform(T, (1+rho)*T, m)
        if periodic is not None:
            return periodic(times, rng.uniform(-np.pi,np.pi,(m,3)), t, w)
        return cone(times, directions(rng, m, w.shape[1]), t, w)
    pairs = rng.integers(0, n, size=(2, 4096))
    idx = pairs[0] != pairs[1]
    i, j = pairs[:, idx]
    def joint(x):
        return (x[:, i] & x[:, j]).mean(axis=0)
    a, b = joint(draw()), joint(draw())
    c, d = joint(pred), joint(control)
    def rmse(y):
        return float(np.sqrt(np.mean((a-y)**2)))
    return dict(pairs=len(i), generated=rmse(c), independent_reference=rmse(b),
                matched_shuffle=rmse(d))


def stats(truth, pred):
    diff = (truth != pred)
    fp, fn = int(np.sum(diff & pred)), int(np.sum(diff & truth))
    tp = int(np.sum(pred & truth))
    return dict(wrong=fp+fn, pairs=int(truth.size), error=float(diff.mean()),
                precision=tp/max(1, tp+fp), recall=tp/max(1, tp+fn),
                iou=tp/max(1, tp+fp+fn), true_frac=float(truth.mean()),
                output_frac=float(pred.mean()))


def sample(n, T, dim, seed):
    rng = np.random.default_rng(seed)
    t = rng.uniform(0, T, size=n)  # exchangeably labeled, unsorted
    w = directions(rng, n, dim)
    return cone(t, w, t, w), t, w


def dim_info(vals):
    gaps = vals[:8] - vals[1:9]
    return dict(leading=vals.tolist(), largest_gap_after=int(np.argmax(gaps))+1,
                gap_four=float(gaps[3]), gap_four_relative=float(gaps[3]/vals[3]))


def evaluate(n, T, seed, rho=.5, fixed=None):
    p, t, w = sample(n, T, 4, seed)
    model = fit(p, fixed)
    m = round(n*rho)
    q, v, raw, pred, late = extend(p, model, m, np.random.default_rng(seed+10000))
    assert_valid(p, pred, late)
    # The first access to the validation coordinates since creating p.
    est, th, wh, vals = model
    U, _, Vh = np.linalg.svd(wh.T @ w)
    rot = U @ Vh
    ang = np.arccos(np.clip(np.sum((wh @ rot)*w, axis=1), -1, 1))
    rng = np.random.default_rng(seed+20000)
    future = np.sort(rng.uniform(T, T*(1+rho), m))
    truth = cone(future, v @ rot, t, w)
    actual_late = cone(future, v @ rot, future, v @ rot)
    null = cone(q, v, th, rng.permutation(wh))
    # Preserve the repaired counts in each row, shuffle events within narrow
    # predicted-time strata. This stronger baseline retains the time profile.
    order = np.argsort(th)
    perm = np.arange(n)
    for inds in np.array_split(order, 32):
        perm[inds] = rng.permutation(inds)
    control = pred[:, perm]
    assert np.array_equal(control.sum(axis=1), pred.sum(axis=1))
    tri = np.tril_indices(m, -1)
    changed = int((pred != raw).sum())
    pre, post = stats(truth, raw), stats(truth, pred)
    assert post["wrong"] <= 2*pre["wrong"]
    return dict(n=n, m=m, seed=seed, T=T, estimate=float(est),
                assumed_dimension=fixed, detected=infer_dimension(vals, n),
                time_mae=float(np.abs(th-t).mean()), angle_mean_deg=float(np.degrees(ang.mean())),
                angle_p90_deg=float(np.degrees(np.quantile(ang, .9))),
                **dim_info(vals), raw=pre, projected=post,
                new_pairs=stats(actual_late[tri], late[tri]),
                shuffled_space=stats(truth, null), matched_shuffle=stats(truth, control),
                independent_joint=joint_benchmark(t, w, T, rho, pred, control, rng),
                changed=changed, nonideal_rows=int(np.any(pred != raw, axis=1).sum()),
                invalid_transitive_triples=0)


def dcheck(n, T, dim, seed):
    p, t, w = sample(n, T, dim, seed)
    rank, f, vals, vec = spectrum(p)
    d = infer_dimension(vals, n)
    return dict(n=n, T=T, actual=dim, detected=d, seed=seed, frequency=f,
                estimate=calibrate(f, d) if d else None, **dim_info(vals))


def run():
    data = dict(numpy=np.__version__, scipy=scipy.__version__, selfcheck_masks=selfcheck())
    results = []
    for n in (512, 1024, 2048, 4096):
        for s in range(5):
            row = evaluate(n, 2.1, 61900+n+s)
            print(n, row["seed"], row["detected"], row["projected"]["error"],
                  row["independent_joint"], flush=True)
            results.append(row)
    data["round"] = results
    data["dimension_checks"] = [dcheck(2048, T, d, 85000+s)
        for T, d in [(2.1,d) for d in range(2,7)] + [(t,4) for t in (.7,1.05,1.5,2.7)]
        for s in range(5)]
    return data


def save(data, name):
    path = Path(__file__).resolve().parents[1]/"data"/(name+".json")
    path.write_text(json.dumps(data, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    save(run(), "intrinsic_light_cone")
