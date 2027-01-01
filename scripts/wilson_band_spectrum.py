"""Finite heat spectra on measured bands. Exact counterexamples and seeded replays."""

from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import numpy as np


def spec(A):
    v, u = np.linalg.eigh((A + A.T) / 2)
    return v[::-1], u[:, ::-1]


def power(A, t):
    v, u = spec(A)
    return (u * np.maximum(v, 0) ** t) @ u.T


def counterexamples():
    a = Q(1, 1000)
    c = Q(9, 10)
    p = [1 - a, a]
    q = [[(1 - c) * p[i] * p[j] + (c * p[i] if i == j else Q(0)) for j in range(2)] for i in range(2)]
    tv = sum(abs(q[i][j] - p[i] * p[j]) for i in range(2) for j in range(2)) / 2
    assert tv == 2 * c * a * (1 - a) == Q(8991, 5000000)
    assert (q[1][1] - a * a) / (a * (1 - a)) == c
    assert q[0][0] * q[1][1] > q[0][1] ** 2
    M = np.sqrt(np.array(q, dtype=float))
    for s in (1, 2, 3, 11, 52):
        P = power(M, 1 / s)
        assert np.min(P) > 0
        assert np.max(abs(np.linalg.matrix_power(P, s) ** 2 - np.asarray(q, dtype=float))) < 1e-12
    P = np.ones((1, 1))
    for lam in [1 / 20] * 4 + [999 / 1000]:
        P = np.kron(P, np.array([[1 + lam, 1 - lam], [1 - lam, 1 + lam]]) / 2)
    first = np.stack([1.0 - 2 * ((np.arange(32) >> j) & 1) for j in range(1, 5)], axis=1)
    H = first.T @ P @ first / 32
    assert abs(spec(P)[0][1] - 0.999) < 1e-12
    assert np.max(abs(H - np.eye(4) * 0.05)) < 1e-12
    return {"rho": str(c), "variation": str(tv), "monitored": 0.05, "full": 0.999}


def check(rng, d, a, w, mode):
    X = rng.exponential(size=(d, d))
    X = X @ X.T
    X = X / np.linalg.eigvalsh(X)[-1]
    # Vary the spectral scale independently of the period.
    S = power(X, float(rng.uniform(0.00002, 0.4)) / a)
    ground = spec(S)[1][:, 0]
    if ground.sum() < 0:
        ground *= -1
    if np.min(S) <= 0:
        # Generic fractional powers need not preserve entrywise positivity.
        # A stochastic embedding by uniformization always does.
        S = np.eye(d) + float(rng.uniform(0.00002, 0.4)) / a * (X - np.eye(d))
    assert np.min(S) > 0 and np.min(ground) > 0
    pi = ground**2
    K = S * ground[None, :] / ground[:, None]
    assert np.max(abs(K.sum(axis=1) - 1)) < 1e-10
    # The row (i, j, l) observes one band center and its two flanking cuts.
    indices = np.indices((d, d, d)).reshape(3, -1).T
    i, j, l = indices.T
    A = np.linalg.matrix_power(K, w)
    D = np.linalg.matrix_power(K, a - 2 * w) / pi
    ref = pi[i] * A[i, j] * A[i, l]
    D1 = D[np.ix_(l, j)]
    z = np.trace(np.linalg.matrix_power(S, 2 * a))
    u = max(1.0, np.trace(np.linalg.matrix_power(S, 2 * a - 4 * w)) / z)
    raw = ref[:, None] * ref[None, :] * D1 * D1.T / z
    assert abs(raw.sum() - 1) < 1e-10
    if mode == 0:
        em = np.eye(d)[i]
    elif mode == 1:
        em = np.eye(d)[l]
    elif mode == 2:
        em = np.eye(d)[(2 * i + j + 3 * l) % d] * 0.999 + np.full((len(i), d), 0.001 / d)
    elif mode == 3:
        em = np.eye(d + 1)[i] * 0.995 + np.full((len(i), d + 1), 0.005 / (d + 1))
    else:
        em = rng.exponential(size=(len(i), d - 1))
        em /= em.sum(axis=1, keepdims=True)
    h = em.shape[1]
    channel = (np.eye(d)[i, :, None] * em[:, None, :]).reshape(len(i), d * h)
    p = channel.T @ raw @ channel
    q = p.reshape(d, h, d, h).sum(axis=(0, 2))
    L = (ref @ channel).reshape(d, h) / pi[:, None]
    kap = p.sum(axis=1).reshape(d, h) / q.sum(axis=1)[None, :]
    I = np.sqrt(L.ravel())[:, None] * np.repeat(np.eye(d), h, axis=0)
    J = np.sqrt(kap.ravel())[:, None] * np.tile(np.eye(h), (d, 1))
    assert np.max(abs(I.T @ I - np.eye(d))) < 1e-10
    assert np.max(abs(J.T @ J - np.eye(h))) < 1e-10
    M = np.sqrt(q)
    cut = np.linalg.matrix_power(S, a)
    fwd = I @ cut @ I.T / np.sqrt(z)
    rev = J @ M @ J.T
    H = np.sqrt(p)
    delta = np.sum(abs(p - rev**2)) / 2
    err = np.linalg.norm(fwd - rev)
    width = np.sqrt(2 * (1 - 1 / u))
    eps = width + np.sqrt(2 * delta)
    assert np.linalg.norm(H - fwd) <= width + 3e-7
    assert err <= eps + 5e-7
    assert z <= h / (1 - delta) ** 2 + 1e-9
    r = spec(cut)[0] / np.sqrt(z)
    val = spec(M)[0]
    s = np.maximum(val, 0.0)
    padded = np.pad(r, (0, max(0, h - d))) - np.pad(s, (0, max(0, d - h)))
    assert padded @ padded + np.minimum(val, 0.0) @ np.minimum(val, 0.0) <= err**2 + 1e-9
    cp = power(M, 1) / s[0]
    e0 = np.sqrt(z) * (1 + 1 / s[0]) * eps
    for t in (1, 1.3, 2, 2.8, 5):
        diff = I @ power(cut, t) @ I.T - J @ power(cp, t) @ J.T
        assert np.linalg.norm(diff) <= t * e0 + 2e-8
        if t >= 2:
            assert (
                sum(np.linalg.svd(diff, compute_uv=False))
                <= t / 2 * (np.sqrt(z) + 1 / s[0]) * e0 + 2e-8
            )
    obs = rng.uniform(-1, 1, size=(3, d))
    times = [1, 1.5, 2.0]
    left = np.trace(np.linalg.multi_dot([f[:, None] * power(cut, t) for f, t in zip(obs, times)]))
    right = np.trace(
        np.linalg.multi_dot([(f @ kap)[:, None] * power(cp, t) for f, t in zip(obs, times)])
    )
    assert abs(left - right) <= max(np.sqrt(z), 1 / s[0]) * e0 * sum(times) + 1e-8
    return dict(
        d=d,
        a=a,
        w=w,
        mode=mode,
        z=float(z),
        delta=float(delta),
        width=float(width),
        hs=float(err),
        budget=float(eps),
        true_ratio=float(r[1] / r[0]),
        recovered_ratio=float(s[1] / s[0]),
        smallest=float(val[-1]),
        insertion_error=float(abs(left - right)),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(2512261)
    results = [
        check(rng, d, a, w, mode)
        for d in (3, 4, 5)
        for a, w in ((2, 0), (4, 1), (12, 3), (31, 2), (80, 1), (500, 1), (3200, 2))
        for mode in range(5)
        for _ in range(2)
    ]
    exact = [r for r in results if r["mode"] == 0]
    obj = dict(
        counterexamples=counterexamples(),
        n=len(results),
        direct_max_error=max(abs(r["true_ratio"] - r["recovered_ratio"]) for r in exact),
        negative=sum(int(r["smallest"] < -1e-10) for r in results),
        examples=[
            min(results, key=lambda r: r["smallest"]),
            min([r for r in results if r["mode"] == 1 and r["w"] > 0], key=lambda r: r["budget"]),
            max(results, key=lambda r: r["insertion_error"]),
        ],
    )
    t = json.dumps(obj, indent=2) + "\n"
    if args.out:
        args.out.write_text(t)
    print(t, end="")


if __name__ == "__main__":
    main()
