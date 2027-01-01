"""Check WILSON_SEPARATED_VARIANCE against explicit finite Gibbs transfers.

These models exercise algebraic identities and do not estimate the actual
four-dimensional Wilson quantities. Optional --write records the diagnostics.
"""

import os

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
import json
from pathlib import Path
import math
import numpy as np
import mpmath as mp
from scipy.optimize import brentq


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_separated_variance.json"


def close(x, y, tol=4e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def high_precision(F, beta, n, target, slope):
    # Repeat the trace differences and the failed regression at 80 decimals
    # in the original variables, independent of the double-precision eigensums.
    mp.mp.dps = 80
    d = F.shape[1]
    L = n // 2
    K, K1, K2 = [
        mp.matrix(
            [
                [
                    sum(mp.exp(mp.mpf(beta) * mp.mpf(z)) * mp.mpf(z) ** k for z in F[:, i, j])
                    for j in range(d)
                ]
                for i in range(d)
            ]
        )
        for k in range(3)
    ]
    sc = K[0, 0]
    K, K1, K2 = [B / sc for B in (K, K1, K2)]
    tr = lambda B: sum(B[i, i] for i in range(d))
    dot = lambda W, Z: tr(W.T * Z)
    p = [mp.eye(d)]
    a, b = mp.zeros(d), mp.zeros(d)
    vals = []
    for t in range(1, 2 * n + 1):
        b, a = b * K + 2 * a * K1 + p[-1] * K2, a * K + p[-1] * K1
        p.append(p[-1] * K)
        if t % n == 0:
            z = tr(p[t])
            vals.append([mp.log(z), tr(a) / z, tr(b) / z - (tr(a) / z) ** 2])
    R, x, xp = [2 * z - w for z, w in zip(*vals)]
    assert abs(R / target - 1) < mp.mpf("1e-10") and abs(x / slope - 1) < mp.mpf("1e-10")
    zn = tr(p[n])
    U = p[L] / mp.sqrt(zn)
    V = U - U**3 / mp.exp(-R)
    mu = vals[0][1] / n
    X, XX = K1 - mu * K, K2 - 2 * mu * K1 + mu**2 * K
    H = p[(L - 1) // 2] * X * p[L - 1 - (L - 1) // 2] / mp.sqrt(zn)
    H = H - dot(H, U) * U
    m = L - 1
    T = XX * p[m] + sum(2 * X * p[j - 1] * X * p[m - j] for j in range(1, m + 1))
    G = T / mp.sqrt(zn)
    G = G - dot(G, U) * U
    nu = dot(H, H)
    c = dot(H, G) / nu
    A = G - c * H
    B = V - H * (x / (2 * n * nu))
    rad = dot(A, A) * (mp.expm1(R / 2) - (x / (2 * n)) ** 2 / nu)

    def tail(t):
        expect = vals[t // n - 1][1] / t
        return sum(
            tr(K1 * p[j - 1] * K1 * p[t - j - 1]) / tr(p[t]) - expect**2 for j in range(m + 1, t - m)
        )

    actual = 2 * n * (dot(G, V) + (2 * m + 1) * (x / (2 * n)) ** 2 + tail(n) - tail(2 * n))
    assert abs(xp - actual) < mp.mpf("1e-65"), (xp, actual, xp-actual)
    assert rad >= dot(A, A) * dot(B, B) - mp.mpf("1e-65") and rad >= dot(A, B) ** 2
    rhs = (
        2
        * n
        * (c * x / (2 * n) + mp.sqrt(rad) + (2 * m + 1) * (x / (2 * n)) ** 2 + tail(n) - tail(2 * n))
    )
    assert xp < rhs
    return dict(
        zip(
            ("R", "slope", "curvature", "upper", "V_squared"),
            [mp.nstr(v, 15) for v in (R, x, xp, rhs, dot(V, V))],
        )
    )


def transfer(seed, d, beta, n):
    rng = np.random.default_rng(seed)
    # Each entry is a sum of exponentials of a scalar score, with a hidden step.
    # The diagonal Gram scores keep K positive as an operator at all beta >= 0.
    points = rng.uniform(-1, 1, (d, 3))
    off = rng.uniform(-0.8, 0.8, d)
    B = points @ points.T + off[:, None] + off[None, :]
    C = rng.normal(0, 0.35, (d, 2))
    F = np.stack((B, B + C @ C.T))
    # Match the exact symmetry of the model before lifting coefficients to 80 decimals.
    F = (F + F.swapaxes(1, 2)) / 2
    assert np.array_equal(F, F.swapaxes(1, 2))
    kernels = np.exp(beta * F)
    scale = np.linalg.eigvalsh(kernels.sum(0))[-1]
    kernels /= scale
    K = kernels.sum(0)
    K1 = (kernels * F).sum(0)
    K2 = (kernels * F**2).sum(0)
    assert min(np.linalg.eigvalsh(K)) >= -1e-13
    L = n // 2
    p = [np.eye(d)]
    a = np.zeros_like(K)
    b = np.zeros_like(K)
    log = []
    for t in range(1, 3 * n + 1):
        b = b @ K + 2 * a @ K1 + p[-1] @ K2
        a = a @ K + p[-1] @ K1
        p.append(p[-1] @ K)
        if t % n == 0:
            z = np.trace(p[t])
            first = np.trace(a) / z
            second = np.trace(b) / z - first**2
            log.append([math.log(z), first, second])
    R, x, xprime = 2 * np.array(log[0]) - np.array(log[1])
    # Direct subtraction loses R when the excited trace is below machine epsilon.
    # Form R and the diagonal score difference from excited weights instead.
    vals, W = np.linalg.eigh(K)
    rel = vals / vals[-1]
    probs = rel**n
    tail = probs[:-1].sum()
    tail2 = np.square(probs[:-1]).sum()
    stable = np.log1p((2 * tail + tail**2 - tail2) / (1 + tail2))
    close(stable, R)
    R = stable
    D = (W.T @ K1 @ W).diagonal()
    delta_weights = rel[:-1] ** (n - 1) / (1 + tail) - rel[:-1] ** (2 * n - 1) / (1 + tail2)
    deriv = 2 * n * np.dot(delta_weights, D[:-1] - rel[:-1] * D[-1]) / vals[-1]
    close(deriv, x)
    x = deriv
    mu = log[0][1] / n

    def cov(t):
        mean = log[t // n - 1][1] / t
        C = [np.trace(K2 @ p[t - 1]) / np.trace(p[t]) - mean**2]
        C.extend(
            np.trace(K1 @ p[i - 1] @ K1 @ p[t - i - 1]) / np.trace(p[t]) - mean**2
            for i in range(1, t)
        )
        close(t * sum(C), log[t // n - 1][2], 2e-8)
        assert min(C) > -1e-11
        assert max(np.diff(C[1 : t // 2 + 1])) < 1e-11
        return np.array(C)

    cov1, cov2 = cov(n), cov(2 * n)

    def dot(u, v):
        return np.sum(u * v)

    U = p[L] / math.sqrt(np.trace(p[n]))
    V = U - U @ U @ U / math.exp(-R)
    mixed = rel**L / np.sqrt(1 + tail) * (1 - probs * (1 + tail) / (1 + tail2))
    mixed[-1] = (tail2 - tail) / ((1 + tail2) * np.sqrt(1 + tail))
    corrected = (W * mixed) @ W.T
    close(corrected, V)
    V = corrected
    close(dot(U, V), 0)
    close(dot(V, V), np.trace(p[n]) * np.trace(p[3 * n]) / np.trace(p[2 * n]) ** 2 - 1)
    close(np.linalg.norm(U), 1)
    X = K1 - mu * K
    XX = K2 - 2 * mu * K1 + mu**2 * K
    H = p[(L - 1) // 2] @ X @ p[L - 1 - (L - 1) // 2] / math.sqrt(np.trace(p[n]))
    H -= dot(H, U) * U
    close(dot(H, V), x / (2 * n))
    nu = dot(H, H)
    if seed == 0 and d == 7 and beta == 0.3 and n == 24:
        transfer.stress = high_precision(F, beta, n, R, x)
    tested = 0
    for m in (1, L // 2, L - 1):
        cnt = 1 + 2 * m
        raw = XX @ p[m]
        for j in range(1, m + 1):
            raw += 2 * X @ p[j - 1] @ X @ p[m - j]
        s = (L - m - 1) // 2
        G = p[s] @ raw @ p[L - m - 1 - s] / math.sqrt(np.trace(p[n]))
        close(dot(G, U), cov1[0] + 2 * sum(cov1[1 : m + 1]))
        G -= dot(G, U) * U
        tail1 = sum(cov1[m + 1 : n - m])
        tail2 = sum(cov2[m + 1 : 2 * n - m])
        close(xprime, 2 * n * (dot(G, V) + cnt * (x / (2 * n)) ** 2 + tail1 - tail2), 2e-8)
        assert tail1 <= (n - cnt) * cov1[m + 1] + 1e-9
        assert tail2 >= (2 * n - cnt) * cov2[n] - 1e-9
        if nu == 0:
            continue
        c = dot(G, H) / nu
        E = dot(G - c * H, G - c * H)
        rad = E * (np.expm1(R / 2) - x**2 / (4 * n * n * nu))
        assert rad > -1e-15
        rhs = c * x + cnt * x**2 / (2 * n) + 2 * n * (math.sqrt(max(rad, 0)) + tail1 - tail2)
        assert xprime <= rhs + 3e-8, (
            seed,
            d,
            beta,
            n,
            m,
            R,
            x,
            xprime,
            rhs,
            nu,
            c,
            E,
            rad,
            dot(G, V),
            dot(H, V),
            dot(V, V),
        )
        tested += 1
    return int(x > 1e-9), int(x < -1e-9), tested


def crossings(J):
    # Positive nonmonotone slope. The lower envelope at large negative x is exp(x).
    f = lambda u: math.exp(u) * (1 + 0.49 * math.sin(7 * u))
    df = lambda u: f(u) + math.exp(u) * 0.49 * 7 * math.cos(7 * u)
    g = lambda u: math.exp(u) * (1 + 0.49 * (math.sin(7 * u) - 7 * math.cos(7 * u)) / 50)
    b = 1.0
    B = -(2**J) * 2
    y = 0.0
    M = g(0.0)
    assert (y - B) * b * 2 ** (-J) > M
    grid = np.linspace(-J - 5, y, (J + 6) * 500)
    vals = np.array([f(z) for z in grid])

    # Start with the *last* bottom hit. Find the first upper hit within
    # that increasing-function interval for each successively higher band.
    def hit(level, j):
        return brentq(lambda t: f(t) - level, grid[j], grid[j + 1])

    start = np.flatnonzero(vals <= b * 2 ** (-J))[-1]
    maxratio = 0
    cost = 0
    for i in range(J):
        hi = b * 2 ** (-i)
        right = start + np.flatnonzero(vals[start:] >= hi)[0]
        v = hit(hi, right - 1)
        j = np.flatnonzero(vals[:right] <= hi * 0.5)[-1]
        u = hit(hi * 0.5, j)
        cost += g(v) - g(u)
        maxratio = max(maxratio, max(df(x) / f(x) ** 2 for x in np.linspace(u, v, 401)) / (1 + i))
    H = sum(1 / k for k in range(1, J + 1))
    assert cost <= M + 1e-10 and maxratio >= math.log(2) * H / M
    return dict(
        bands=J, spent=float("%.10g" % cost), forced_ratio=float("%.10g" % (math.log(2) * H / M))
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    items = [
        transfer(seed, d, beta, n)
        for seed in range(8)
        for d in [3, 4, 7]
        for beta in [0.05, 0.3, 0.8, 1.1]
        for n in (16, 18, 24)
    ]
    inc, dec, reg = map(int, np.sum(items, axis=0))
    assert inc > 0 and dec > 0 and reg > 100
    record = dict(
        scope="Toy Gibbs transfers and scalar crossing checks only",
        rings=len(items),
        stress_case=transfer.stress,
        identities=3 * len(items),
        regressions=reg,
        positive=inc,
        negative=dec,
        bands=[crossings(j) for j in (2, 5, 12, 20)],
    )
    if args.write:
        OUT.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    else:
        assert record == json.loads(OUT.read_text())
    print(record)


if __name__ == "__main__":
    main()
