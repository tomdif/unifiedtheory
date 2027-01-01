"""Finite checks of the endpoint and short-moment bounds for a transfer.

Uses independent differentiation by matrix products in high precision for
the nearly pure case. Additional models vary eigenvectors and include
degeneracies. The finite tests make no Wilson spectral assumption.
"""

from math import comb
from pathlib import Path
import json, os

for key in ["VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[key] = "1"
import numpy as np
import mpmath as mp

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_short_moments.json"
mp.mp.dps = 85


def model():
    rng = np.random.default_rng(0)
    points = rng.uniform(-1, 1, (7, 3))
    off = rng.uniform(-0.8, 0.8, 7)
    B = points @ points.T + off[:, None] + off[None, :]
    C = rng.normal(0, 0.35, (7, 2))
    F = np.stack((B, B + C @ C.T))
    F = (F + F.swapaxes(1, 2)) / 2
    return [
        mp.matrix(
            [
                [
                    sum(mp.exp(mp.mpf(0.3) * mp.mpf(z)) * mp.mpf(z) ** k for z in F[:, i, j])
                    for j in range(7)
                ]
                for i in range(7)
            ]
        )
        for k in range(3)
    ]


def trace(M):
    return sum(M[i, i] for i in range(M.rows))


def differentiate(mats, n):
    K, X, Y = mats
    Z = mp.eye(K.rows)
    a = mp.zeros(K.rows)
    b = mp.zeros(K.rows)
    vals = []
    for j in range(1, 2 * n + 1):
        Z, a, b = Z * K, a * K + Z * X, b * K + 2 * a * X + Z * Y
        if j % n == 0:
            z = trace(Z)
            x = trace(a) / z
            vals.append([mp.log(z), x, trace(b) / z - x * x])
    return [2 * a - b for a, b in zip(*vals)]


def centered(mats):
    r, V = mp.eigsy(mats[0])
    top = r[r.rows - 1]
    W = mp.matrix([[V[i, V.cols - 1 - j] for j in range(V.cols)] for i in range(V.rows)])
    K = mp.diag([r[r.rows - 1 - i] / top for i in range(r.rows)])
    X = W.T * mats[1] * W / top
    Y = W.T * mats[2] * W / top
    a = X[0, 0]
    return [K, X - a * K, Y - 2 * a * X + (2 * a * a - Y[0, 0]) * K]


def operator_norm(M):
    return max(abs(x) for x in mp.eigsy(M, eigvals_only=True))


def kernel(r, y, t):
    return sum(r ** (t - 2 - k) * y**k for k in range(t - 1))


def cheb_row(k):
    return [mp.mpf(1 if j == 0 else 2) * comb(2 * k, k - j) / 4**k for j in range(k + 1)]


def certificate(mats, n, count, rho, rank, degree):
    K, X, Y = mats
    u = operator_norm(X)
    v = operator_norm(Y)
    P = range(count)
    hs = range(count, K.rows)
    assert rho >= max(K[i, i] for i in hs)
    r = [K[i, i] for i in P]

    def z(t):
        return sum(x**t for x in r)

    def one(t):
        h = rank
        e = sum(K[i, i] ** h for i in hs) * rho ** (t - 2 - h)
        a = sum(X[i, i] * r[i] ** (t - 1) for i in P) / z(t)
        A = e * (rho * u + rho**2 * abs(a)) / z(t)
        b = (
            sum(Y[i, i] * r[i] ** (t - 1) for i in P)
            + sum(X[i, j] ** 2 * kernel(r[i], r[j], t) for i in P for j in P)
        ) / z(t)
        W = v + 2 * (t - 1) * u * u
        err = e * (rho * v + 2 * (t - 1) * u * u) / z(t) + e * rho**2 * W * (z(t - 2) + e) / z(t) ** 2
        return a, A, b, err + t * A * (2 * abs(a) + A)

    a, A, b, B = one(n)
    c, C, d, D = one(2 * n)
    hess = b - d - n * a * a + 2 * n * c * c
    low = 2 * n * hess
    tail = 0
    nterms = 2 * n - 1
    table = [cheb_row(k) for k in range(nterms)]
    for i in P:
        w = [
            ((r[i] ** (n - 2 - k) / z(n)) if k < n - 1 else 0) - r[i] ** (2 * n - 2 - k) / z(2 * n)
            for k in range(nterms)
        ]
        co = [sum(w[k] * rho**k * table[k][j] for k in range(j, nterms)) for j in range(nterms)]
        x = mp.matrix([X[i, j] for j in hs])
        H = mp.diag([2 * K[j, j] / rho - 1 for j in hs])
        v0 = x
        v1 = H * x
        for j in range(degree + 1):
            hess += 2 * co[j] * mp.fdot(v0, x)
            v0, v1 = v1, 2 * H * v1 - v0
        tail += 2 * mp.fdot(x, x) * sum(abs(value) for value in co[degree + 1 :])
    return [
        2 * mp.log(z(n)) - mp.log(z(2 * n)),
        2 * n * (a - c),
        2 * n * hess,
        2 * n * (A + C),
        2 * n * (B + D),
        2 * n * tail,
        low,
    ]


def stress():
    mats = model()
    n = 24
    exact = differentiate(mats, n)
    test = centered(mats)
    other = differentiate(test, n)
    assert max(abs(x - y) for x, y in zip(exact, other)) < mp.mpf("1e-74")
    out = []
    for count, rho in [(2, ".102"), (3, ".08"), (4, ".026")]:
        for deg in [0, 1, 2, 4, 6, 8, 12, 16]:
            R, x, h, A, B, T, low = certificate(test, n, count, mp.mpf(rho), 0, deg)
            assert abs(x - exact[1]) <= A and abs(h - exact[2]) <= B + T
            out.append(
                {
                    "rank": count,
                    "rho": rho,
                    "degree": deg,
                    "d1_error_bound": mp.nstr(A, 9),
                    "Rpp": mp.nstr(h, 22),
                    "retained_only": mp.nstr(low, 18),
                    "omitted_state_bound": mp.nstr(B, 9),
                    "moment_tail_bound": mp.nstr(T, 9),
                    "abs_error": mp.nstr(abs(h - exact[2]), 8),
                    "relative_bound": mp.nstr((B + T) / abs(exact[2]), 9),
                }
            )
    return {"direct": list(map(lambda z: mp.nstr(z, 30), exact)), "tests": out}


def additional():
    rng = np.random.default_rng(7110)
    count = 0
    worst = 0
    for d in (5, 9):
        for case in range(6):
            r = np.sort(rng.uniform(0.03, 0.91, d))[::-1]
            r[0] = 1
            if case % 2 == 0:
                r[2] = r[1]
            if case % 3 == 0:
                r[-1] = 0
            deriv = []
            for _ in range(2):
                U = rng.normal(size=(d, d))
                U = (U + U.T) / 2
                U[0, 0] = 0
                deriv.append(mp.matrix(U.tolist()))
            test = [mp.diag(list(map(mp.mpf, r))), *deriv]
            n = 10 + case
            exact = differentiate(test, n)
            for c in (1, 3):
                rho = mp.mpf(r[c])
                for deg in (1, 4, 2 * n - 2):
                    R, x, h, A, B, T, low = certificate(test, n, c, rho, n // 2, deg)
                    assert abs(x - exact[1]) <= A and abs(h - exact[2]) <= B + T
                    worst = max(worst, float(abs(h - exact[2]) / (B + T)))
                    count += 1
    return {"models": 12, "tests": count, "max_error_fraction": worst}


def main():
    data = {"precision_decimal": mp.mp.dps, "seven_state": stress(), "additional": additional()}
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(data["seven_state"]["direct"])
    for row in data["seven_state"]["tests"]:
        if row["rank"] == 3 and row["degree"] in (0, 6, 12, 16):
            print(row)
    print(data["additional"])


if __name__ == "__main__":
    main()
