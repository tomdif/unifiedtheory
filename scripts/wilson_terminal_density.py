"""Independent finite checks of the terminal measurement calculations.

Analytic comparisons and the limit theorems are not formalized by this script.
Use python3 -B scripts/wilson_terminal_density.py with optional --write.
"""

import os

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import math
from pathlib import Path
import json
from itertools import product, combinations
from fractions import Fraction
import argparse
import numpy as np
from scipy.linalg import eigh
import mpmath as mp

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_terminal_density.json"


def close(x, y, tol=1e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def mul(a, b):
    return np.r_[
        a[0] * b[0] - np.dot(a[1:], b[1:]), a[0] * b[1:] + b[0] * a[1:] + np.cross(a[1:], b[1:])
    ]


def rev(a):
    return np.r_[a[0], -a[1:]]


def face(U, x, i, j, move):
    return mul(mul(U[x, i], U[move(x, i), j]), rev(mul(U[x, j], U[move(x, j), i])))


def sample_gauge(seed, shape):
    rng = np.random.default_rng(seed)

    def unit():
        q = rng.normal(size=4)
        return q / np.linalg.norm(q)

    V = list(product(*(range(i) for i in shape)))

    def move(x, i):
        return tuple((t + (k == i)) % shape[k] for k, t in enumerate(x))

    links = [(x, i) for x in V for i in range(4)]
    tree = {}
    seam = {}
    for x, i in links:
        if x[i] == shape[i] - 1:
            seam[x, i] = i
        y = move(x, i)
        if y[i] and sum(y[i + 1 :]) == 0:
            tree[y] = (x, i)
    assert len(tree) == len(V) - 1
    z = np.array([1.0, 0, 0, 0])
    R = [unit() for _ in range(4)]
    U = {p: R[p[1]] if p in seam else z for p in links}
    J = max(np.linalg.norm(mul(a, b) - mul(b, a)) for a, b in combinations(R, 2))
    Q = max(2 * np.linalg.norm(np.cross(a[1:], b[1:])) for a, b in combinations(R, 2))
    close(J, Q)
    P = [(x, i, j) for x in V for i, j in combinations(range(4), 2)]
    close(max(np.linalg.norm(face(U, x, i, j, move) - z) for x, i, j in P), J)
    G = {x: unit() for x in V}
    G[V[0]] = z
    W = {(x, i): mul(mul(rev(G[x]), U[x, i]), G[move(x, i)]) for x, i in links}
    A = {V[0]: z}
    for y in V[1:]:
        x, i = tree[y]
        A[y] = mul(A[x], W[x, i])
    for x, i in links:
        close(mul(mul(A[x], W[x, i]), rev(A[move(x, i)])), U[x, i])
    rep = [next(k for k in seam if k[1] == i) for i in range(4)]
    freed = [p for p in links if p not in tree.values() and p not in rep]
    assert len(freed) == 3 * (len(V) - 1)
    # Additive differential after eliminating these exact tree and period coordinates.
    curl = np.zeros((len(P), len(freed)))
    for l, (x, i, j) in enumerate(P):
        for v, r in [((x, i), 1), ((x, j), -1), ((move(x, i), j), 1), ((move(x, j), i), -1)]:
            if v in freed:
                curl[l, freed.index(v)] += r
    assert np.linalg.matrix_rank(curl) == len(freed)
    return dict(shape=list(shape), links=len(links), free=len(freed), faces=len(P))


def widths():
    rng = np.random.default_rng(451)
    rows = []
    for a, b, n in [(0, 3, 15), (5, 7, 16), (1, 6, 21), (1, 10, 21), (0, 0, 17)]:
        p = rng.uniform(0.1, 0.6, (7, 7))
        K = p @ p.T + np.diag(rng.uniform(0.1, 0.8, 7))
        vals, V = eigh(K)
        K = K / vals[-1]
        vals = vals / vals[-1]

        def ins(length):
            return np.linalg.matrix_power(K, length) * rng.uniform(-1, 1, (7, 7))

        J = ins(a)
        W = ins(b)
        T = (V.T @ J @ V) * (V.T @ W @ V).T / np.trace(np.linalg.matrix_power(K, n))
        l = n - a - b
        largest = 0.0
        for u in np.linspace(0, l, 257):
            x = T * (vals ** (l - u))[:, None] * (vals**u)[None, :]
            assert np.sum(np.abs(x)) <= 1 + 1e-11
            if 0 < u < l:
                dv = abs(np.sum(x * np.log(vals[None, :] / vals[:, None])))
                ratio = dv * math.e / (1 / u + 1 / (l - u))
                assert ratio < 1.0
                largest = max(largest, ratio)
        for s in range(1, l):
            real = np.trace(J @ np.linalg.matrix_power(K, s) @ W @ np.linalg.matrix_power(K, l - s))
            val = np.sum(T * (vals ** (l - s))[:, None] * (vals**s)[None, :])
            close(real / np.trace(np.linalg.matrix_power(K, n)), val)
        rows.append(dict(a=a, b=b, N=n, largest_ratio=float("%.8g" % largest)))
    return rows


def coefficients():
    # Evaluate the 3-point cumulant and the first convolution term
    # without numerical subtraction at machine precision.
    beta = sum(Fraction((-1) ** k * math.comb(3, k), 4 + k) for k in range(4))
    assert beta == Fraction(1, 140)
    mp.mp.dps = 110
    pi = mp.pi
    A = mp.mpf(2)
    D = (8 * pi / 3) / (2 * (2 * pi) ** 3)
    assert mp.almosteq(D, 1 / (6 * pi**2))
    quad = mp.quad(lambda x: 6 * A ** (-5) * (D * x**3) * (D * (1 - x) ** 3), [0, 1])
    assert mp.almosteq(quad, 1 / (840 * pi**4 * A**5))
    evidence = []
    for T in (5, 20, 1000):
        r = 1 / (pi**2 * T**4)
        x, y, z = 2 * r / A, 2 * r / A, 2 * r / (16 * A)
        Q = mp.matrix([[1, x, z], [x, 1, y], [z, y, 1]])
        cumulant = (
            mp.det(Q) ** (-mp.mpf(3) / 2)
            + 2
            - sum((1 - a * a) ** (-mp.mpf(3) / 2) for a in (x, y, z))
        )
        assert cumulant < 0
        evidence.append(mp.nstr(-cumulant / (3 * x * y * z), 16))
    assert abs(float(evidence[-1]) - 1) < 1e-10
    return dict(beta_integral=str(beta), density_scale_A2=mp.nstr(quad, 22), triple_relative=evidence)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    result = dict(
        scope="Finite algebra and numerical checks, excluding analytic Wilson estimates",
        tori=[
            sample_gauge(90 + i, shape)
            for i, shape in enumerate([(2, 2, 2, 2), (3, 2, 4, 2), (3, 3, 3, 3)])
        ],
        widths=widths(),
        series=coefficients(),
    )
    if args.write:
        OUT.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    else:
        assert json.loads(OUT.read_text()) == result
    print("checked global gauges and free ranks on 3 tori, 5 transfer pairs and scalar coefficients")


if __name__ == "__main__":
    main()
