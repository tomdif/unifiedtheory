"""Finite controls for WILSON_ARC_CALIBRATION.md and WILSON_FILTER_CALIBRATION.md.

All transfer examples are small symmetric matrices, not Wilson data.
"""

import argparse
import itertools
import json
from pathlib import Path

from flint import arb, ctx
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_arc_calibration.json"


def centered_norm(p):
    x = np.sqrt(p.sum(axis=1))
    y = np.sqrt(p.sum(axis=0))
    mask_x = x > 0
    mask_y = y > 0
    h = np.outer(x[mask_x], y[mask_y])
    return np.linalg.svd(p[np.ix_(mask_x, mask_y)] / h - h, compute_uv=False)[0]


def pair(powers, l, d, n):
    # Rows (u,v) at t=0,l. Columns (x,y) at t=N-d,l+d, in this order.
    return np.einsum(
        "uv,vy,xy,xu->uvxy", powers[l], powers[d], powers[n - l - 2 * d], powers[d]
    ).reshape(powers[0].size, -1) / np.trace(powers[n])


def check_matrix(T, n, brute):
    N = T.shape[0]
    powers = [np.eye(N)]
    for i in range(n):
        powers.append(powers[-1] @ T)
    count = 0
    if brute:
        states = np.array(list(itertools.product(range(N), repeat=n)))
        probs = T[states, np.roll(states, -1, axis=1)].prod(axis=1)
        probs /= probs.sum()
    h = [1.0]
    for d in range(1, n // 2 + 1):
        norms = []
        for l in range(n - 2 * d + 1):
            p = pair(powers, l, d, n)
            assert abs(p.sum() - 1) < 1e-12 and p.min() >= 0
            norms.append(centered_norm(p))
            if brute:
                q = np.zeros_like(p)
                np.add.at(
                    q,
                    (N * states[:, 0] + states[:, l], N * states[:, n - d] + states[:, l + d]),
                    probs,
                )
                assert np.max(abs(p - q)) < 4e-14
                # Entire arcs agree with their endpoint compression in norm.
                cols = [
                    (states[:, a:b] @ N ** np.arange(b - a))
                    for a, b in ((0, l + 1), (l + d, n - d + 1))
                ]
                u = np.zeros((N ** (l + 1), N ** (n - l - 2 * d + 1)))
                np.add.at(u, tuple(cols), probs)
                assert abs(centered_norm(u) - norms[-1]) < 1e-11
            count += 1
        h.append(max(norms))
        assert max(abs(x - y) for x, y in zip(norms, norms[::-1])) < 1e-12
    prods = 0
    for s in range(1, len(h)):
        for t in range(1, len(h) - s):
            assert h[s + t] <= h[s] * h[t] + 5e-12
            prods += 1
    return count, prods


def check_filter(T, n, rng):
    # A general one-tick reading on the ordered endpoints.
    x, U = np.linalg.eigh(T)
    assert x.min() > 1e-7
    powers = [np.linalg.matrix_power(T, k) for k in range(n + 1)]
    A = T * rng.uniform(-1, 1, T.shape)
    A -= T * np.trace(A @ powers[n - 1]) / np.trace(powers[n])
    a = U.T @ A @ U
    y = x[:, None] / x[None, :]
    wt = a**2 * x[None, :] ** (n - 2) / np.trace(powers[n])

    def C(t):
        return np.trace(A.T @ powers[t] @ A @ powers[n - 2 - t]) / np.trace(powers[n])

    for t in range(n - 1):
        assert abs(C(t) - (wt * y**t).sum()) < 1e-12
    poly = [0.25, -0.85, 0.55]
    py = np.polynomial.polynomial.polyval(y, poly)
    for t in range(n - 5):
        shifted = sum(p * q * C(t + i + j) for i, p in enumerate(poly) for j, q in enumerate(poly))
        assert abs(shifted - (py**2 * wt * y**t).sum()) < 1e-12
    return n - 5


def controls():
    rng = np.random.default_rng(3125971)
    pairs = full = prods = polys = 0
    for i in range(42):
        size = 2 if i < 5 else 3 + i % 4
        n = 8 if i < 5 else 14 + 2 * (i % 6)
        H = rng.uniform(0.04, 1.2, (size, size))
        T = H @ H.T + np.diag(rng.uniform(0.5, 4.5, size))
        T /= np.linalg.norm(T, 2)
        p, c = check_matrix(T, n, i < 5)
        pairs += p
        prods += c
        if i < 5:
            full += p
        polys += check_filter(T, n, rng)
    return dict(
        cycles=42,
        endpoint_pairs=pairs,
        full_arc_enumerations=full,
        collar_products=prods,
        polynomial_shifts=polys,
    )


def floor(x):
    return int(x.lower().floor().unique_fmpz())


def budgets(bits):
    ctx.prec = bits
    L = arb(2).log()
    rates = []
    for D in (1024, 4096, 65536):
        n = 2 * D**2
        # Illustrative b cap D^2. It eventually dominates each C D^(28/15).
        X = ((n // 2 - 1) // D) * L - 2 * arb(6 * n * (2 * n) ** 3 * D**2).log()
        assert X > 11
        rate = (X - arb(301) / 100) * D / n
        assert 0 < rate < L / 2
        rates.append(dict(D=D, n=n, rate_floor_1e8=floor(rate * 10**8)))
    B = arb(1) / 8
    a = (1 - (1 - 4 * B).sqrt()) / 2
    assert a < arb(1) / 4 and (1 - a) ** 2 > a
    rows = []
    # Rare-event cycle at lambda=(3/4)^(1/D).
    for D in [16, 256, 4096, 65536]:
        N = 8 * D**2
        p = (-arb(D).sqrt()).exp()
        u = arb(3) / 4
        tail = u ** (N // D)
        m = (p + (1 - p) * tail) / (1 + tail)
        tw = (p + u * (1 - p)) * (p + (tail / u) * (1 - p)) / (1 + tail)
        rho = (tw - m * m) / (m * (1 - m))
        assert rho > arb(1) / 2
        upper = N * (p + tail)
        rows.append(
            dict(
                D=D,
                rho_floor_1e8=floor(rho * 10**8),
                log2_union_upper=1 + int((upper.log() / L).upper().floor().unique_fmpz()),
            )
        )
    return dict(rate_examples_b_at_most_D_squared=rates, rare_cycle=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    b = budgets(192)
    assert b == budgets(320)
    line = json.dumps(dict(arithmetic=b, control=controls()), sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(line)
    else:
        assert OUT.read_text() == line
    print(line, end="")
