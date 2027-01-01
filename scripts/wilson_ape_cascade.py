"""Flat-grid tests for WILSON_APE_CASCADE and WILSON_PIN_CASCADE.

First verify all connector identities as integer stencils. Then compare a
two-step full-grid tree minimization against a separate momentum calculation.
No interacting Wilson-law estimate is obtained by floating point arithmetic.
"""

import os

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from pathlib import Path
import json
import numpy as np

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_ape_cascade.json"
AX = range(4)
O = (0,) * 4
CORNERS = list(product((0, 1), repeat=4))
CHOICES = {"ape2": ((4, 1, 0), 10, 4.0), "sym19": ((40, 4, 3), 136, 19.0)}


def step(x, i, d=1):
    return tuple(a + (i == j) * d for j, a in enumerate(x))


def paths(w, mu):
    for r, amt in enumerate(w):
        if not amt:
            continue
        for axes in permutations([a for a in AX if a != mu], r):
            for signs in product((-1, 1), repeat=r):
                detour = list(zip(axes, signs))
                yield amt, detour + [(mu, 1)] * 2 + [(a, -s) for a, s in detour[::-1]]


def walk(x, seq):
    for i, d in seq:
        if d < 0:
            x = step(x, i, -1)
        yield x, i, d
        if d > 0:
            x = step(x, i)


def check_stencil(name):
    (a, b, c), z, _ = CHOICES[name]
    m = defaultdict(Counter)
    for i in AX:
        assert sum(q for q, seq in paths((a, b, c), i)) == z
        for q, seq in paths((a, b, c), i):
            for x, mu, d in walk(O, seq):
                corner = tuple(r % 2 for r in x)
                layer = tuple(-(r // 2) for r in x)
                m[corner, mu][layer, i] += q * d
    counts = Counter()
    for o, mu in product(CORNERS, AX):
        out = 1 - 2 * o[mu]
        t = [j for j in AX if j != mu and o[j]]
        counts[len(t)] += 1
        row = Counter()

        def delta(base, i, r):
            row[base, i] += r
            row[step(base, i, -1), i] -= r

        for bits in product((0, 1), repeat=len(t)):
            base = tuple(o[mu] * (i == mu) + sum(d * (j == i) for j, d in zip(t, bits)) for i in AX)
            ancestor = step(base, mu, -o[mu])
            if len(t) < 2:
                r = (b + 4 * c) if not t else c
                row[ancestor, mu] += a if not t else b
                delta(base, mu, -out * r)
                for j in t:
                    delta(base, j, -out * r)
                # Restore the multiple of total divergence for an identity on ALL inputs.
                for j in AX:
                    delta(base, j, out * r)
            elif len(t) == 2:
                row[ancestor, mu] += 2 * c
        assert all(row[k] == m[o, mu][k] for k in (set(row) | set(m[o, mu])))
    parts = [2 * a * a, 24 * (b + 2 * c) ** 2, 384 * c * c]
    assert 0 <= b + 4 * c <= a and 0 <= c <= b and sum(parts) < z * z
    return {
        "entries": sum(counts.values()),
        "parities": list(counts.values()),
        "cost_numerators": parts,
        "sum": sum(parts),
        "denominator": z * z,
    }


def grid(n, k, name):
    w, z, a = CHOICES[name]
    pts = list(product(range(n), repeat=4))
    ids = {p: j for j, p in enumerate(pts)}

    def put(row, x, seq, amp):
        for t, i, d in walk(x, seq):
            r = tuple(v % n for v in t)
            phase = np.exp(1j * np.dot(k, tuple(v // n for v in t)))
            row[4 * ids[r] + i] += d * phase * amp

    P = np.zeros((4 * len(pts) // 16, 4 * len(pts)), complex)
    for j, t in enumerate(product(range(n // 2), repeat=4)):
        for i in AX:
            for q, seq in paths(w, i):
                put(P[4 * j + i], tuple(2 * v for v in t), seq, q / z)
    d = np.zeros((6 * len(pts), 4 * len(pts)), complex)
    red = []
    for j, t in enumerate(pts):
        for s, (i, l) in enumerate(combinations(AX, 2)):
            put(d[6 * j + s], t, [(i, 1), (l, 1), (i, -1), (l, -1)], 1)
        for i in AX:
            # A tree edge is the last step from the parent obtained by
            # deleting the least odd bit of a nonzero local corner.
            if t[i] % 2 or any(t[m] % 2 for m in range(i)):
                red.append(4 * j + i)
    assert len(red) == 49 * len(pts) // 16
    return d, P, np.array(red), a


def tr(x):
    return x.conj().T


def cholesky_step(K, P, red, alpha):
    p = P[:, red]
    H = K[np.ix_(red, red)] + alpha * (tr(p) @ p)
    values, axes = np.linalg.eigh(H)
    assert values[0] > 0.00001
    S = (axes / np.sqrt(values)) @ tr(axes)
    T = S @ (S @ (alpha * tr(p)))
    result = alpha * (np.eye(P.shape[0]) - p @ T)
    return result, S, T, values[[0, -1]]


def symbol(k, name):
    # Midpoint transforms. No tree gauges or explicit path assembly here.
    times = []
    out = np.sin(k / 2)
    for eps in CORNERS:
        p = k / 2 + np.pi * np.array(eps)
        a = 2 * np.sin(p / 2)
        y = (a / 2) ** 2
        J = np.eye(4)
        for i, j in combinations(AX, 2):
            other = [l for l in AX if l not in (i, j)]
            g = 0.1 if name == "ape2" else (7 - 3 * sum(y[other])) / 34
            v = np.zeros(4)
            v[i] = a[j]
            v[j] = -a[i]
            J -= g * np.outer(v, v)
        m = np.diag(np.cos(p / 2) * ((-1) ** np.array(eps))) @ J / 2
        assert np.linalg.norm(m @ (a / 2) - out / 4) < 1.0e-13
        times.append((p, m))
    return times


def transverse(k):
    w = np.sin(k / 2)
    return np.eye(4) - np.outer(w, w) / (w @ w)


def alias_precision(k, names):
    def covariance(t, level):
        if level == 0:
            return np.eye(4) / (4 * sum(np.sin(t / 2) ** 2))
        who = names[level - 1]
        C = np.eye(4) / CHOICES[who][-1]
        for p, m in symbol(t, who):
            C += m @ covariance(p, level - 1) @ m.T
        return C

    Q = transverse(k)
    C = covariance(k, len(names))
    R = np.linalg.inv(Q @ C @ Q + np.eye(4) - Q) + Q - np.eye(4)
    phase = np.diag(np.exp(0.5j * k))
    return phase @ R @ tr(phase)


def test_stack(k, names):
    rng = np.random.default_rng(65412)
    d, P, r, a = grid(4, k, names[0])
    _, Q, t, b = grid(2, k, names[1])
    K, S, T, e = cholesky_step(tr(d) @ d, P, r, a)
    J, R, U, f = cholesky_step(K, Q, t, b)
    err = np.linalg.norm(J - alias_precision(k, names))
    assert err < 1e-10

    def draw(n):
        return rng.standard_normal(n) + 1j * rng.standard_normal(n)

    def norm(x):
        return np.vdot(x, x).real

    defects = []
    for _ in range(5):
        x = draw(len(r))
        y = draw(len(t))
        z = draw(4)
        v = np.zeros(64, complex)
        v[t] = R @ y + U @ z
        u = np.zeros(1024, complex)
        u[r] = S @ x + T @ v
        direct = norm(d @ u) + a * norm(P @ u - v) + b * norm(Q @ v - z)
        target = norm(x) + norm(y) + np.vdot(z, J @ z).real
        defects.append(abs(direct - target) / target)
    assert max(defects) < 1e-11
    return dict(
        order=names,
        phase=list(k),
        precision_error=err,
        whiten_error=max(defects),
        first=e.tolist(),
        second=f.tolist(),
    )


def rows(name):
    rng = np.random.default_rng(778)
    vals = []
    slack = []
    total, longitudinal, transverse_cost, denom = (
        (56, 6, 2, 100) if name == "ape2" else (7040, 672, 288, 18496)
    )
    dc = sum(m @ m.T for _, m in symbol(np.zeros(4), name))
    assert np.linalg.norm(dc - total * np.eye(4) / denom) < 2e-14
    for k in [np.pi * np.ones(4), np.array([1.0, 0.0, 0.0, 0.0]) * 1.0e-6] + list(
        rng.uniform(-np.pi, np.pi, (96, 4))
    ):
        Q = transverse(k)
        G = sum(m @ m.T for _, m in symbol(k, name))
        vals.append(np.linalg.eigvalsh(Q @ G @ Q)[-1])
        x = 4 * np.sin(k / 2) ** 2
        right = np.diag(total - longitudinal * x - transverse_cost * (x.sum() - x)) / denom
        difference = Q @ (right - G) @ Q
        slack.append(np.linalg.eigvalsh(difference)[0])
        assert slack[-1] > -2e-14
        if name == "ape2":
            assert np.linalg.norm(difference) < 2e-14
    u = check_stencil(name)
    assert max(vals) < u["sum"] / u["denominator"]
    return dict(
        exact=u,
        checks=len(vals),
        max_on_grid=max(vals),
        sharp_squared=total / denom,
        min_slack=min(slack),
    )


def run():
    info = dict(
        kernel={name: rows(name) for name in CHOICES},
        stacks=[
            test_stack(k, names)
            for k in (np.array([0.22, -0.7, 0.3, 1.3]), np.pi * np.ones(4))
            for names in product(CHOICES, repeat=2)
        ],
    )
    print("worst norm error", max(x["precision_error"] for x in info["stacks"]))
    print("worst relative error", max(x["whiten_error"] for x in info["stacks"]))
    print(info["kernel"])
    OUT.write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    run()
