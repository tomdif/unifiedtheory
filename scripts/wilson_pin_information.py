"""Finite independent checks of the Wilson pin information notes.

Use Route E Wave 100's example and a periodic spin chain. Separate quadrature
on a rank-two SU(2) transfer tests the eighth-power weak-channel estimate.
Only the last calculation uses arbitrary precision. These examples do not
certify a positive physical gap in Yang--Mills theory.
"""

import os

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import json
from pathlib import Path
from itertools import product
from math import log
import numpy as np
import mpmath as mp

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_pin_information.json"


def info(j):
    p = j.sum()
    q = np.outer(j.sum(axis=1), j.sum(axis=0)) / p
    return float(np.sum(j * np.log(j / q))), float(0.5 * np.abs(j - q).sum())


def angle(K):
    logK = np.log(K)
    ratio = logK[:, None, :] - logK[None, :, :]
    return float(np.tanh(np.max(np.ptp(ratio, axis=-1)) / 4))


def observations(beta):
    # Exact input matrices from verify_audit_wave100.py lines 111-155.
    a = np.array([[40, 20, 5, 2], [20, 30, 10, 3], [5, 10, 25, 12], [2, 3, 12, 20]])
    pi = a.sum(1) / a.sum()
    P = (11 * np.eye(4) + 9 * a / a.sum(1)[:, None]) / 20
    emission = (
        np.array([[85, 75, 25, 15], [70, 65, 30, 20], [35, 30, 75, 80], [20, 15, 85, 90]]) / 100.0
    )
    K = [(P * (0.5 + s * beta * (emission - 0.5))) @ P for s in (-1, 1)]
    assert np.max(abs(sum(K) - P @ P)) < 1e-14
    sq = np.sqrt(pi)

    def sym(M):
        return sq[:, None] * M / sq[None, :]

    eig = np.linalg.eigvalsh(sym(P))
    assert min(eig) > 0

    def joint(n):
        # List (left endpoint x and its first sign), word, (right cut and its last sign).
        r = np.row_stack([pi[:, None] * k for k in K])[None, :, :]
        for _ in range(n):
            r = np.stack([r @ k for k in K], axis=1).reshape(-1, 8, 4)
        return np.concatenate([r * k.sum(1)[None, None, :] for k in K], axis=2)

    def cmi(n):
        return sum(info(x)[0] for x in joint(n))

    s = [cmi(i) for i in range(8)]
    factors = []
    graph = [np.eye(4)]
    rho2 = []
    for n in range(1, 9):
        graph = [m @ k for m in graph for k in K]
        S = sum(angle(m) ** 2 * m for m in graph)
        factors.append(S)
        r = 0.0
        for m in graph:
            a = pi[:, None] * m
            p = a.sum()
            r += (
                p * np.linalg.svd(a / np.sqrt(np.outer(a.sum(1), a.sum(0))), compute_uv=False)[1] ** 2
            )
        assert r <= np.linalg.norm(sym(S), 2) + 1e-13
        rho2.append(r)
        for l in range(1, n):
            assert (S - factors[l - 1] @ factors[n - l - 1]).max() < 1.0e-13

    # Use an actual orthogonal projection for each prefix or suffix of the record.
    def telescope(n):
        j = joint(n)
        t = j.sum(axis=(1, 2))
        f = np.array([-1.0, 0.7, 0.2, 0.45] * 2)
        g = np.array([0.6, -0.2, -1.0, 0.3] * 2)
        f -= j.sum((0, 2)) @ f
        g -= j.sum((0, 1)) @ g
        f /= np.max(np.abs(f))
        g /= np.max(np.abs(g))
        a = j.sum(2) @ f
        b = j.sum(1) @ g

        def increments(raw, side):
            data = []
            last = np.zeros_like(t)
            for m in range(1, n + 1):
                group = (2**m, -1) if side == 0 else (-1, 2**m)

                def project(v):
                    return v.reshape(group).sum(1 - side)

                x = project(raw) / project(t)
                curr = np.repeat(x, 2 ** (n - m)) if side == 0 else np.tile(x, 2 ** (n - m))
                data.append(curr - last)
                assert t @ (curr - last) ** 2 <= 2 * s[m - 1] + 1e-13
                last = curr
            return np.array(data)

        u, v = increments(a, 0), increments(b, 1)
        whole = f @ j.sum(0) @ g
        rest = whole - np.sum(a * b / t)
        assert abs(rest) <= np.sqrt(2 * s[n]) + 1.0e-13
        assert abs(whole - rest - np.sum((u * t) @ v.T)) < 2.0e-13
        return abs(whole - rest - np.sum((u * t) @ v.T))

    err = max(telescope(i) for i in range(1, 8))
    return dict(
        strength=beta,
        twice_gamma=-2 * log(eig[-2]),
        cmi=s,
        a_finite_n3_n4=-0.5 * log(s[4] / s[3]),
        a_finite_n6_n7=-0.5 * log(s[7] / s[6]),
        a_birkhoff=[-0.5 * log(np.linalg.norm(sym(z), 2)) / (i + 1) for i, z in enumerate(factors)],
        mean_squared_angles=rho2,
        telescope_error=err,
    )


def ring(n, theta, bias):
    # Each band measures the two outer sites one tick from its center.
    # Ring law directly enumerated. Ordered bits of index 0...n-1.
    assert n % 2 == 0 and n >= 6
    P = np.ones((2, 2)) * (1 - theta) / 2 + theta * np.eye(2)
    emission = np.ones((2, 2)) * (1 - bias) / 2 + bias * np.eye(2)
    m = n // 2
    data = np.zeros((2, 2, 4, 4, 4, 4))
    for x in product(range(2), repeat=n):
        w = np.prod([P[x[i - 1], x[i]] for i in range(n)])
        i = 2 * x[-1] + x[1]
        j = 2 * x[m - 1] + x[m + 1]
        a = np.kron(emission[x[-1]], emission[x[1]])
        b = np.kron(emission[x[m - 1]], emission[x[m + 1]])
        data[x[0], x[m], i, j] += w * np.outer(a, b)
    z = data.sum()
    assert abs(z - (1 + theta**n)) < 1.0e-13
    data /= z
    end = np.array(info(data.sum((2, 3, 4, 5))))
    obs = np.array(info(data.sum((0, 1, 2, 3))))
    c = sum(np.array(info(a)) for a in data.sum((1, 3, 5)).transpose(2, 0, 1))
    assert (end <= obs + 2 * c + 1.0e-13).all()
    u = obs + 2 * c
    purity = (1 + theta ** (2 * n)) / (1 + theta**n) ** 2
    assert purity >= max(np.exp(-2 * u[0]), (1 - min(u[1], 1)) ** 4) - 1.0e-13
    return dict(
        ticks=n,
        transfer_eigenvalue=theta,
        bias=bias,
        XY=end.tolist(),
        record=obs.tolist(),
        conditional=c.tolist(),
        screen=u.tolist(),
        purity=purity,
    )


def sphere(beta):
    mp.mp.dps = 70
    beta = mp.mpf(beta)
    lam = mp.mpf(1) / 5
    r = (mp.besseli(2, beta) / mp.besseli(1, beta)) ** 4
    t = (mp.besseli(3, beta) / mp.besseli(1, beta)) ** 4

    def nodes(n):
        for i in range(1, n + 1):
            u = mp.pi * i / (n + 1)
            yield 2 * mp.cos(u), 2 * mp.sin(u) ** 2 / (n + 1)

    # The predictive means lie in |s| <= r for these beta values and lambda.
    assert lam * (2 * r + (1 + 3 * t) * r) / (1 - 2 * r * r) <= r

    def calculate(n):
        tab = [(x * r, (x * x - 1) * t, w) for x, w in nodes(n)]

        def conditional(s):
            return sum(w * (1 + c - a * a) ** 2 / (1 + a * s) ** 3 for a, c, w in tab)

        # Direct 2 by 2 products, including both exterior steps.
        words = [(mp.mpf(1), 0, 0, lam, mp.mpf(1))]
        determinants = []
        for m in range(1, 5):
            out = []
            for u, v, y, z, w in words:
                for a, c, h in tab:
                    out.append(
                        (
                            u + a * v,
                            lam * (u * a + v * (1 + c)),
                            y + a * z,
                            lam * (y * a + z * (1 + c)),
                            h * w,
                        )
                    )
            words = out
            determinants.append(
                sum(w * (u * z - v * y) ** 2 / u**3 for u, v, y, z, w in words) / lam ** (2 * m + 2)
            )
        rate = -mp.log(determinants[-1] / determinants[-2]) / 2
        error = max(abs(conditional(s) - 1 + 2 * r * r) for s in (-r, -r / 2, 0, r / 2, r))
        assert error < 100 * r**4 and abs(rate - r * r) < 100 * r**4
        return rate, error

    rate, err = calculate(6)
    rate2, _ = calculate(8)
    assert abs(rate - rate2) < mp.mpf("1e-28") * r**2
    return dict(
        beta=float(beta),
        finite_rate_shift=float(rate),
        leading=float(r**2),
        shift_over_beta8=float(rate / beta**8),
        limit=1 / 65536,
        absolute_ratio_error=float(abs(rate / r**2 - 1)),
        worst_moment_check=float(err),
    )


def main():
    out = dict(
        example="Wave 100 four-state finite m checks, finite positive rings and the SU(2) square model",
        warnings="Information ratios between two finite lengths are not asymptotic rates.",
        arms=[observations(x) for x in (0.0, 0.05, 0.3, 1.0)],
        bands=[
            ring(n, t, b)
            for n, t, b in [(6, 0.5, 0.1), (8, 0.1, 0.999), (10, 0.4, 0.6), (10, 0.8, 0.999)]
        ],
        square=[sphere(x) for x in ("0.5", "0.25", "0.125", "0.0625")],
    )
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print("max telescope error", max(r["telescope_error"] for r in out["arms"]))
    print("Wave 100 finite ratios", [r["a_finite_n3_n4"] for r in out["arms"]])
    print("eighth power comparison", [r["shift_over_beta8"] for r in out["square"]])


if __name__ == "__main__":
    main()
