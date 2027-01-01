"""Finite checks for WILSON_TERMINAL_{LOCAL_LAW,SIGNAL,ARCS}.md.

Run with python3 -B scripts/wilson_terminal_signal.py [--write].
Only the finite Markov test of the arc identity uses exact arithmetic.
The examples do not test the existence or accuracy of the marked flow.
"""

import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
import argparse
from fractions import Fraction as R
from itertools import product, combinations
import json
import math
from pathlib import Path

import numpy as np
import scipy.linalg as sla

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_terminal_signal.json"


def close(x, y, tol=3e-11):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def rounded(v):
    return float("%.10g" % v)


def grid(shape, periodic):
    vertices = list(product(*(range(a) for a in shape)))

    def up(x, d):
        return tuple((x[i] + (i == d)) % a for i, a in enumerate(shape))

    def available(x, d):
        return periodic or x[d] + 1 < shape[d]

    bonds = [(x, d) for x in vertices for d in range(4) if available(x, d)]
    loops = [
        (x, i, j)
        for x in vertices
        for i, j in combinations(range(4), 2)
        if available(x, i) and available(x, j)
    ]
    grad = np.zeros((len(bonds), len(vertices)))
    diff = np.zeros((len(loops), len(bonds)))
    for k, (x, i) in enumerate(bonds):
        grad[k, vertices.index(x)] = -1
        grad[k, vertices.index(up(x, i))] = 1
    for k, (x, i, j) in enumerate(loops):
        for sign, link in [(1, (x, i)), (1, (up(x, i), j)), (-1, (up(x, j), i)), (-1, (x, j))]:
            diff[k, bonds.index(link)] += sign
    close(diff @ grad, 0)
    return vertices, bonds, loops, grad, diff


def face_covariance(basis, metric):
    a = basis.T @ metric @ basis
    return basis @ sla.solve(a, basis.T, assume_a="pos")


def norm1(arr):
    return np.sum(abs(sla.eigvalsh(arr)))


def conductance():
    # Off-diagonal finite range, including orientation mixing across the interface.
    n = 3
    V, E, P, G, D = grid((n,) * 4, True)
    q_min = 0.7
    A = np.eye(len(P))
    for i, (x, u, v) in enumerate(P):
        z = tuple((x[k] + (k == u)) % n for k in range(4))
        A[i, P.index((z, u, v))] -= 0.42
        A[i, i // 6 * 6 + (i + 1) % 6] += 0.12
    M = q_min * np.eye(len(P)) + A.T @ A
    S = sla.orth(D, rcond=1e-11)
    assert S.shape[1] == 3 * (n**4 - 1)
    C = face_covariance(S, M)
    close(np.trace(M @ C), 3 * (n**4 - 1))
    close(np.diag(M @ C).reshape(-1, 6).sum(1), 3 * (1 - n ** (-4)))
    close(C @ M @ C, C)
    cases = []
    for shape in [(2, 2, 2, 2), (3, 2, 2, 2), (3, 3, 2, 2)]:
        v, e, p, g, d = grid(shape, False)
        Rm = np.eye(len(P))[[P.index(x) for x in p]]
        close(Rm @ D, d @ np.eye(len(E))[[E.index(x) for x in e]])
        # The tree to a vertex increments the last nonzero coordinate on its last edge.
        tree = []
        for x in v[1:]:
            a = max(j for j, t in enumerate(x) if t)
            y = tuple(t - (j == a) for j, t in enumerate(x))
            tree.append(e.index((y, a)))
        free = np.delete(d, tree, axis=1)
        X = sla.orth(free, rcond=1e-11)
        assert X.shape[1] == len(e) - len(v) + 1
        close(X @ X.T @ d, d)
        H = d.T @ d + g @ g.T
        ev = []
        for axis in range(4):
            for freq in product(*(range(int(i == axis), q) for i, q in enumerate(shape))):
                ev.append(sum(4 * math.sin(math.pi * t / (2 * q)) ** 2 for t, q in zip(freq, shape)))
        close(sla.eigvalsh(H), sorted(ev))
        pc = Rm.T @ Rm
        pc1 = np.eye(len(P)) - pc
        Mp = pc @ M @ pc + pc1 @ M @ pc1
        Cp = face_covariance(S, Mp)
        Mq = Rm @ M @ Rm.T
        Cq = face_covariance(X, Mq)
        close(Cq, face_covariance(free, Mq))
        diff = Cq - Rm @ Cp @ Rm.T
        assert min(sla.eigvalsh(diff)) > -1e-10
        cross = norm1(M - Mp)
        assert norm1(C - Cp) <= cross / q_min**2 + 1e-10
        w = np.trace(Mq @ diff)
        close(w, X.shape[1] - np.trace(Mq @ Rm @ Cp @ Rm.T))
        assert w >= q_min * norm1(diff) - 1e-10
        # Delete a boundary set of rows but keep the identity floor.
        keep = np.diag([int(x[0] > 0) for x, _, _ in P])
        Mk = Rm @ (q_min * np.eye(len(P)) + A.T @ keep @ A) @ Rm.T
        Ck = face_covariance(X, Mk)
        ld = np.linalg.slogdet(X.T @ Mq @ X)[1] - np.linalg.slogdet(X.T @ Mk @ X)[1]
        assert abs(ld) <= norm1(Mq - Mk) / q_min + 1e-10
        assert norm1(Cq - Ck) <= norm1(Mq - Mk) / q_min**2 + 1e-10
        cases.append(
            dict(
                shape=list(shape),
                free_links=int(X.shape[1]),
                boundary_logdet=rounded(ld),
                interface_cost=rounded(cross),
                weighted_deficit=rounded(w),
                diagonal_green_max=rounded(np.diag(sla.inv(H)).max()),
            )
        )
    return cases


def maxwell(n, t, h):
    # Spatial cubature on [0,pi]^3, exact integration in time.
    v, g = np.polynomial.legendre.leggauss(n)
    q = np.pi * (1 + v) / 2
    w = g / 2
    b = np.sin(q / 2) ** 2
    d2 = b[:, None, None] + b[None, :, None]
    a = np.sqrt(d2 + b[None, None, :])
    f = w * np.cos(h * q)
    x = d2 / (a * np.sqrt(1 + a * a)) * np.exp(-2 * t * np.arcsinh(a))
    return np.einsum("i,j,k,ijk->", f, f, f, x, optimize=True)


def gaussian():
    # Independent check of the 4D asymptotic coefficient and the factor of four
    # in the determinant for the covariance of the scalar reading.
    rows = []
    close(maxwell(108, 0, 0), 0.5, tol=2e-9)
    for t in (4, 16, 64, 128):
        for h in (0, 3):
            r = maxwell(100, t, h)
            close(r * t**4, maxwell(140, t, h) * t**4, tol=7e-7)
            y = np.expm1(-1.5 * np.log1p(-r * r)) / 8
            rows.append(
                dict(
                    t=t,
                    spatial_each=h,
                    curl_scaled=rounded(r * t**4),
                    scalar_scaled=rounded(y * t**8),
                )
            )
            if t == 128:
                close(r * t**4, 1 / np.pi**2, 1e-3)
                close(y * t**8, 3 / (16 * np.pi**4), 3e-5)
    for v in (0.4, 1.3):
        for r in (-0.28, 0.1, 0.29):
            k = np.array([[v, r], [r, v]])
            f = np.eye(6) + 2 * np.kron(np.eye(3), k)
            close(np.linalg.det(f) ** (-0.5), ((1 + 2 * v) ** 2 - 4 * r * r) ** (-1.5))
    return rows


def arcs():
    # Work over integers for the kernels and rationals for normalized measures.
    B = np.array([[3, 2, 1], [0, 4, 3], [2, 1, 2]], dtype=object)
    T = B @ B.T

    def p(i):
        return np.linalg.matrix_power(T, i)

    def z(i):
        return int(np.trace(p(i)))

    examples = []
    for a, L in [(1, 3), (2, 7), (5, 11), (7, 19)]:
        J = p(a)
        K = p(L - a)
        w = [R(J[x, y] * J[y, x], z(2 * a)) for x, y in np.ndindex(J.shape)]
        r = [R(z(2 * a) * K[y, x], z(L) * J[y, x]) for x, y in np.ndindex(J.shape)]
        assert sum(w) == sum(u * v for u, v in zip(w, r)) == 1
        s2 = sum(u * v * v for u, v in zip(w, r))
        assert s2 == R(z(2 * a) * z(2 * L - 2 * a), z(L) ** 2)
        assert s2 >= 1
        examples.append(dict(a=a, L=L, second_moment_minus_one=str(s2 - 1)))
    return examples


def channel():
    # Five independent neutral signs and an extra sign flipped by the seam.
    # Signs at two boundaries are coupled by the max-entropy binary channel.
    states = np.array(list(product((-1, 1), repeat=6)), dtype=float)
    N = len(states)
    rates = np.array([0.23, 0.29, 0.39, 0.41, 0.5, 0.035])
    K = np.prod((1 + np.exp(-rates) * states[:, None, :] * states[None, :, :]) / 2, axis=-1)
    Pi = np.eye(N) / 2 + np.eye(N)[np.arange(N) ^ 1] / 2
    close(Pi @ Pi, Pi)
    close(K @ Pi, Pi @ K)
    f = states[:, :5] / 2
    # A noisy reconstruction with independent sign errors of probability .02.
    # Each conditional proxy expectation is .96 f.
    C = f * 0.96
    close(Pi @ C, C)
    lam, W = sla.eigh(K @ Pi)
    ids = np.flatnonzero((lam >= np.exp(-0.51)) & (lam <= np.exp(-0.22)))
    Gram = C.T @ W[:, ids] @ W[:, ids].T @ C / N
    close(Gram, 0.96**2 * np.eye(5) / 4)
    close(np.trace(Gram) / np.linalg.norm(Gram, 2), 5)
    assert len(ids) >= 5
    # pi is uniform and K is symmetric. Reconstruct both output signs.
    F = states[::2, :5]
    cond = np.prod((1 + 0.96 * states[:, None, :5] * F[None, :, :]) / 2, axis=-1)
    close(cond @ (F / 2), C)
    rows = []
    for l in (1, 3, 8, 20):
        joint = (np.linalg.matrix_power(K, l) @ Pi) / N
        out = cond.T @ joint @ cond
        mi = np.sum(out * np.log(out * len(F) ** 2))
        upper = np.log(np.trace(np.linalg.matrix_power(K, 2 * l) @ Pi))
        close(upper, np.log(np.prod(1 + np.exp(-2 * l * rates[:5]))))
        close(np.log(np.square(joint * N).sum()), upper)
        m = np.sum(out * (F @ F.T)) / 4
        close(m, np.trace(C.T @ joint @ C))
        assert m >= np.trace(Gram) * np.exp(-l * 0.51) - 1e-12
        # log E prod exp(xi * dot) <= n xi^2/32 for signs scaled by 1/2.
        lower = 8 * m * m / 5
        assert lower <= mi + 1e-12 and mi <= upper + 1e-12
        rows.append(
            dict(
                clock=l,
                entropy_lower=rounded(lower),
                proxy_information=rounded(mi),
                log_neutral_trace=rounded(upper),
            )
        )
    return dict(band_states=len(ids), projected_rank=5, tests=rows)


def run():
    args = argparse.ArgumentParser()
    args.add_argument("--write", action="store_true")
    write = args.parse_args().write
    result = dict(
        scope="Finite examples only, not validation of the flow estimates",
        curls=conductance(),
        gaussian=gaussian(),
        arcs=arcs(),
        proxy=channel(),
    )
    if write:
        OUT.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    else:
        assert result == json.loads(OUT.read_text())
    print(
        "checked",
        len(result["curls"]),
        "curl restrictions,",
        len(result["gaussian"]),
        "Maxwell coefficients,",
        len(result["arcs"]),
        "exact arc ratios,",
        len(result["proxy"]["tests"]),
        "proxy and trace tests",
    )


if __name__ == "__main__":
    run()
