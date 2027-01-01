"""Test the two interpolation sums against independently inverted one-step matrices."""

import argparse
import json
from pathlib import Path
from fractions import Fraction
import numpy as np
from wilson_isotropic_aliases import ST
from wilson_isotropic_curvature import bits, matrix, maps, om, g, curl, I, adj, op

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_holder_curvature.json"


def block_diag(a):
    b, n = a.shape[:2]
    res = np.zeros((b, n, 4, n, 4), complex)
    for k in range(n):
        res[:, k, :, k, :] = a[:, k]
    return res.reshape(b, n * 4, n * 4)


def km(q, M):
    D = np.linalg.inv(M)
    h = g(q)[..., None]
    v = D @ h
    return D - (v @ adj(v)) / (adj(h) @ v)


def restriction(p):
    # 15 edges into nonzero binary vertices. Columns lift the 49 free links.
    use = np.ones(64, bool)
    for v in bits[1:]:
        a = int(np.flatnonzero(v)[0])
        w = v.copy()
        w[a] -= 1
        use[4 * (w @ np.array([8, 4, 2, 1])) + a] = False
    assert use.sum() == 49
    ft = np.exp(-1j * p @ bits.T) / 4
    return np.kron(ft, I)[..., use]


def gersh(q):
    u, v, w, z = np.sin(q / 2) ** 2
    b = -(1 / 9) + (u + v) / 12 - (w + z) / 72 + (u * v - (u + v) * (w + z)) / 36
    diag = (
        (1 - v / 2) * (1 - w / 2) * (1 - z / 2) / 4
        - u / 24 - u * u / 32
        + (u * u / 144 + 11 * u / 288) * (v + w + z)
        - 5 * u * (v * w + v * z + w * z) / 288
    )
    off = np.sin(q[0] / 2) * np.sin(q[1] / 2) * b / 4
    return diag, off


def inner(j, m):
    return np.vdot(j, m @ j).real


def main():
    c = ST[0][0, (1, -1, 0, 0)] * 4
    assert c == Fraction(1, 16) and 2 * 12 * c == Fraction(3, 2)
    rng = np.random.default_rng(641775)
    res = {}
    counts = {}

    def check(name, a, b):
        r = op(a - b) / max(1., op(a), op(b))
        assert r < 8e-10, (name, a, b, r)
        counts[name] = counts.get(name, 0) + 1
        res[name] = max(res.get(name, 0.), r)

    for q in rng.uniform(-np.pi, np.pi, (64, 4)):
        _, Q = matrix(q, 1)
        C = (Q @ adj(Q)).sum(0)
        phase = np.exp(-1j * q / 2)
        C = phase[:, None] * C * phase[None, :].conj()
        check("MH1X_1_2", C[0, :2], np.asarray(gersh(q)))
        assert np.max(np.abs(C).sum(1)) <= .25 - om(q) / 256 + 1e-13

    for depth in (1, 2, 3):
        for q in ([1.3, -.47, 2.1, 1.8], [.17, .06, -.13, -.09], [np.pi, 0., np.pi, 0.]):
            q = np.array(q)
            p, Qall = matrix(q, depth)
            M = I / om(p)[:, None, None]
            src = rng.standard_normal((len(p), 6, 2)) + 1j * rng.standard_normal((len(p), 6, 2))
            J0 = adj(curl(p)) @ src
            var0 = inner(J0, M)
            resp = (Qall @ M @ J0).sum(0)
            J = [J0, J0]
            totals = np.zeros(2)
            for j in range(depth):
                parent = matrix(q, depth - 1 - j)[0]
                b = len(parent)
                pp = p.reshape(b, 16, 4)
                Q = maps(pp).transpose(0, 2, 1, 3).reshape(b, 4, 64)
                A = maps(pp, False).transpose(0, 2, 1, 3).reshape(b, 4, 64)
                big = block_diag(M.reshape(b, 16, 4, 4))
                Mn = Q @ big @ adj(Q) + I / 12
                K = km(parent, Mn)
                B = restriction(pp)
                H = block_diag(km(p, M).reshape(b, 16, 4, 4)) + 12 * adj(A) @ A
                CF = np.linalg.inv(np.linalg.inv(big) + 12 * adj(Q) @ Q)
                CP = B @ np.linalg.inv(adj(B) @ H @ B) @ adj(B)
                for t, (D, C) in enumerate(((np.linalg.inv(Mn), CF), (K, CP))):
                    u = J[t].reshape(b, 64, 2)
                    v = Q @ big @ u
                    delta = inner(u, C)
                    check(["full_pivot", "tree_pivot"][t], delta, inner(u, big) - inner(v, D))
                    J[t] = D @ v
                    totals[t] += delta
                M, p = Mn, parent
            for t, D in enumerate((np.linalg.inv(M[0]), K[0])):
                check(["full_join", "physical_join"][t], J[t][0], D @ resp)
                check(["full_sum", "physical_sum"][t], totals[t], var0 - inner(resp, D))
    return dict(tests=counts, tolerance=8e-10, mixed_pin=str(c), pure_gauge_change=str(24 * c))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = json.dumps(main(), sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(data)
    assert OUT.read_text() == data
    print(data, end="")

