"""Ward formulas for the sym19 toron test in WILSON_SYM19_LOOP.

There are two distinct modes. Floating quadrature is exploratory. The ball
replay encloses the formal finite-grid numbers, including the residual of
an approximate Sylvester solution. No thermodynamic extrapolation is used
in any finite enclosure. Requires NumPy and python-flint.
"""

import os

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
from collections import defaultdict, Counter
from itertools import product, combinations, permutations
from pathlib import Path
import json
import time
from math import prod
import numpy as np
from flint import acb, acb_mat, arb, ctx, fmpq as Q, fmpq_mat


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_sym19_loop.json"
AX = range(4)
O = (0,) * 4
CORNERS = list(product((0, 1), repeat=4))


def move(x, i, d=1):
    return tuple(a + d * (i == j) for j, a in enumerate(x))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def trH(a):
    return a.conjugate().transpose()


def asym(a):
    return a - trH(a)


def npcomplex(a):
    return np.array([[complex(a[i, j]) for j in range(a.ncols())] for i in range(a.nrows())])


def ivcomplex(a):
    return acb_mat([[acb(float(z.real), float(z.imag)) for z in row] for row in a])


def identity(n):
    return acb_mat([[int(i == j) for j in range(n)] for i in range(n)])


def diag(l):
    a = acb_mat(len(l), len(l))
    for i, x in enumerate(l):
        a[i, i] = x
    return a


def frob2(a):
    return sum((a[i, j].abs_upper() ** 2 for i in range(a.nrows()) for j in range(a.ncols())), arb(0))


def ip(a, b):
    return sum(
        (a[i, j].conjugate() * b[i, j] for i in range(a.nrows()) for j in range(a.ncols())), acb(0)
    ).real


def block(a, m, n, i=0, j=0):
    return acb_mat([[a[i + r, j + s] for s in range(n)] for r in range(m)])


def lift(a, unit):
    return acb_mat(
        [[a[i, j] for j in AX] for i in range(a.nrows())]
        + [[int(unit and i == j) for j in AX] for i in AX]
    )


def tree_path(o):
    # Unique route from the coarse anchor. Remove the least set bit when returning.
    if o == O:
        return []
    j = o.index(1)
    p = move(o, j, -1)
    return tree_path(p) + [(p, j)]


def build_paths():
    tree = sorted(tree_path(o)[-1] for o in CORNERS if o != O)
    red = [(o, i) for o in CORNERS for i in AX if (o, i) not in tree]
    ids = {e: k for k, e in enumerate(red)}
    n = len(red)
    assert n == 49 and len(tree) == 15

    def frame(x):
        y = tree_path(tuple(j % 2 for j in x))
        return [int(e in y) for e in tree]

    cu = [frame(o) for o, i in red]
    cv = [frame(move(o, i)) for o, i in red]
    delta = [tuple(a // 2 for a in move(o, i)) for o, i in red]

    def path(x, ls):
        P = []
        for i, d in ls:
            if d < 0:
                x = move(x, i, -1)
            edge = (tuple(a % 2 for a in x), i)
            if edge in ids:
                P.append((ids[edge], tuple(a // 2 for a in x), d))
            if d > 0:
                x = move(x, i)
        return P

    families = []
    for o in CORNERS:
        for i, j in combinations(AX, 2):
            P = path(o, [(i, 1), (j, 1), (i, -1), (j, -1)])
            families.append((None, [(Q(1), P)]))
    for i in AX:
        paths = []
        for length, wt in enumerate([Q(5, 17), Q(1, 34), Q(3, 136)]):
            for axes in permutations([j for j in AX if j != i], length):
                for signs in product((-1, 1), repeat=length):
                    forward = list(zip(axes, signs))
                    steps = forward + [(i, 1), (i, 1)] + [(j, -d) for j, d in reversed(forward)]
                    paths.append((wt, path(O, steps)))
        assert len(paths) == 31 and sum(w for w, p in paths) == 1
        families.append((i, paths))
    return n, cu, cv, delta, families


def symbols():
    n, cu, cv, delta, families = build_paths()
    m = n + 4
    u = [Q(d[0], 2) for d in delta]

    def row(family):
        mu, paths = family
        a = 1 if mu is None else 19
        terms = defaultdict(Q)
        for w, P in paths:
            for j, x, s in P:
                terms[j, x] += s * w
        if mu is not None:
            terms[n + mu, O] -= 1
        return a, [(j, x, c) for (j, x), c in terms.items() if c]

    H = defaultdict(Q)
    for family in families:
        a, terms = row(family)
        for i, r, v in terms:
            for j, s, w in terms:
                H[i, j, minus(s, r)] += a * v * w
    K = fmpq_mat(n, n)
    for (i, j, s), w in H.items():
        if i < n and j < n:
            K[i, j] += w
    Z = K.inv() * fmpq_mat([[w] for w in u])
    z = [Z[i, 0] for i in range(n)]
    V = defaultdict(Q)

    def add(p, q, w):
        i, r, x = p
        j, s, y = q
        v = w * x * y
        V[i, j, minus(s, r)] -= v
        V[j, i, minus(r, s)] += v

    for family in families:
        a, terms = row(family)
        slope = sum(z[i] * w for i, r, w in terms if i < n)
        for w, P in family[1]:
            for p, q in combinations(P, 2):
                add(p, q, a * w * slope)
                for t in terms:
                    add(q, t, a * w * z[p[0]] * p[2])
                    add(p, t, -a * w * z[q[0]] * q[2])

    def sparse(phi):
        return [(i, j, s, v) for (i, j, s), v in phi.items() if v]

    return n, cu, cv, delta, sparse(H), sparse(V)


def guess(H, G, Q):
    # This may have arbitrary rounding error. The residual is enclosed separately.
    S = np.linalg.cholesky(G)
    ell, P = np.linalg.eigh(trH(S) @ H @ S)
    v = (S @ P) / np.sqrt(ell)[None, :]
    M = trH(v) @ Q @ v
    cost = (abs(M) ** 2 / (ell[:, None] + ell[None, :])).sum()
    Y = v @ (M / (ell[:, None] + ell[None, :])) @ trH(v)
    return cost, Y


def enclose(H, G, Q, K):
    v = ivcomplex(guess(npcomplex(H), npcomplex(G), npcomplex(Q))[1])
    A = H * G * H
    R = Q - A * v * H - H * v * A
    # norm(Sigma) <= Frobenius. G >= I by construction.
    cap = frob2(K).sqrt() ** 3 * frob2(R) / 2
    assert cap < arb("1e-10"), cap
    return ip(Q + R, v) + arb(0, cap.upper())


class Ball:
    def __init__(self, spec):
        n, cu, cv, delta, H, V = spec
        self.n = n
        self.cu = acb_mat(cu)
        self.cv = acb_mat(cv)
        self.dx = delta
        self.c = [d[0] for d in delta]
        self.D = diag([Q(x, 2) for x in self.c])
        self.eye = identity(n)
        self.id4 = identity(4)
        self.P = diag([1, 0, 0, 0])
        self.C0 = diag(self.c)
        self.hm = diag(
            [
                sum(
                    (cu[i][j] + cv[i][j])
                    * sum(Q(self.c[k], 2) * (cu[k][j] - cv[k][j]) for k in range(n))
                    for j in range(15)
                )
                for i in range(n)
            ]
        )
        self.H = H
        self.V = V
        self.freq = set([s for i, j, s, v in H + V] + delta + [move(O, i) for i in AX])

    def eval(self, k):
        # k contains exact rational cycles, not radians.
        n = self.n
        phases = {s: acb(2 * sum(x * y for x, y in zip(k, s))).exp_pi_i() for s in self.freq}

        def mat(entries):
            m = n + 4
            a = acb_mat(m, m)
            b = acb_mat(m, m)
            for i, j, s, v in entries:
                c = phases[s] * v
                a[i, j] += c
                if s[0]:
                    b[i, j] += c * s[0]
            return a, b * acb(0, 1)

        J, Jp = mat(self.H)
        V, Vp = mat(self.V)
        H, Hp = block(J, n, n), block(Jp, n, n)
        phasesr = [phases[x] for x in self.dx]
        Cv = diag(phasesr) * self.cv
        A = self.cu + Cv
        C = self.cu - Cv
        G = self.eye + C * trH(C)
        D = self.D
        L = C * trH(A) * D - self.hm
        U = self.C0 - L
        Qv = asym(H * U) - Hp * acb(0, 2)
        K = H.inv()
        Kp = -(K * Hp * K)
        E = 2 * ((D * K * D).trace() + (trH(A) * D * K * D * A).trace()).real
        residual = enclose(H, G, Qv, K)
        wind = -4 * ((block(Vp, n, n) * K).trace() + (block(V, n, n) * Kp).trace()).imag
        flat = E - residual + wind
        if all(x == 0 for x in k):
            return flat, arb(0)
        B = -block(J, n, 4, 0, n)
        Bp = -block(Jp, n, 4, 0, n)
        R = K * B
        Rp = Kp * B + K * Bp
        W0 = lift(R, True)
        Wp = lift(Rp, False)
        M = trH(W0) * V * W0
        Mp = asym(trH(Wp) * V * W0) + trH(W0) * Vp * W0
        d = acb_mat([[1 - phases[move(O, i)]] for i in AX])
        dd = (trH(d) * d)[0, 0].real
        assert dd > 0
        P0 = d * trH(d) * (1 / dd)
        Hc = 19 * self.id4 - trH(B) * R
        W = (Hc + P0).inv() - P0
        psi = acb_mat([[-2 * phases[move(O, 0)].conjugate() / dd, 0, 0, 0]])
        dr = acb_mat([[1 - x] for x in phasesr])
        pr = acb_mat([[1 + x] for x in phasesr])
        T = Rp * acb(0, 2) + U * R - 2 * R * self.P + dr * psi
        A1 = D * R
        E0 = -trH(A1) * (self.eye + A * trH(A)) * A1
        E1 = trH(T) * G.inv() * T
        E2 = (-acb(0, 1) * Mp + M * self.P - self.P * M) * 2
        E3 = 2 * trH(A1) * pr * psi + trH(psi) * psi * (4 * dd)
        thermal = 2 * (W * (E0 + E1 + E2 + E3)).trace().real
        return flat, thermal


def enclosures(sides, bits):
    ctx.prec = bits
    F = Ball(symbols())
    threshold = 44 * arb(2).log() / (3 * arb.pi() ** 2)
    assert threshold < arb("1.030048") and threshold > arb("1.030047")

    def decimal(x):
        y = int(float((x * 10**12).mid()) + (0.5 if x > 0 else -0.5))
        assert x > (arb(y) - 1) / 10**12 and x < (arb(y) + 1) / 10**12
        return f"{y/10**12:.12f}"

    rows = []
    for N in sides:
        a = b = arb(0)
        st = time.time()
        for k in product(range(N), repeat=4):
            x, y = F.eval([Q(i, N) for i in k])
            a += x
            b += y
        a /= N**4
        b /= N**4
        e = a - b
        print(N, a, b, e, "elapsed", round(time.time() - st, 2), flush=True)
        if N in (5, 6):
            assert e > threshold
        if N in (2, 3, 4):
            assert e < threshold
        rows.append(
            dict(
                side=N,
                momenta=N**4,
                flat=decimal(a),
                thermal=decimal(b),
                difference=decimal(e),
                margin=decimal(e - threshold),
            )
        )
    return dict(
        scope="Formal sym19 projected Gaussian contraction, finite grids only",
        absolute_error="1e-12",
        threshold=decimal(threshold),
        rows=rows,
    )


class Float:
    """Exploratory quadrature of the same symbols without any claim on the error."""

    def __init__(self, spec):
        n, cu, cv, delta, H, V = spec
        self.n = n
        self.cu = np.array(cu)
        self.cv = np.array(cv)
        self.dx = np.array(delta)
        self.c = self.dx[:, 0]
        self.u = 0.5 * self.c
        self.P = np.diag([1.0, 0, 0, 0])
        self.hm = np.diag((self.cu + self.cv) @ ((self.cu - self.cv).T @ self.u))

        def dense(stencil):
            code = {s: i for i, s in enumerate(sorted({s for i, j, s, v in stencil}))}
            A = np.zeros((len(code), n + 4, n + 4))
            for i, j, s, v in stencil:
                A[code[s], i, j] += int(v.p) / int(v.q)
            return np.array(list(code)), A.reshape(len(code), -1)

        self.H = dense(H)
        self.V = dense(V)

    def eval(self, k):
        n = self.n

        def mat(stencil):
            shifts, m = stencil
            ph = np.exp(1j * shifts @ k)
            return (
                (ph @ m).reshape(n + 4, n + 4),
                ((ph * (1j * shifts[:, 0])) @ m).reshape(n + 4, n + 4),
            )

        J, Jp = mat(self.H)
        V, Vp = mat(self.V)
        H, Hp = J[:n, :n], Jp[:n, :n]
        pr = np.exp(1j * self.dx @ k)
        A = self.cu + pr[:, None] * self.cv
        C = self.cu - pr[:, None] * self.cv
        G = np.eye(n) + C @ trH(C)
        U = np.diag(self.c) - (C @ trH(A)) * self.u[None, :] + self.hm
        K = np.linalg.inv(H)
        Kp = -K @ Hp @ K
        Qv = asym(H @ U) - 2j * Hp
        cost, _ = guess(H, G, Qv)
        DKD = self.u[:, None] * K * self.u[None, :]
        E = 2 * (np.trace(DKD) + np.trace(trH(A) @ DKD @ A)).real
        wind = -4 * np.trace(Vp[:n, :n] @ K + V[:n, :n] @ Kp).imag
        flat = E - cost + wind
        if np.linalg.norm(k) == 0:
            return np.array([flat, 0])
        B, Bp = -J[:n, n:], -Jp[:n, n:]
        R = K @ B
        Rp = Kp @ B + K @ Bp
        W0 = np.vstack((R, np.eye(4)))
        Wp = np.vstack((Rp, np.zeros((4, 4))))
        M = trH(W0) @ V @ W0
        Mp = asym(trH(Wp) @ V @ W0) + trH(W0) @ Vp @ W0
        d = 1 - np.exp(1j * k)
        dd = np.vdot(d, d).real
        proj = np.outer(d, d.conj()) / dd
        W = np.linalg.inv(19 * np.eye(4) - trH(B) @ R + proj) - proj
        psi = -2 * np.exp(-1j * k[0]) * self.P[0] / dd
        T = 2j * Rp + U @ R - 2 * R @ self.P + (1 - pr[:, None]) * psi[None, :]
        X = self.u[:, None] * R
        E0 = -trH(X) @ (np.eye(n) + A @ trH(A)) @ X
        E1 = trH(T) @ np.linalg.solve(G, T)
        E2 = 2 * (-1j * Mp + M @ self.P - self.P @ M)
        E3 = 2 * trH(X) @ ((1 + pr[:, None]) * psi[None, :]) + 4 * dd * np.outer(psi.conjugate(), psi)
        return np.array([flat, 2 * np.trace(W @ (E0 + E1 + E2 + E3)).real])


def float_grid(F, N):
    pts = Counter()
    for vals in product(range(N), repeat=4):
        p = [min(x, N - x) for x in vals]
        pts[tuple(p[:1] + sorted(p[1:]))] += 1
    v = sum(w * F.eval(2 * np.pi / N * np.array(t)) for t, w in pts.items()) / N**4
    return v


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", type=int, default=160)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--float-grid", type=int, nargs="+")
    args = parser.parse_args()
    assert __debug__
    if args.float_grid:
        assert not args.write
        f = Float(symbols())
        for n in args.float_grid:
            a, b = float_grid(f, n)
            print("Numerical grid", n, a, b, a - b, flush=True)
        return
    rec = enclosures([2, 3, 4, 5, 6], args.bits)
    if args.write:
        OUT.write_text(json.dumps(rec, sort_keys=True, indent=2) + "\n")
    else:
        assert rec == json.loads(OUT.read_text())
    print("Verified", sum(x["momenta"] for x in rec["rows"]), "finite momenta.")


if __name__ == "__main__":
    main()
