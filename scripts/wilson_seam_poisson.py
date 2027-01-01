"""Local Poisson checks. No Wilson spectral data are inferred from the finite models."""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from pathlib import Path
from flint import fmpq as Q, fmpq_mat as Mat, arb as A, ctx
from wilson_scalar_flow import directed

ROOT = Path(__file__).resolve().parents[1]
PATH = ROOT / "data" / "wilson_seam_poisson.json"


def hi(v, places=14):
    return directed(v.upper(), places, True)


def lo(v, places=14):
    return directed(v.lower(), places)


def interval(x):
    return A(x.p) / x.q


def cutoffs():
    # Exact comparisons of squared inequalities on a 1/8 grid using balls
    # only for the exponential tail and square roots.
    assert A(3).log() > 1
    assert A("0.25").exp() < 2 and 4 * A("-0.75").exp() < 2
    rows = []
    for D, m in [(7, 0), (11, 2), (12, 4), (17, 4), (22, 5), (33, 6)]:
        R = D - 2 * m
        H = R * R - 4

        def values(i):
            t = F(min(i, D * 8 - i), 8) - m
            if t < 0:
                h = (-(A(3) ** (A(-t.numerator) / t.denominator) - 1) / 4).exp() / 2
                w = F(1)
            else:
                h = (A(1) / 4 + (A(t.numerator) / t.denominator) ** 2).sqrt()
                c = min(t, F(R, 2) - 1)
                w = 1 - (2 * c * c + 4 * c * (t - c)) / H
            if i * 2 > D * 8:
                w = 1 - w
            assert 0 <= w <= 1 and h > 0
            assert w * (1 - w) * H <= 2 * (max(t, 0) ** 2 + F(1, 4)) if t >= 0 else w * (1 - w) == 0
            return h, A(w.numerator) / w.denominator

        grid = [values(i) for i in range(D * 8 + 1)]
        c1, c2 = A(0), A(0)
        count = 0
        for i, (h, w) in enumerate(grid):
            for j in range(i + 1, min(i + 9, len(grid))):
                g, v = grid[j]
                scale = (j - i) * (h * g).sqrt() / 8
                a = abs(w - v) * H / (4 * scale)
                d = abs(h * h - g * g) / (2 * scale)
                assert a < 1 and d < 1
                c1 = c1.max(a)
                c2 = c2.max(d)
                count += 1
        rows.append(dict(D=D, buffer=m, pairs=count, max_W_upper=hi(c1), max_h_upper=hi(c2)))
    return rows


def basis_chain(L, z, s, enumerate_states=False):
    # Binary ring of 2L spins. Ordinary edge tanh coefficient z, seams s.
    # Score with respect to the two common log couplings (atanh(s)).
    N = 2 * L
    assert 0 <= s <= z < 1
    r = [s if i % L == 0 else z for i in range(N)]
    pairs = list(combinations(range(N), 2))
    index = {p: i for i, p in enumerate(pairs)}
    # Generator on centered pair monomials. Conditional spin means are linear.
    M = Mat(len(pairs), len(pairs))
    X = Mat(len(pairs), 1)
    for a, (i, j) in enumerate(pairs):
        M[a, a] = 2
        if (i, j) in [(0, 1), (L, L + 1)]:
            X[a, 0] = 1
        for k, l in [(i, j), (j, i)]:
            u, v = r[k - 1], r[k]
            for d, c in [(-1, u * (1 - v * v)), (1, v * (1 - u * u))]:
                nxt = (k + d) % N
                if nxt != l:
                    b = index[tuple(sorted((nxt, l)))]
                    M[b, a] -= c / (1 - u * u * v * v)

    def path(a, b):
        val, der = Q(1), Q(0)
        for i in range(a, b):
            k = i % N
            val, der = val * r[k], der * r[k] + val * (1 - r[k] ** 2) * int(k % L == 0)
        return val, der

    # Exact dual covector <X,f_ij> by differentiation of the ring transfer.
    den, dd = path(0, N)
    den += 1
    V = Mat(1, len(pairs))
    av = {}
    for a, (i, j) in enumerate(pairs):
        x, dx = path(i, j)
        y, dy = path(j, i + N)
        av[i, j] = (x + y) / den
        V[0, a] = (dx + dy - av[i, j] * dd) / den
    C = (1 - s * s) ** 2 * z ** (N - 2) / den**2
    var = (V * X)[0, 0]
    assert var == 2 * (1 - av[0, 1] ** 2 + C)
    if enumerate_states:
        # Independently enumerate the whole spin law. Check every entry
        # of the covariance row and the generator on each basis vector.
        Z = Q(0)
        moments = Mat(1, len(pairs))
        corr = Q(0)
        for x in product([-1, 1], repeat=N):
            weight = Q(1)
            for i in range(N):
                weight *= 1 + r[i] * x[i] * x[(i + 1) % N]
            Z += weight
            f = x[0] * x[1] - av[0, 1]
            g = x[L] * x[L + 1] - av[L, L + 1]
            corr += weight * f * g
            fs = Mat(1, len(pairs), [x[i] * x[j] - av[i, j] for i, j in pairs])
            moments += fs * (weight * (f + g))
            act = fs * M
            changes = []
            for i in range(N):
                a = r[i - 1] * x[i - 1]
                b = r[i] * x[(i + 1) % N]
                changes.append(x[i] - (a + b) / (1 + a * b))
            for k, (i, j) in enumerate(pairs):
                assert act[0, k] == x[i] * changes[j] + x[j] * changes[i]
        assert corr == C * Z and moments == V * Z
    D = L - 1
    m = 0 if D < 7 else (1 if D <= 10 else 2)
    H = (D - 2 * m) ** 2 - 4
    eta = Q(16, H)
    K = Mat(M)
    for i in range(len(pairs)):
        K[i, i] += eta
    # Exact shifted inverse and the optimum in (5).
    u = K.solve(X)
    h = K.solve(u)
    norm = (V * h)[0, 0] * eta**2

    def B(f):
        return M * (M * f + f * (2 * eta))

    assert 0 < norm < var
    assert (V * (X - B(h)))[0, 0] == norm
    assert K * (K * h) == X
    # Polynomial trials, evaluated using only positive-degree moments.
    # b(X,Y)=<X,P(L)Y> uses the covariance covector V on pair coordinates.
    for t in [Q(0), Q(1, 16), Q(1, 4)]:

        def p(f):
            return (f * 4 - M * f) * t

        def trial(f):
            return B(p(f))

        gain = (V * (trial(X) * 2 - K * (K * trial(p(X)))))[0, 0]
        err = K * (p(X) - h)
        # err = (K p - 1/K) X. Use its polynomial action again
        # to realize the second entry of the quadratic form.
        delta = (V * (K * p(B(err)) - K.solve(B(err))))[0, 0]
        assert delta >= 0 and var - gain == norm + delta
    eps = (-(A(3) ** m - 1) / 2).exp()
    rhs = interval(norm).sqrt() + 3 * eps * interval(var).sqrt() / (8 * H)
    assert interval(C).sqrt() < rhs
    return dict(
        L=L,
        bulk=str(z),
        seam=str(s),
        states_enumerated=2**N if enumerate_states else 0,
        pair_dimension=len(pairs),
        covariance_lower=lo(interval(C), 21),
        resolvent_squared_upper=hi(interval(norm)),
        covariance_bound_upper=hi(rhs**2),
    )


def wilson():
    a = F(7, 40)
    assert sum((-1) ** i * a ** (2 * i) / factorial(2 * i) for i in range(4)) ** 4 > F(94, 100)
    assert A("-40").exp() < A("4.25e-18")
    b = A(23) / 10
    rows = []
    for L in [1750, 2048, 4096, 8192, 16384, 32768, 65536, 2**20]:
        H = (L - 9) ** 2 - 4
        V = (4 * L) ** 3
        delta = 3 * A("-40").exp() / (8 * H)
        mass = 6 * b * V
        net = A(7) / 40 - delta * mass.sqrt()
        assert net > 0
        row = dict(
            L=L,
            V=V,
            error_upper=hi(delta * mass.sqrt(), 25),
            integrated_test_allowance_lower=lo(net**2, 19),
            relative_variance_allowance_lower=lo(net**2 / mass, 35),
        )
        for name, J in [
            ("link_HB", A(3)),
            ("link_diffusion", 3 * b),
            ("slice_HB", A(2)),
            ("temporal_diffusion", 2 * b),
        ]:
            eta = 8 * J / H
            row[name] = dict(
                eta_upper=hi(eta, 19), per_site_poisson_sq_allowance_lower=lo((net / eta) ** 2 / V)
            )
        rows.append(row)
    return rows


def controlled():
    # A direct scale check at an input already proved separately for unequal couplings.
    b = A(3) / 4

    def value(L):
        H = (L - 9) ** 2 - 4
        eta = 24 * b / H
        return (eta / (A("0.036") + eta) + 3 * A("-40").exp() / (8 * H)) * (
            6 * b * (4 * L) ** 3
        ).sqrt()

    assert value(2**31) > A("0.175") > value(2**32)
    return [dict(L=L, angle_upper=hi(value(L))) for L in [2**31, 2**32, 2**33]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--output", type=Path, default=PATH)
    arg = parser.parse_args()
    assert arg.bits >= 192
    ctx.prec = arg.bits
    C = cutoffs()
    W = wilson()
    K = controlled()
    M = []
    for L in [4, 5, 7, 9, 12]:
        for s in [Q(0), Q(1, 2), Q(2, 3)]:
            M.append(basis_chain(L, Q(2, 3), s, L == 4))
    data = dict(cutoffs=C, wilson_at_b_2_30=W, controlled_at_b_3_4=K, binary_cases=M)
    arg.output.write_text(json.dumps(data, indent=2) + "\n")
    print(
        "Verified",
        sum(r["pairs"] for r in C),
        "cutoff pairs and",
        len(M),
        "exact cases at",
        arg.bits,
        "bits",
    )
    print(W[3])
    print(K)


if __name__ == "__main__":
    main()
