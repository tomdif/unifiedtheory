"""Finite tests of the Wilson wiring identities. No numerical sampling."""

import argparse
import json
from itertools import product
from pathlib import Path
from flint import arb as A, fmpq as Q, ctx
from wilson_vertical_hodge import power, double, tr, upper

ROOT = Path(__file__).resolve().parents[1]
PATH = ROOT / "data" / "wilson_wiring_length.json"


def windows(K, L):
    n = 2 * L
    pairs = list(product(range(len(K) ** 2), repeat=2))
    triples = list(product(range(len(K) ** 2), repeat=3))
    x = tr(power(K, n)) ** 2
    y = tr(power(K, 2 * n))
    norm = 2 * (x + y)
    P, M, D = {}, {}, {}
    # P = 2 S, M = 2 A, D = A / S
    for t in range(1, n):
        T = power(K, t)
        u, v = double(T), double(T, True)
        P[t] = {(a, b): u[a][b] + v[a][b] for a, b in pairs}
        M[t] = {(a, b): u[a][b] - v[a][b] for a, b in pairs}
        D[t] = {i: Q(M[t][i], P[t][i]) for i in pairs}
    info = {}
    errors = []
    for t in range(1, n):
        info[t] = Q(0)
        loss = Q(0)
        for a, b in pairs:
            s = P[t][a, b] * P[n - t][b, a]
            info[t] += Q(s, norm) * D[t][a, b] ** 2
            loss += Q(s, norm) * (1 - abs(D[t][a, b])) / 2
            u, v = P[t][a, b] + M[t][a, b], P[t][a, b] - M[t][a, b]
            u1, v1 = P[n - t][b, a] + M[n - t][b, a], P[n - t][b, a] - M[n - t][b, a]
            corner = [u * u1, u * v1, v * u1, v * v1]
            aa, bb, cc, dd = corner
            assert aa * dd == bb * cc
            assert min(aa + bb, cc + dd) <= sum(min(i, j) for i in [aa, bb] for j in [cc, dd])
            assert Q(min(aa + bb, cc + dd), 4) == s * (1 - abs(D[t][a, b])) / 2
        assert 2 * loss <= 1 - info[t] <= 4 * loss
        assert 0 <= info[t] <= 1
        if t <= L:
            # square of (7)
            za = tr(power(K, 2 * t)) ** 2 - tr(power(K, 4 * t))
            zb = tr(power(K, 2 * (n - t))) ** 2 + tr(power(K, 4 * (n - t)))
            assert info[t] ** 2 <= Q(za * zb, (x + y) ** 2)
            errors.append(upper(A(loss.p) / loss.q, 15))
    assert info[L] == Q(x - y, x + y)
    assert all(info[t] >= info[t + 1] for t in range(1, n - 1))
    count = 0
    total = Q(0)
    for w in range(1, L):
        for u in range(1, L - w + 1):
            v = n - w - u
            first, second = Q(0), Q(0)
            for a, b in pairs:
                assert sum(M[w][a, j] * M[u][j, b] for j in range(len(K) ** 2)) == 2 * M[w + u][a, b]
                assert sum(P[w][a, j] * P[u][j, b] for j in range(len(K) ** 2)) == 2 * P[w + u][a, b]
            for a, b, c in triples:
                p = Q(P[w][a, b] * P[u][b, c] * P[v][c, a], 2 * norm)
                U = D[w][a, b]
                V = D[u][b, c]
                W = D[w + u][a, c]
                first += p * U**2 * (1 - V**2)
                second += p * (U * V - W) ** 2
            assert info[w] - info[w + u] == first + second
            assert 0 <= first <= 1 - info[u] and second >= 0
            if u == 1:
                total += first + second
            count += 1
    assert 1 - info[1] + total == Q(2 * y, x + y)
    return dict(
        dimension=len(K), L=L, compared=count, balanced=str(info[L]), bayes_error_uppers=errors
    )


def alternating(K, D):
    # The weights are indexed separately by the two parities.
    states = list(product(range(len(K)), repeat=D))

    def weight(e, o):
        w = 1
        for i in range(D):
            w *= K[e[i]][o[i]] * K[o[i]][e[(i + 1) % D]]
        return w

    b = [[weight(e, o) for o in states] for e in states]
    cols = list(zip(*b))
    r = list(map(sum, b))
    c = list(map(sum, cols))
    z = sum(r)
    assert z == tr(power(K, 2 * D))
    mid = D // 2
    avg = Q(sum(w * e[0] for e, w in zip(states, r)), z)
    F = [e[0] - avg for e in states]
    G = [e[mid] - avg for e in states]

    def expect(kernel, den, v):
        return [sum(x * y for x, y in zip(row, v)) / d for row, d in zip(kernel, den)]

    def dot(f, g):
        return sum(w * x * y for w, x, y in zip(r, f, g)) / z

    def step(v):
        return expect(b, r, expect(cols, c, v))

    ref = dot(F, G)
    assert ref > 0
    v = G
    for i in range(mid + 1):
        assert dot(F, v) == ref
        v = step(v)
    assert dot(F, v) != ref
    # Chebyshev numerator on the high-pass complement.
    t = Q(5, 6)
    u = [2 * x / t - y for x, y in zip(step(G), G)]
    v = G
    a, w = Q(1), 2 / t - 1
    for i in range(1, mid):
        v, u = u, [4 * x / t - 2 * y - z for x, y, z in zip(step(u), u, v)]
        a, w = w, 2 * (2 / t - 1) * w - a
    assert dot(F, u) == w * ref
    assert dot(F, step(G)) == dot(step(F), G)
    return dict(dimension=len(K), D=D, assignments=len(states) ** 2, degree=mid, covariance=str(ref))


def cutoffs():
    assert A(7).cosh() > 548 and A(13).cosh() > 221200
    assert A("0.116") / 4 + 1 / A(548) < 3 / A(97)
    assert A("0.000048") / 4 + 1 / A(221200) < 1 / A(60100)
    assert 1 + A(11).exp() + A(-11).exp() < 60100
    out = []
    for z in [7, 13]:
        for D in [16, 24, 100, 512, 1024, 4096, 16384]:
            v = 1 - (A(z) / D) ** 2
            eta = (2 / v - 1).acosh() * D / 2
            assert eta > z
            q = A(1) / eta.cosh()
            out.append(dict(D=D, root_cutoff=z, high_tail_upper=upper(q, 20)))
    return out


def thresholds():
    g = A("0.15522095")
    ans = []
    for p in [14, 32, 64, 128, 256, 512, 1024]:
        N = 2**p

        def score(w):
            a = (-g * (2 * w)).exp()
            cost = (A(N) / (4 * w)) ** 3 * a * (1 + a)
            return cost, ((2 * cost).expm1() / 2).sqrt()

        lo, hi = 899, 12 * p + 900
        while hi - lo > 1:
            w = (hi + lo) // 2
            if score(w)[1] < 1 / A(60100):
                hi = w
            else:
                lo = w
        assert 900 <= hi <= N // 4 and (lo == 899 or score(lo)[1] > 1 / A(60100))
        s, b = score(hi)
        ans.append(dict(log2_N=p, width=hi, excess_upper=upper(s, 30), D_upper=upper(b, 22)))
    return ans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--output", type=Path, default=PATH)
    args = parser.parse_args()
    if not __debug__ or args.bits < 192:
        raise RuntimeError("Use assertions and at least 192 bits")
    ctx.prec = args.bits
    K = [[4, 1], [1, 3]]
    T = [[5, 2, 1], [2, 6, 2], [1, 2, 7]]
    tests = [windows(k, L) for k in [K, T] for L in [3, 4, 6, 8, 12]]
    parity = [alternating(k, D) for k in [K, T] for D in ([2, 4, 6, 8] if len(k) == 2 else [2, 4])]
    data = dict(
        filters=cutoffs(), trace_thresholds=thresholds(), window_tests=tests, even_odd_tests=parity
    )
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print(
        "bridges",
        sum(t["compared"] for t in tests),
        "parity assignments",
        sum(t["assignments"] for t in parity),
        "precision",
        args.bits,
    )
    print(data["trace_thresholds"])


if __name__ == "__main__":
    main()
