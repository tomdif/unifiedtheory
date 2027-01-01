"""Finite checks for WILSON_VERTICAL_HODGE, TWO_WIRINGS and SEAM_WINDINGS.

Only the displayed arithmetic, finite models and constants are tested.
No estimates of low Wilson modes are used. Requires python-flint.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
from flint import arb as A, acb as C, ctx
from wilson_scalar_flow import directed

PATH = Path(__file__).resolve().parents[1] / "data" / "wilson_vertical_hodge.json"


def upper(v, n=14):
    return directed(v.upper(), n, True)


def lower(v, n=14):
    return directed(v.lower(), n)


def cheb(n, x):
    a, b = 1, x
    for _ in range(n):
        a, b = b, 2 * x * b - a
    return a


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def multiply(X, Y):
    cols = list(zip(*Y))
    return [[dot(row, col) for col in cols] for row in X]


def power(X, n):
    Y = [[int(i == j) for i in range(len(X))] for j in range(len(X))]
    for _ in range(n):
        Y = multiply(Y, X)
    return Y


def double(X, swap=False):
    indices = list(product(range(len(X)), repeat=2))
    return [
        [X[i][l] * X[j][k] if swap else X[i][k] * X[j][l] for k, l in indices] for i, j in indices
    ]


def tr(X):
    return sum(row[i] for i, row in enumerate(X))


def entrywise(X, Y, f):
    return [[f(a, b) for a, b in zip(r, s)] for r, s in zip(X, Y)]


def replica():
    # Exact quadrature on double cuts for two strictly positive definite,
    # entrywise positive symmetric kernels. All four corners are evaluated.
    rows = []
    for K in [[[5, 1], [1, 3]], [[9, 2, 1], [2, 8, 3], [1, 3, 7]]]:
        for L in [3, 6, 9, 12]:
            c = tr(power(K, 2 * L)) ** 2
            d = tr(power(K, 4 * L))
            assert 0 < d < c
            ratio = F(c - d, c + d)
            for w in range(1, L):
                X = power(K, w)
                Y = double(power(K, L - w))
                a, b = double(X), double(X, True)
                total = entrywise(a, b, lambda x, y: x + y)
                diff = entrywise(a, b, lambda x, y: x - y)
                signed = entrywise(diff, total, F)
                assert entrywise(total, signed, lambda x, f: x * f) == diff
                second = entrywise(diff, signed, lambda x, f: x * f)

                def weight(U, V):
                    return tr(multiply(multiply(U, Y), multiply(V, Y)))

                assert [weight(U, V) for U, V in product([a, b], repeat=2)] == [c, d, d, c]
                assert weight(total, total) == 2 * (c + d)
                assert weight(total, diff) == weight(diff, total) == 0
                assert F(weight(diff, diff), weight(total, total)) == ratio
                variance = weight(second, total) / weight(total, total)
                assert 0 < ratio <= variance < 1
                if w in [1, L - 1]:
                    rows.append(
                        dict(
                            states=len(K),
                            L=L,
                            w=w,
                            correlation=str(ratio),
                            sign_variance_upper=upper(
                                A(variance.numerator) / variance.denominator, 16
                            ),
                        )
                    )
    return dict(verified_cases=2 * sum(t - 1 for t in [3, 6, 9, 12]), examples=rows)


def nearest():
    # Exact inverse of the stationary covariance on a finite chain,
    # and exact moment cancellations for the two endpoint derivatives.
    count = 0
    for z in [F(1, 7), F(1, 2), F(25, 26)]:
        for D in [2, 3, 7, 12, 20]:
            x = (z + 1 / z) / 2
            assert cheb(D, x) == (z**D + z ** (-D)) / 2
            cov = [[z ** abs(i - j) for j in range(D + 1)] for i in range(D + 1)]
            H = [
                [
                    (1 if i in [0, D] else 1 + z * z) if i == j else (-z if abs(i - j) == 1 else 0)
                    for j in range(D + 1)
                ]
                for i in range(D + 1)
            ]
            assert multiply(H, cov) == [
                [(1 - z * z) * int(i == j) for i in range(D + 1)] for j in range(D + 1)
            ]
            col = [1] + [0] * D
            for _ in range(D):
                assert col[-1] == 0
                col = [dot(row, col) for row in H]
            assert col[-1] == (-z) ** D
            count += 1
    return count


def jacobi():
    # Free interior with fixed exteriors. Hessian diagonal 5/4,
    # off-diagonal -1/2. Thus J=1. The sine basis gives an independent
    # scalar spectral sum for testing both resolvent and residue bounds.
    rows = []
    for D in [3, 6, 12, 20, 32]:
        z = A(1) / 2
        diag = 1 + z * z
        spec = []
        for i in range(1, D + 2):
            t = A.pi() * i / (D + 2)
            x = diag - t.cos()
            m = 2 * t.sin() ** 2 / (D + 2)
            spec.append((x, m, (-1) ** (i - 1) * m))
        var = sum(m / x for x, m, v in spec)
        cov = sum(v / x for x, m, v in spec)
        assert 0 < cov < var
        lam = A(1) / 3
        w = 1 + lam
        for k in [-4, -1, 0, 1, 2]:
            y = A(2) ** k
            delta = C(-w, y)
            r = sum(v / (x + delta) for x, m, v in spec)
            d0, d1 = C(1), diag + delta
            for _ in range(D):
                d0, d1 = d1, (diag + delta) * d1 - z * z * d0
            assert r.overlaps(z**D / d1)
            a = (y * (D - 1) / D).asinh()
            cost = (1 + (D * (w + y) / y) ** 2).sqrt()
            assert abs(r) < var * cost * (-D * a).exp()
        for p in range(1, D):

            def P(t):
                return t**p * cheb(D - p - 1, t)

            pv = P(w)
            assert pv > 1
            assert all(x > lam or x < lam for x, _, _ in spec)
            assert all(x > w or x < w for x, _, _ in spec)
            low = sum(P(w - x) * v / x for x, m, v in spec if x < lam)
            left = sum(P(w - x) * v / x for x, m, v in spec if x < w)
            cost = 4 * (1 + 3 * D) / (A.pi() * 2**p)
            assert abs(pv * cov - left) < cost * var
            assert abs(pv * cov - low) < (1 + cost) * var
        rows.append(
            dict(
                distance=D,
                polynomials=D - 1,
                vertical_points=5,
                endpoint_correlation_upper=upper(cov / var, 18),
            )
        )
    return rows


def quaternion(x, y):
    a, b, c, d = x
    u, v, w, t = y
    return (
        a * u - b * v - c * w - d * t,
        a * v + b * u + c * t - d * w,
        a * w - b * t + c * u + d * v,
        a * t + b * w - c * v + d * u,
    )


def winding():
    e = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    for a, b in product(e, repeat=2):
        bstar = tuple([b[0]] + [-r for r in b[1:]])
        trace = sum(quaternion(quaternion(a, x), bstar)[i] for i, x in enumerate(e))
        assert trace == 4 * a[0] * b[0]
    R = 512
    assert F(144, R - 144) < F(1, 2)
    assert 72 * R * F(1, 200 * R) < 1
    rows = []
    for d, N in product([2, 4], [8, 12, 16, 32, 64]):
        V = N**3
        g = min(F(1, 2 * R), F(1, 12 * V), F(N * N, 64 * V * (N + 1) * R ** (N + 1) * d ** (N - 1)))
        odd = F(N * N, d ** (N - 1))
        assert 8 * V * (N + 1) * R ** (N + 1) * g <= odd / 8
        assert 16 * V * (N + 1) * R ** (N + 1) * g <= F(V, d ** (N - 1))
        assert (-6 * V * A(g.numerator) / g.denominator).exp() > A(1) / 2
        # Log lower bound on ||F||/(V g^3), for b=g^{-2N}.
        m = (A(g.denominator) / g.numerator).log()
        gain = (N + 4) * m + (A(N * N) / (16 * V * d ** (N - 1))).log()
        assert gain > N * N
        rows.append(dict(d=d, N=N, neg_log_g_upper=upper(m, 8), log_relative_sd_lower=lower(gain, 8)))
    return rows


def coeff(D, p, t):
    w = 1 + t / 2
    den = w**p * ((D - p - 1) * w.acosh()).cosh()
    arc = 4 * (1 + 3 * D) / (A.pi() * 2**p)
    return (1 + arc) / den


def thresholds():
    a = F(587, 100)
    assert (1 - F(22, 1024)) * 6 * (1 - F(3, 2 * 1024**2)) > a
    assert sum(a ** (2 * i) / factorial(2 * i) for i in range(9)) > 176
    assert F(4 * (1 + 3 * 1024), 3 * 1024**2) < F(1, 250)
    assert F(1, 40) + (1 + F(1, 250)) / 176 < F(3, 97)
    rows = []
    for D in [1024, 1700, 2048, 4096, 8192, 16384, 65536]:
        p = (D * D - 1).bit_length()
        assert 2 ** (p - 1) < D * D <= 2**p
        B = coeff(D, p, A(36) / D**2)
        assert B < (1 + A(1) / 250) / 176
        cost = B + A(1) / 40
        assert (1 - cost) / (1 + cost) > A(94) / 100
        rows.append(
            dict(
                D=D,
                p=p,
                B_upper=upper(B),
                sign_weight_budget_lower=lower(4 * (A(3) / 97 - B)),
                purity_lower_if_weight_at_most_tenth=lower((1 - cost) / (1 + cost)),
            )
        )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--output", type=Path, default=PATH)
    arg = parser.parse_args()
    assert arg.bits >= 192
    ctx.prec = arg.bits
    data = dict(
        nearest_exact=nearest(),
        jacobi=jacobi(),
        two_wirings=replica(),
        winding=winding(),
        thresholds=thresholds(),
    )
    arg.output.write_text(json.dumps(data, indent=2) + "\n")
    print("Verified exact kernels, spectral examples and constants at", arg.bits, "bits")
    print(data["thresholds"][0])


if __name__ == "__main__":
    main()
