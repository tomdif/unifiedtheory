"""Wilson open two-slice elementary covariance at b=1.02.

Arb coefficient enclosures, exact integer polynomial products and Bernstein signs.
All three-variable products use Kronecker substitution with sufficient padding.
"""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, factorial
from pathlib import Path
from flint import fmpz_poly as Poly, fmpz_mat as Mat, arb, ctx

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "data/wilson_two_slice_square.json"
if not __debug__:
    raise RuntimeError("Assertions required.")

V = 2**60
B = None


def upper(a):
    return int(a.upper().ceil().unique_fmpz())


def up(x):
    return upper(x * 10**10)


def char(j, x=None):
    if x is None:
        x = B
    return x.bessel_i(j + 1) / x.bessel_i(1)


def alpha(n):
    return 2 * (n + 1) * (char(n + 1) + (n / B - char(1)) * char(n))


def radial(n, x):
    return 2 * x.bessel_i(n + 1) / x


@lru_cache(None)
def projections(j, l):
    # Product Casimir minus the two scalar Casimirs, divided by two.
    dim = (j + 1) * (l + 1)
    K = Mat(dim, dim)
    for a in range(j + 1):
        for r in range(l + 1):
            i = a * (l + 1) + r
            K[i, i] = (j - 2 * a) * (l - 2 * r)
            if a > 0 and r < l:
                K[i - l, i] = 2 * a * (l - r)
            if a < j and r > 0:
                K[i + l, i] = 2 * r * (j - a)
    eye = Mat(dim, dim)
    for i in range(dim):
        eye[i, i] = 1
    ns = list(range(abs(j - l), j + l + 1, 2))

    def eig(n):
        return (n * (n + 2) - j * (j + 2) - l * (l + 2)) // 2

    P = {}
    for n in ns:
        M = eye
        den = 1
        for m in ns:
            if m != n:
                M = M * (K - eig(m) * eye)
                den *= eig(n) - eig(m)
        assert M * M == M * den
        assert sum(M[i, i] for i in range(dim)) == den * (n + 1)
        P[n] = M, den
    return P


def cheb(n):
    x = Poly([-1, 2])
    T = [Poly([1]), x]
    for _ in range(2, n + 1):
        T.append(2 * x * T[-1] - T[-2])
    return T


def ber(d, n):
    # Multiply power coefficients by this integer matrix to obtain the
    # coefficients in x^i (1-x)^(d-i), without normalizing factors.
    assert d >= n
    return Mat(
        d + 1,
        n + 1,
        [comb(d - k, i - k) if i >= k else 0 for i in range(d + 1) for k in range(n + 1)],
    )


def test_sign(T, W, H):
    # Frequency zero is at H. All radial powers are below W.
    assert T.degree() < W * W * (2 * H + 1)

    def stride(i, j, t):
        return i * W + j + t * W * W

    for t in range(1, H + 1):
        assert all(
            T[stride(i, j, H + t)] == T[stride(i, j, H - t)] for i in range(W) for j in range(W)
        )
    C = cheb(H)
    K = Mat(H + 1, H + 1, [C[t][i] * (2 if t else 1) for i in range(H + 1) for t in range(H + 1)])
    bZ = ber(H, H) * K
    bX = ber(W - 1, W - 1)
    U = bZ * Mat(
        H + 1,
        W * W,
        [T[stride(i, j, H + t)] for t in range(H + 1) for i in range(W) for j in range(W)],
    )
    for z in range(H + 1):
        X = Mat(W, W, [U[z, j] for j in range(W * W)])
        Y = bX * X * bX.transpose()
        assert all(v > 0 for v in Y.entries())
    return {"degrees": [W - 1, W - 1, H], "strict_positive": W * W * (H + 1)}


def tail(R, L, N, J):
    # Uniform operator error before dividing by the constant term.
    x = B * R
    assert N % 2 == 1
    n = N + 1
    assert x / 2 / (n // 2 + 1) < arb(1) / 2
    D = 2 * (x / 2) ** n / (factorial(n // 2) * factorial(n // 2 + 1))

    def w(l):
        return (B / 2) ** l / factorial(l + 1)

    # Terms of the remaining temporal majorant decrease geometrically.
    l = L + 1
    assert l > J and x / (2 * (l - J + 2)) < 1
    assert arb(l + 2) ** 3 / (l + 1) ** 3 * (B / 2) / (l + 2) < arb(1) / 2
    temporal = 2 * (l + 1) ** 3 * w(l) * radial(l - J, x) ** 2
    trunc = D * 2 * radial(0, x) * sum((i + 1) ** 3 * w(i) for i in range(l))
    # Product basis rescaling increases any entry error by at most two.
    rounded = arb(2 * (J + 1) ** 2 * (N + 1) ** 2 * (2 * L + 1)) / V
    err = trunc + temporal + rounded
    assert err < arb(5) / 10**7
    den = (-B).exp() / radial(0, B)
    assert den - err > arb(3) / 10
    assert 2 * err / (den - err) < arb(4) / 10**6
    return {"temporal_e10": up(temporal), "radial_e10": up(trunc), "total_e10": up(err)}


class Fields:
    def __init__(self, R, L, N, J):
        self.R, self.L, self.N, self.J = R, L, N, J
        self.p = 2 * J
        self.W = self.p * N + 3
        self.H = self.p * L + (1 if J == 2 else 0)
        self.error = tail(R, L, N, J)

    def stride(self, p, q, t):
        return p * self.W + q + t * self.W**2

    @lru_cache(None)
    def coeffs(self, j, l, i, s, a, r):
        c = {}
        for n, (P, d) in projections(j, l).items():
            z = int(P[i * (l + 1) + s, a * (l + 1) + r])
            if z:
                for p in range(n, self.N + 1, 2):
                    c[p] = c.get(p, arb(0)) + arb(z) * (self.R * B / 2) ** p / (
                        d * factorial((p - n) // 2) * factorial((p + n) // 2 + 1)
                    )
        return c

    def mat(self, j, k, i, h, a, b):
        # Row (i,h), column (a,b), phase exp(i*(k-2h)*theta) removed.
        assert i + h == a + b
        sums = {}
        L = self.L
        for l in range(L + 1):
            for r in range(l + 1):
                s = r + a - i
                if not 0 <= s <= l:
                    continue
                factor = (1 - 2 * ((s - r) % 2)) * (l + 1) * char(l) * comb(l, r) / comb(l, s)
                for p, hp in self.coeffs(j, l, i, s, a, r).items():
                    for q, kq in self.coeffs(k, l, h, l - s, b, l - r).items():
                        key = (p, q, 2 * s - l)
                        sums[key] = sums.get(key, arb(0)) + factor * hp * kq
        v = [0] * self.stride(0, 0, 2 * L + 1)
        t = v.copy()
        for (p, q, d), z in sums.items():
            u = int((z * V + arb(1) / 2).lower().floor().unique_fmpz())
            assert abs(z * V - u) < 1
            v[self.stride(p, q, d + L)] = u
            m = 4 * comb(j, a) * comb(k, b)
            n = comb(j, i) * comb(k, h)
            assert m % n == 0
            t[self.stride(p, q, L - d)] = u * (m // n)
        # Second polynomial is four times the reversed entry of the adjoint.
        return Poly(v), Poly(t)

    def fourth(self, j, k):
        result = Poly([])
        for r in range(j + k + 1):
            rows = list(range(max(0, r - k), min(r, j) + 1))
            block = {(i, a): self.mat(j, k, i, r - i, a, r - a) for i in rows for a in rows}
            Q = {
                (i, a): sum((block[u, i][1] * block[u, a][0] for u in rows), Poly([]))
                for i in rows
                for a in rows
            }
            result += sum((Q[i, a] * Q[a, i] for i in rows for a in rows), Poly([]))
        return result

    def square(self):
        assert self.J == 2 and self.R == 3
        m = self.mat(0, 0, 0, 0, 0, 0)[0] ** 4
        q = Poly([])
        for j in [1, 2]:
            for k in [1, 2]:
                aa = upper(alpha(j) * alpha(k) * 10**8)
                assert aa > 0
                q += self.fourth(j, k) * aa
        l = [0] * (self.W * self.W * 3)
        a, b, c, d = 415000, 3400, 80500, 345000
        for i, j, t, price in [
            (0, 0, 0, a),
            (2, 0, 0, 9 * b),
            (0, 2, 0, 9 * b),
            (2, 2, 0, 81 * c),
            (1, 1, 1, 9 * d // 2),
            (1, 1, -1, 9 * d // 2),
        ]:
            assert 9 * d % 2 == 0
            l[self.stride(i, j, t + 1)] = price
        # Zero-pad by one frequency for the signed scalar product term.
        T = m * Poly(l) * 16 - q * Poly([0] * (self.W * self.W) + [1])
        return {**test_sign(T, self.W, self.H), **self.error}

    def pair(self):
        assert self.J == 1 and self.R == 5
        w = self.W
        a, t = self.mat(1, 1, 0, 1, 0, 1)
        c, u = self.mat(1, 1, 0, 1, 1, 0)
        numer = (a - c) * (t - u)
        den = self.mat(0, 0, 0, 0, 0, 0)[0] ** 2
        coeff = [0] * (w * 2 + 1)
        coeff[0] = 9300
        coeff[2] = coeff[2 * w] = 25 * 900
        assert (1 + arb(8) / 10**6) ** 2 - 1 < arb(1) / 1000
        T = 4 * den * Poly(coeff) - numer * 10**5
        return {**test_sign(T, w, self.H), **self.error}


def scalar_checks():
    eps = arb(4) / 10**6
    low = sum((j + 1) * alpha(j) for j in (1, 2))
    err = low**2 * 4 * (1 + eps) ** 3 * eps
    high = arb(0)
    partial = low
    for j in range(3, 13):
        w = (j + 1) * alpha(j)
        high += w * (2 * partial + w) * char(j, 4 * B) ** 4
        partial += w
    # Sum (j+1)*alpha(j) over j>=13, dropping the fourth powers.
    j = 13
    tail = 4 * (j + 1) ** 2 * (j / B + 1) * (B / 2) ** j / factorial(j + 1)
    assert ((arb(j + 2) / (j + 1)) ** 2 * ((j + 1) / B + 1) / (j / B + 1) * (B / 2) / (j + 2)) < arb(
        1
    ) / 2
    high += tail * (2 * partial + tail)
    assert high + err < arb(18) / 10000
    # Both upper estimates are affine in the squared field inclusive of B.
    K = B * B * (5 + 20 * arb(246) / 1000)
    assert K < arb(10321) / 1000
    for n in range(4096):
        x0 = (5 * B) ** 2 * n / 4096
        x1 = (5 * B) ** 2 * (n + 1) / 4096
        v = char(1, x1.sqrt())
        assert v**2 < arb(350) / 1000 + arb(175) / 10000 * (x0 - arb(10321) / 1000)
        if n < 128:
            assert x1 / 4**4 < arb(119) / 10000
        else:
            assert v**4 < arb(119) / 10000 * x0
    assert K * 119 / 10000 < arb(123) / 1000
    r = (arb(94) + 9 * 9) / (1000 - 32 * 9)
    assert r < arb(246) / 1000
    R = (94 + 9 * (8 + 24 * r)) / 1000
    assert R < arb(220) / 1000
    R = arb(220) / 1000
    s = 3 + 6 * R
    st = 9 + 36 * R + 36 * arb(123) / 1000
    z = 6 * R + 3 * (R * 350 / 1000).sqrt()
    value = (415000 + 3400 * (2 * s) + 80500 * st + 345000 * z) / 10**8 + arb(18) / 10000
    assert value < arb(309) / 10000
    u = char(1)
    z2 = 1 + 1500 * u**6 + 246000 * u**12
    hit = 375 * u**4 * value / z2
    assert hit < arb(311) / 10000
    return {
        "large_spins_e10": up(high),
        "matrix_error_e10": up(err),
        "rectangle_e10": up(R),
        "field_cross_e10": up(z),
        "field_prod_e10": up(st),
        "covariance_e10": up(value),
        "normalized_e10": up(hit),
    }


def geometry(L):
    # Two open slices. Test the incidence requirements with none of the
    # possible missing interactions removed, a stronger conflict test.
    def shift(x, i, s):
        y = list(x)
        y[i] += s
        if i < 3:
            y[i] %= L
        return tuple(y)

    def edge(x, i, s=1):
        return (x if s > 0 else shift(x, i, s), i)

    def staples(e):
        x, i = e
        y = shift(x, i, 1)
        return {
            (j, d): (edge(x, j, d), edge(shift(x, j, d), i), edge(y, j, d))
            for j in range(4)
            if i != j
            for d in (-1, 1)
            if 0 <= shift(x, j, d)[3] <= 1
        }

    @lru_cache(None)
    def near(e):
        return {e} | {t for v in staples(e).values() for t in v}

    def separate(a, b):
        assert all(j not in near(i) for i in a for j in b)

    def independent(a):
        for i, j in combinations(a, 2):
            separate([i], [j])

    total = 0
    for time, i in [(0, 0), (1, 0), (0, 3)]:
        e = ((0, 0, 0, time), i)
        for a, b in combinations(staples(e).values(), 2):
            separate(a[:2], b[1:])
            total += 1
    # One side of the square. The three remaining spatial staples on each layer.
    l, u = [
        {
            key: path
            for key, path in staples(((0, 0, 0, t), 0)).items()
            if key[0] != 3 and key != (1, 1)
        }
        for t in range(2)
    ]
    assert l.keys() == u.keys() and len(l) == 3
    for i, j in combinations(l.values(), 2):
        for a, b in combinations(u.values(), 2):
            independent([i[1], j[1], a[0], b[2]])
    for key, p in l.items():
        for k, q in u.items():
            if k == key:
                separate(p[:2], q[2:])
            else:
                separate(p[:2], q[1:])
    # Different links of the square are separated upon deleting that face.
    e = ((0, 0, 0, 0), 0)
    face = {e, *staples(e)[1, 1]}
    for a in face:
        for v in staples(a).values():
            assert set(v) | {a} == face or not set(v) & face
    return total


def vacuum_pairs():
    seams = {}

    def edge(x, i):
        return tuple(z % 5 for z in x), i

    def add(x, i):
        return tuple(z + (j == i) for j, z in enumerate(x))

    for x in product(range(5), repeat=3):
        for i, j in combinations(range(3), 2):
            p = frozenset((edge(x, i), edge(x, j), edge(add(x, i), j), edge(add(x, j), i)))
            for d in (i, j):
                seams.setdefault((d, x[d]), []).append(p)
    pairs = {frozenset((p, q)) for s in seams.values() for p, q in combinations(s, 2) if not p & q}
    assert len(pairs) == len({p | q for p, q in pairs}) == 15375


def run(prec):
    global B
    ctx.prec = prec
    B = arb(102) / 100
    Fields.coeffs.cache_clear()
    return {
        "pair": Fields(5, 8, 23, 1).pair(),
        "square": Fields(3, 6, 17, 2).square(),
        "bounds": scalar_checks(),
    }


def main():
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    vacuum_pairs()
    result = run(160)
    assert result == run(256)
    result["local_incidence_counts"] = [geometry(L) for L in range(4, 8)]
    print(json.dumps(result, sort_keys=True, indent=2))
    if args.write:
        RECORD.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    assert json.loads(RECORD.read_text()) == result


if __name__ == "__main__":
    main()
