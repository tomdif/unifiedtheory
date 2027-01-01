"""Exact fixed-volume weak-field test of Route F Wave 62 (python-flint).

Only the display uses floating point. Small complex integers below give
exact powers of i, added and multiplied far below 2**53.
"""

from flint import fmpq as Q, fmpq_mat as Mat
from itertools import product, combinations
from functools import lru_cache


def dbl(r):
    return int(r.p) / int(r.q)


axes = range(4)
planes = list(combinations(axes, 2))
grid = list(product(axes, repeat=4))
zero = grid[0]
imag = [0, 1, 0, -1]
real = [1, 0, -1, 0]
cos8 = [(2, 0), (0, 1), (0, 0), (0, -1), (-2, 0), (0, -1), (0, 0), (0, 1)]


def times(x, y):
    a, b = x
    c, d = y
    return a * c + 2 * b * d, b * c + a * d


@lru_cache(None)
def alias(K):
    coeff = [Q(0)] * 4
    radical = [Q(0)] * 4
    if K == zero:
        return coeff
    for eps in product([0, 4], repeat=4):
        c = [cos8[t + e] for t, e in zip(K, eps)]
        a = 8 - sum(v[0] for v in c)
        b = -sum(v[1] for v in c)
        h = (1, 0)
        for q, r in c[1:]:
            h = times(h, (2 + q, r))
        s = times(times(h, h), (a, -b))
        for i, (q, r) in enumerate(c):
            f = times(s, (2 + q, r))
            coeff[i] += Q(f[0], 16 * 4096 * (a * a - 2 * b * b))
            radical[i] += Q(f[1], 16 * 4096 * (a * a - 2 * b * b))
    assert not any(radical)
    return coeff


def shifts(p):
    return tuple(tuple(s if t == j else 0 for t in axes) for j in axes if j not in p for s in (-1, 1))


def curl(p):
    m, n = p
    return [
        (m, zero, 1),
        (m, tuple(int(i == n) for i in axes), -1),
        (n, zero, -1),
        (n, tuple(int(i == m) for i in axes), 1),
    ]


@lru_cache(None)
def kernel(p, q):
    dic = {}
    for i, d, a in curl(p):
        for j, e, b in curl(q):
            if i == j:
                z = tuple((x - y) % 4 for x, y in zip(e, d))
                dic[z, i] = dic.get((z, i), 0) + a * b
    return dic


@lru_cache(None)
def freq(K, p, q):
    return [(i, c, sum(x * y for x, y in zip(K, r)) % 4) for (r, i), c in kernel(p, q).items()]


def population(D=3, toron=True, pin=(Q(3, 16), Q(1, 12))):
    """Exact population normal equations, per site and color."""
    if toron:
        assert D == 3
    v = {K: [(pin[0] if i == 0 else pin[1]) + f for i, f in enumerate(alias(K))] for K in grid}

    @lru_cache(None)
    def t(m, r):
        return sum(v[K][m] * real[sum(x * y for x, y in zip(K, r)) % 4] for K in grid) / 256

    @lru_cache(None)
    def cov0(p, q, r):
        return sum(
            c * t(i, tuple((x - y) % 4 for x, y in zip(r, s))) for (s, i), c in kernel(p, q).items()
        )

    def cov(p, q, r, d=zero, e=zero):
        return cov0(p, q, tuple((x + y - z) % 4 for x, y, z in zip(r, d, e)))

    sig = [cov(p, p, zero) for p in [(1, 2), (0, 1)]]
    avg = [D * s + Q(int(toron), 256) for s in sig]

    def modes(p):
        return [(5 + int(0 in p), zero, 1)] + [(7, d, Q(1, 2)) for d in shifts(p)]

    def row(p, u):
        a, b = p
        return [-u[b] * int(i == a) + u[a] * int(i == b) for i in axes]

    @lru_cache(None)
    def four(K, p, q):
        f = freq(K, p, q)
        j = sum(c * real[r] for i, c, r in f)
        l = sum(c * imag[r] for i, c, r in f)
        a = sum(v[K][i] * c * (j * real[r] + l * imag[r]) for i, c, r in f) / 256
        return Q(j, 256), a

    def weights(K, p, c):
        st = int(0 in p)
        S = 1 - st
        T = st
        diag = sum(2 - 2 * real[K[i]] for i in p)
        off = sum(2 - 2 * real[K[i]] for i in axes if i not in p)
        mass = D * sig[st] + (D - 1) * H[p, p]
        # output color c=0 is neutral, c=1 stands for each other color
        amp = mass + 2 * (sig[st] + c * H[p, p])
        w = sum(
            (cov(p, p, d) + c * H[p, p]) * real[sum(x * y for x, y in zip(K, d)) % 4]
            for d in shifts(p)
        )
        w += 2 * (mass - avg[st])
        return [S, T, S * (8 - diag), T * (8 - diag), 16 - off, amp * S, amp * T, w]

    rhs = [Q(0)] * 8
    g = [[Q(0)] * 8 for _ in range(8)]
    rule = [(Q(1), zero)]
    if toron:
        rule = [(Q(1, 12), (2, 0, 0, 0)), (Q(1, 4), (0, 2, 0, 0)), (Q(2, 3), (1, 1, 1, 1))]
    for weight, u in rule:
        H = {
            (p, q): Q(sum(x * y for x, y in zip(row(p, u), row(q, u))), 4 * 256)
            for p in planes
            for q in planes
        }
        for c, mult in [(0, 1), (1, D - 1)] if toron else [(0, D)]:
            frac = weight * mult / D
            for K in grid:
                if K == zero:
                    continue
                ws = {p: weights(K, p, c) for p in planes}
                for p in planes:
                    for q in planes:
                        j, a = four(K, p, q)
                        if not a:
                            continue
                        for i, x in enumerate(ws[p]):
                            if not x:
                                continue
                            if p == q:
                                rhs[i] += frac * j * x
                            for n, y in enumerate(ws[q]):
                                if y:
                                    g[i][n] += frac * a * x * y
            for p in planes:
                for q in planes:
                    h = H[p, q]
                    for (r, link), entry in kernel(p, q).items():
                        for i, d, a in modes(p):
                            for j, e, b in modes(q):
                                z = cov(p, q, r, d, e)
                                cubic = 2 * (cov(p, q, r) + c * h) * (z**2 + (D - 1) * (z + h) ** 2)
                                cubic += (
                                    4
                                    * (cov(p, q, r, d) + c * h)
                                    * (cov(p, q, r, zero, e) + c * h)
                                    * (z + c * h)
                                )
                                g[i][j] += frac * entry * a * b * cubic
    assert all(g[i][j] == g[j][i] for i in range(8) for j in range(8))
    return g, rhs, avg


def fit(D=3, toron=True, pin=(Q(3, 16), Q(1, 12)), show=True):
    g, rhs, avg = population(D, toron, pin)
    assert all(Mat([r[:j] for r in g[:j]]).det() > 0 for j in range(1, 9))

    def solve(n):
        m = Mat([r[:n] for r in g[:n]])
        x = m.solve(Mat([[y] for y in rhs[:n]]))
        coef = [x[i, 0] for i in range(n)]
        rep = [coef[j] + 8 * coef[2 + j] + 16 * coef[4] for j in (0, 1)]
        bare = [rep[j] - 2 * avg[j] * coef[7] for j in (0, 1)] if n == 8 else rep
        if show:
            print(n, [dbl(v) for v in coef])
            print("rep,bare", [dbl(v) for v in rep + bare], dbl(sum(rep) / 2), dbl(sum(bare) / 2))
        return coef, rep, bare

    if show:
        print(D, "avg", [dbl(s) for s in avg])
    a = solve(5)
    b = solve(8)
    return a, b


def separate(pin=(Q(3, 16), Q(1, 12))):
    v = {K: [(pin[0] if i == 0 else pin[1]) + f for i, f in enumerate(alias(K))] for K in grid}

    def w(K, p):
        T = int(0 in p)
        S = 1 - T
        r = [2 - 2 * real[K[i]] for i in axes]
        inn = sum(r[i] for i in p)
        out = sum(r[i] for i in axes if i not in p)
        return [S, T, S * inn, T * inn, S * (out - r[0]), S * r[0], T * out]

    rhs = [Q(0)] * 7
    g = [[Q(0)] * 7 for i in range(7)]
    for K in grid:
        for p in planes:
            for q in planes:
                f = freq(K, p, q)
                j = sum(c * real[r] for i, c, r in f)
                l = sum(c * imag[r] for i, c, r in f)
                a = sum(v[K][i] * c * (j * real[r] + l * imag[r]) for i, c, r in f) / 256
                if not a:
                    continue
                for i, x in enumerate(w(K, p)):
                    if p == q:
                        rhs[i] += Q(j, 256) * x
                    for n, y in enumerate(w(K, q)):
                        g[i][n] += a * x * y

    def solve(skip=2):
        m = Mat([r[skip:] for r in g[skip:]])
        x = m.solve(Mat([[rhs[i] - sum(g[i][:skip])] for i in range(skip, 7)]))
        s = [Q(1)] * skip + [x[i, 0] for i in range(7 - skip)]
        floors = [
            min(sum(a * b for a, b in zip(w(K, p), s)) for K in grid for p in planes if (0 in p) == j)
            for j in (0, 1)
        ]
        print("separated", skip, [dbl(x) for x in s], [dbl(x) for x in floors])
        return s, floors

    solve(0)
    s, floors = solve()
    assert s[0] == s[1] == 1 and s[2] > 0 and max(s[3:]) < 0
    assert floors == [1 + 4 * (s[4] + s[5]), 1 + 8 * (s[3] + s[6])]
    assert floors[0] > Q(719, 1000) and floors[1] > Q(291, 1000)
    return s


def check_paths():
    # Exactly the 72 link-started paths per link in the C accumulator.
    for K in grid:
        z = [1, 1j, -1, -1j]
        a = [[0] * 4 for _ in axes]
        b = [[0] * 4 for _ in axes]
        for m in axes:
            for n, l in product(axes, repeat=2):
                if len({m, n, l}) != 3:
                    continue
                for u, v in product([-1, 1], repeat=2):
                    for ds, ss in [
                        ((m, n, l, m, l, n), (1, u, v, -1, -v, -u)),
                        ((m, l, n, l, m, n), (1, v, u, -v, -1, -u)),
                        ((m, n, m, l, n, l), (1, u, -1, v, -u, -v)),
                    ]:
                        phase = 0
                        for i, x in zip(ds, ss):
                            if x < 0:
                                phase -= K[i]
                            a[m][i] += x * z[phase % 4]
                            if x > 0:
                                phase += K[i]
                        assert phase == 0
        for p in planes:
            F = [0] * 4
            for i, d, c in curl(p):
                F[i] += c * z[sum(x * y for x, y in zip(d, K)) % 4]
            bend = 16 - sum(2 - 2 * real[K[i]] for i in axes if i not in p)
            for i, j in product(axes, repeat=2):
                b[i][j] += bend * F[i].conjugate() * F[j]
        assert a == b
    print("72-path identity on all", len(grid), "momenta")


def check():
    check_paths()

    def bound(q, low, high, scale):
        assert Q(low, scale) < q < Q(high, scale)

    a, u = fit(1, False)
    b, flat = fit(3, False)
    c, s = fit()
    assert a == b == c
    bound(sum(a[1]) / 2, 1076322, 1076323, 10**6)
    for (x, r, t), vals in zip(
        [u, flat, s],
        [
            (1076370, 1076823, 13487, 14711, -367735),
            (1076332, 1076797, 4612, 5031, -125773),
            (1076333, 1076796, 4650, 5051, -125025),
        ],
    ):
        for i, q in enumerate([sum(r) / 2, sum(t) / 2] + x[-3:]):
            bound(q, vals[i], vals[i] + 1, 10**6 if i < 2 else 10**9)
        assert x[-1] < 0 and max(x[-3:-1]) + 2 * x[-1] < -Q(244, 10**6)
    separate()
    print("All rational tests passed.")


if __name__ == "__main__":
    check()
