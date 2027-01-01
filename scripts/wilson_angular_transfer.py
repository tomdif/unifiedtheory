"""Exact local and interval calculations for WILSON_ANGULAR_TRANSFER.md.

The earlier masked loop counts, local four-link estimates, operator bounds
and clock argument are separate inputs, as described in that note.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial, exp
from pathlib import Path
import json
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from flint import arb_series, ctx, fmpz_poly
import wilson_marked_pairs as mp
import wilson_visit_bound as visit
from wilson_visit_bound import arb, A, D, DEN, FLUX, MAX_N, MULT, ODD, REP, RO, ROOT, character, up

assert __debug__
B = F(41, 50)
ALPHA = F(102756, 10**6)
BETA = F(107706, 10**6)
MU = F(502, 1000)
V = F(185, 1000)
VAR = F(535, 1000)
DG = 10**6
OUT = ROOT / "data/wilson_angular_transfer.json"


def ceiling(x, y):
    return -(-x // y)


def radial():
    # Small coefficients of Z^2 (A' - .79 B'), in rational arithmetic.
    def differentiate(p):
        return [(i + 1) * a for i, a in enumerate(p[1:])]

    def coeff(a, b, c, n):
        return sum(a[i] * b[j] * c[n - i - j] for i in range(n + 1) for j in range(n + 1 - i))

    z = [F(1, 4**n * factorial(n) * factorial(n + 1)) for n in range(35)]
    w = [a / (2 * n + 4) for n, a in enumerate(z)]
    d = [a - 3 * q for a, q in zip(z[1:], w[1:])]
    values = [
        2 * coeff(w, differentiate(w), z, i)
        - coeff(w, w, differentiate(z), i)
        - F(79, 100) * coeff(z, z, differentiate(d), i)
        for i in range(32)
    ]
    assert min(values) > 0 and values[0] > F(3, 10**5) > 4 * 3000**3 * F(11, 64) ** 32
    assert A(8).exp() < 3000 and 16 * B * B < 11
    r = arb(4 * B)
    Z = 2 * r.bessel_i(1) / r
    W = Z * character(1, r) / r
    assert W * W / Z < arb(ALPHA)
    assert (Z - 3 * W - A(1) / 4) / (r * r) > arb(BETA)
    assert character(1, arb(3 * B)) < arb(MU)
    assert character(2, arb(3 * B)) < arb(V)
    # u(r)/r decreases.  The axial and the transverse variances give two
    # candidates for the sum of the smallest three eigenvalues.
    cuts = 256
    for i in range(cuts):
        a, b = arb(3 * B * i / cuts), arb(3 * B * (i + 1) / cuts)
        hi = A(1) / 4 if i == 0 else character(1, a) / a
        u = character(1, b)
        assert 3 * u / b > arb(VAR) and 1 - hi - u * u > arb(VAR)
    return dict(
        checked_coefficients=len(values),
        constant=str(values[0]),
        A_up=str(ALPHA),
        B_down=str(BETA),
        u_up=str(MU),
        v_up=str(V),
        variance_down=str(VAR),
        cells=cuts,
    )


def step(x, i, k=1):
    return tuple((a + k * (j == i)) % 5 for j, a in enumerate(x))


def arms(e):
    x, i = e
    for j in range(3):
        if i == j:
            continue
        for t in (1, -1):
            a = x if t == 1 else step(x, j, t)
            yield (a, j), (step(a, i), j), (step(x, j, t), i)


LINKS = list(product(product(range(5), repeat=3), range(3)))
U = {e: tuple(arms(e)) for e in LINKS}
N = {e: frozenset(sum(s, ())) for e, s in U.items()}
O = LINKS[0]
assert O == mp.ORIGIN and len(N[O]) == 12


def mask(e, S):
    return tuple(sum((y in S) << j for j, y in enumerate(q)) for q in U[e])


def occupied(s):
    return sum(bin(q).count("1") for q in s)


def radial_table(B=B, ALPHA=ALPHA, BETA=BETA, MU=MU, V=V, VAR=VAR, cap=F(79, 100)):
    # Count simultaneous integrations by the actual links of the lattice.
    rays = range(4)
    for a in rays:
        for i, j in combinations(U[O][a], 2):
            assert [w for w in U[i] if j in w] == [next(w for w in U[i] if O in w and j in w)]
    for j, k in combinations(rays, 2):
        for x, y in product(range(3), repeat=2):
            e, f = U[O][j][x], U[O][k][y]
            assert (e in N[f]) == (x == y and x != 2 and j // 2 != k // 2)
    options = []
    for choices in product(range(-1, 3), repeat=4):
        use = [U[O][i][a] for i, a in enumerate(choices) if a != -1]
        if all(x not in N[y] for x, y in combinations(use, 2)):
            options.append((len(use), tuple((1 << a) if a >= 0 else 0 for a in choices)))
    options.sort(reverse=True)
    table = {}
    up_mu = [MU**j for j in range(7)]
    up_v = [V**j for j in range(4)]
    for s in product(range(8), repeat=4):
        free = [3 - bin(d).count("1") for d in s]
        k = next(n for n, t in options if not any(q & z for q, z in zip(s, t)))
        y = sum((1 + 3 * up_v[n]) / 4 for n in free)
        for i, j in combinations(rays, 2):
            conflict = 0 if i // 2 == j // 2 else bin(~(s[i] | s[j]) & 3).count("1")
            y += 2 * up_mu[free[i] + free[j] - conflict]
        assert y <= 16
        ratio = ALPHA * y * B**2 / (F(1, 4) + BETA * y * B**2 + VAR * k * B**2 / 48)
        assert 0 < ratio < cap and ALPHA - BETA * ratio > 0
        table[s] = ceiling(ratio.numerator * DG, ratio.denominator)
    return table


def shift(m):
    if m <= 7:
        return {4: 0, 5: 3, 6: 9, 7: 14}[m]
    return 16 if m == 8 else 21 if m <= 13 else 20 if m < 36 else 19


def local_costs(table, cut=120, high=369000, gap_milli=630):
    assert 0 < gap_milli < 1000
    far = Counter(mask(O, N[e]) for e in LINKS if e != O and e not in N[O])
    assert sum(far.values()) == 362
    assert all(O in N[e] for e in N[O])
    # Operational price per marked link, sorted by the number of neighbors.
    # By default a high degree link uses .369 for either successive projection.
    cs = [[0] * 13 for m in range(376)]
    for s, r in table.items():
        a = occupied(s)
        extra = sorted((table[tuple(i | j for i, j in zip(s, d))], n) for d, n in far.items())
        rem = 0
        total = (1 + a) * DG
        for m in range(1 + a, cut + 1):
            if m > 1 + a:
                if not rem:
                    inc, rem = extra.pop()
                total += inc
                rem -= 1
            if m >= 4:
                h = high
                sub = 2 * shift(m) * m * 10000
                val = max(r * (total - sub), h * ((1 + a) * DG + (m - 1 - a) * h - sub), 0)
                cs[m][a] = max(cs[m][a], val)
    for m in range(4, cut + 1):
        t = shift(m)
        assert (100 - t) * m >= 400
        for a in range(min(13, m)):
            v = cs[m][a] + m * (t * 10000) ** 2
            cs[m][a] = ceiling(v * (4000-gap_milli)**2 * m, DG * 16 * (10*(100 - t) * m - gap_milli) ** 2)
    return cs


# Mark a traversal, rather than a member of the support. The first one has
# fixed location and positive direction. Transverse exchange is averaged.
def prepare(lines, shapes=None, frames=None):
    counts = Counter()

    def callback(path, axes, f, repeats, k):
        if shapes is not None:
            shapes.observe(path, axes, f, repeats, k)
        contacts = sum(e in N[O] for e in path)
        same = path.count(O) - 1
        for g in (f, mp.SWAP[f]):
            for i, n in enumerate((1, contacts, same)):
                counts[len(path), repeats, k, g, i] += n * (1, 4, 8)[axes - 1]

    loops, audit = visit.short_words(callback)
    unweighted, plain = visit.raw_counts(loops)
    inputs = loops, visit.cyclic_caps(visit.load_counts(audit), plain), unweighted
    raw, tab = mp.tables(lines) if frames is None else frames

    @lru_cache(None)
    def poly(i):
        a = [0] + [r[i] for r in raw[1:]]
        t = [0] + [17 * r[i] for r in tab[1:]]
        t[1] = 25 * tab[1][i]
        return fmpz_poly(a), fmpz_poly(t)

    def paired(link):
        Y, E = link
        hits = len({Y, step(Y, E)} & {O[0], step(*O)})
        assert hits == {O: 2, mp.CORNER: 1, mp.OPPOSITE: 0}[link]
        q = [fmpz_poly() for _ in FLUX]
        p = [fmpz_poly() for _ in FLUX]
        for dest, dirn in [(step(Y, E), E), (Y, E + 3)]:
            start = step(*O)
            a = [poly(mp.relative(start, 0, mp.add(dest, g), dirn)) for g in mp.SHIFTS]
            b = [poly(mp.relative(mp.add(dest, g), dirn, start, 0)) for g in mp.SHIFTS]
            for f in FLUX:
                q[f] += sum(a[g][0] * b[g ^ f][0] for g in FLUX)
                p[f] += sum(a[g][1] * b[g ^ f][1] for g in FLUX)
        return [
            [[int(q[f][n]) for f in FLUX], [F(int(p[f][n]), (17 * D) ** 2) * RO**hits for f in FLUX]]
            for n in range(MAX_N + 1)
        ]

    c = paired(mp.CORNER)
    o = paired(mp.OPPOSITE)
    d = paired(O)
    factors = [
        [
            [
                [raw[n][mp.idx(x, 0)] for x in mp.SHIFTS],
                [F(tab[n][mp.idx(x, 0)], D) for x in mp.SHIFTS],
            ],
            [
                [
                    4 * (x + c[n][j][mp.SWAP[f]]) + 2 * (y + o[n][j][mp.SWAP[f]])
                    for f, (x, y) in enumerate(zip(c[n][j], o[n][j]))
                ]
                for j in range(2)
            ],
            d[n],
        ]
        for n in range(MAX_N + 1)
    ]
    # Direct comparison for the full set of short checks and all windings.
    for n in range(4, 13):
        for f in FLUX:
            for i in range(3):
                weights = [sum(counts[n, r, k, f, i] for k in (-2, 0, 1, 2, 3)) for r in range(n + 1)]
                assert sum(weights) == 2 * factors[n][i][0][f], (
                    n,
                    f,
                    i,
                    sum(weights),
                    factors[n][i][0][f],
                )
                exact = sum(x * RO**r for r, x in enumerate(weights))
                cap = 2 * 5**n * factors[n][i][1][f]
                assert exact <= cap and (n > 7 or exact == cap)
    return counts, inputs, factors


def hadamard(xs):
    return [sum(y * (1 - 2 * (ODD[f & g] % 2)) for g, y in enumerate(xs)) for f in FLUX]


def average(xs, r):
    return sum(xs[f] for f in FLUX if ODD[f] == r) / MULT[r]


def generating(data, cut, parameters=None):
    counts, inputs, factors = data
    loops, caps, plain = inputs
    ctx.cap = cut + 1
    size = cut + 1

    def coeffs():
        return [[A(0) for n in range(size)] for f in FLUX]

    L, S, J, D2 = coeffs(), coeffs(), coeffs(), coeffs()
    if parameters is None:
        u, co = visit.path_parameters(arb(B))
        Q = arb(mp.Q)
    else:
        u, co, Q = parameters
    rho = arb(RO)

    def wt(n, r, k):
        return u**n * (Q if n == 4 else co[k] * rho**r)

    for (n, r, k, j), v in loops.items():
        for f in FLUX:
            if ODD[f] == j:
                L[f][n] += wt(n, r, k) * v / (MULT[j] * 2 * n)
    for (n, r, k, f, i), v in counts.items():
        (S, J, D2)[i][f][n] += wt(n, r, k) * v / 2
    for n in range(13, cut + 1):
        ds = []
        for k, a in [(0, 0), (1, 4), (-2, 2), (2, 8)]:
            x = rho ** ((n - a + 1) // 2)
            ds.append(((co[k] - co[3]) * x / (1 - x)).upper())
        d = max(ds)
        assert 0 < d < co[3]
        v, w = d * u**n, (co[3] - d) * (5 * u) ** n
        for f in FLUX:
            r = ODD[f]
            L[f][n] = (v * plain[n][r] + 750 * w * arb(caps[n][r]) / MULT[r]) / (2 * n)
            for i, (q, p) in enumerate(factors[n]):
                (S, J, D2)[i][f][n] = v * q[f] + w * arb(p[f])
    for n in range(4, 13):
        for r in range(4):
            assert (sum(S[f][n] * 375 - n * L[f][n] for f in FLUX if ODD[f] == r)).contains(0)

    def series(v):
        return [arb_series(q, prec=size) for q in v]

    L, S, J, D2 = map(series, (L, S, J, D2))
    # Hadamard transforms turn XOR convolution into multiplication. The
    # three factors of 375 and both angular types concern ordered marks.
    z = [s.exp() for s in hadamard(L)]
    j, d = hadamard(J), hadamard(D2)
    roots = hadamard(S)
    side = hadamard([4 * (x + y + w) for x, y, w in zip(S, mp.rotate(S, 1), mp.rotate(S, 2))])
    inds = hadamard(z)
    contacts = hadamard([a * (b + c * d) for a, b, c, d in zip(z, j, roots, side)])
    repeats = hadamard([a * (b + c * c) for a, b, c in zip(z, d, roots)])
    result = []
    for r in range(4):
        Z = average(inds, r) / 8
        C = 375 * average(contacts, r) / 8
        E = 375 * average(repeats, r) / 8
        assert all(f"O(x^{size})" in str(v) for v in (Z, C, E))
        result.append([(Z[n], C[n], E[n]) for n in range(size)])
    return result


def slopes(cs, n, high=369000, fallback=537730):
    # Values scaled by DG. For each triple a,b,d and actual m with j
    # occupied neighbors at an occupied link verify
    # n c[m,j] <= n a + m b j + (n-m) d.
    if n == 5:
        # only a straight fundamental five cycle
        return [(cs[5][0], 0, 0)]

    def feasible(m):
        # With four or five edges the support is one cycle and all
        # representation degrees agree.
        return m >= 6 or n % m == 0

    ms = [m for m in range(4, n) if feasible(m)]

    def over(m, j):
        if m == 4:
            return high
        if m == 5:
            return cs[m][0]
        return cs[m][j]

    points = []
    for b in range(0, 70001, 1000):
        a = max(c - b * j for j, c in enumerate(cs[n]))
        d = max(
            [0]
            + [
                ceiling(n * (over(m, j) - a) - m * b * j, n - m)
                for m in ms
                for j, c in enumerate(cs[m])
                if c > 0
            ]
        )
        points.append((a, b, d))
    # For this final fallback use the whole-support estimate from
    # WILSON_MK_STRONG instead of per-link prices.
    return points + [(fallback, 0, 0)]


def compressed(cs, rows, base, small=None):
    options = {n: slopes(cs, n) for n in range(5, len(rows[0]))}
    need = {}
    totals = []
    u = character(1, arb(B))
    for r, row in enumerate(rows):
        spent = A(0)
        saving = A(0)
        for n, (z, c, e) in enumerate(row):
            if n < 5 or (n - r) % 2:
                continue
            a, b, d = min(
                options[n],
                key=lambda x: float(z) * x[0] + float(c) * x[1] / n + float(e) * x[2] / (2 * n),
            )
            # Objective selection only. Use fresh interval arithmetic.
            residual = (a * z + (b * c + d * e / 2) / n) / DG
            if small is not None and n <= 12:
                residual = small[r][n]
            saving += z * 537730 / DG - residual
            spent += residual
            need[n, r] = (a, b, d)
        X = A(base["trace"][r]) / DEN
        if r == 0:
            X -= 375 * u**4 * (arb(mp.Q) - 4 * u * u)
        rest = X * 537730 / DG - saving
        assert rest > spent > 0
        totals.append(rest)
    return totals, need


def estimate(base, vals, star):
    u = character(1, arb(B))
    total = F(0)
    effective = []
    for r, x in enumerate(base["sectors"]):
        a, b = arb(F(x["c0"])), arb(F(x["c1"]))
        cost = vals[r] + (375 * u**4 * star / DEN if r == 0 else 0)
        v = up(a * base["trace"][r] / DEN + b * cost)
        effective.append(v)
        total += F(MULT[r] * v * x["operator_upper"] ** 3, 109551078**4)
    return dict(upper=up(arb(total)), effective=effective, star=star)


def price(inputs, D_hi, mag, hmax):
    # Re-evaluate the three-link integration, with no requirement 5u<1.
    # Only 5u rho < 1 enters the tail. Use a single factor Q for squares,
    # including cases of shared edges.
    loops, caps, plain = inputs
    u = character(1, D_hi)
    rho = arb(RO)
    c = character(2, 4 * mag)
    small, R, P = 1 + 3 * c, 1 + 3 * c * c, 1 + 3 * c**3
    assert rho**2 * small < R
    assert max(rho**2 * R, rho**3 * small, 4 * rho**4) < 1
    co = {0: A(4), 1: max(small, 4 * rho**2), -2: max(R, 4 * rho**3), 2: R, 3: P}
    Q = max(visit.elementary(mag), co[1] * rho**2, 4 * rho**4, arb(F(110001, 100000)))
    assert mag * 3 < 5
    _, (Z, excess), _ = visit.sectors(*inputs, u, co, Q)
    if hmax <= 13:
        return Z, excess[: hmax + 1]
    ctx.cap = hmax
    logs = [[A(0) for _ in range(hmax)] for _ in range(4)]
    for (n, m, k, r), count in loops.items():
        logs[r][n] += u**n * (Q if n == 4 else co[k] * rho**m) * count / (2 * n * MULT[r])
    for n in range(13, hmax):
        xs = []
        for k, a in ((0, 0), (1, 4), (-2, 2), (2, 8)):
            t = rho ** ((n - a + 1) // 2)
            xs.append(((co[k] - P) * t / (1 - t)).upper())
        d = max(xs)
        for r in range(n % 2, 4, 2):
            logs[r][n] = (
                (P - d) * (5 * u) ** n * 750 * arb(caps[n][r]) / MULT[r] + d * u**n * plain[n][r]
            ) / (2 * n)
    z = hadamard([s.exp() for s in hadamard([arb_series(logs[k], prec=hmax) for k in ODD])])
    assert hmax <= MAX_N
    assert all(f"O(x^{hmax})" in str(a) for a in z)
    return Z, [[z[f][j] / 8 for f in REP] for j in range(hmax)]


def repeated_edge_check(D_hi):
    def radial(i, y):
        if y.is_zero():
            return A(1)
        return (2 if i == 1 else 6 if i == 2 else 1) * y.bessel_i(i + 1) / (y / 2) ** (i + 1)

    q = A(1009) / 1000
    for n in range(256):
        a, z = n * D_hi / 256, (n + 1) * D_hi / 256
        assert radial(0, z) * radial(2, z) < q * q * radial(1, a) ** 2
    assert D_hi / (4 * character(1, D_hi)) < q * 102 / 100
    assert 2 * q * q / 3 < arb(RO) and F(102, 100) ** 3 * F(3, 4) < 1 and F(102, 100) * 3 / 5 < 1


def capped(weights, budget, rate, discount):
    """Expected degree against pointwise prices and an exponential moment."""
    size = len(weights)
    r = float(rate)
    pot = float(budget)
    ws = [float(a) for a in weights]
    a0, a1, ae = [0.0], [0.0], [0.0]
    for n, w in enumerate(ws):
        a0.append(a0[-1] + w)
        a1.append(a1[-1] + n * w)
        ae.append(ae[-1] + exp(r * n) * w)

    def candidates():
        for end in range(11, size + 1):
            if r * 10 < 1 or 10 * exp(-r * 9) > 1:
                continue
            rem = (pot - ae[end]) * exp(-r * end)
            for h in range(1, end - 9):
                # The term at h is absent.
                x = h + a1[end] - a1[h + 1] - h * (a0[end] - a0[h + 1])
                x += (end - h) * (rem + ae[h + 1] * exp(-r * end))
                yield x, h, end

    _, h, end = min(candidates())
    # Certification only uses the chosen integers and enclosing values.
    assert rate * (end - h) > 1
    total = A(h) + (end - h) * (-rate * end).exp() * budget
    for n in range(h + 1, end):
        t = n - h - (end - h) * (-rate * (end - n)).exp()
        assert t > 0
        total += weights[n] * t
    assert A(h) / arb(B) > discount > 0
    return total / arb(B) - discount, (h, end)


def growth(inputs, base, end, shift_milli=166, alpha_milli=333, hmax=90):
    lo, hi = arb(B), arb(F(end, 10**6))
    shift, alpha = A(shift_milli) / 1000, A(alpha_milli) / 1000
    repeated_edge_check(hi)
    assert 0 < alpha <= 1
    assert hi * (1 + alpha) < A(5) / 3
    Ys = price(inputs, hi, hi + shift, 0)[0]
    Yt = price(inputs, hi, hi * (1 + alpha), 0)[0]
    zs = price(inputs, hi, hi, hmax)[1]
    ps = 375 * angular_pressure(hi, hi + shift)
    pt = 375 * (angular_pressure(hi, hi * (1 + alpha)) - alpha * (2 * lo.bessel_i(1) / lo).log())
    ground = 375 * character(1, lo)
    decay = -alpha * character(1, hi).log()
    vac = A(109551078) / DEN
    multiplier = pt.exp() / (vac ** (1 + alpha))
    # Discard the Perron term in the spatial tilt using reflection.
    # Yt can be left intact. Every nonempty degree has >=4 active links.
    Ys[0] -= vac * (shift * ground - ps).exp()
    assert Ys[0] > 0
    discount = 4 * (character(1, lo) - hi.bessel_i(3) / hi.bessel_i(2))
    initial = []
    ratios = []
    choices = []
    for r, row in enumerate(base["sectors"]):
        a = A(row["operator_upper"]) / DEN / vac
        spatial = (ps + (Ys[r] / (vac * a)).log()) / shift - ground
        budget = multiplier * Yt[r] / a**2
        energy, choice = capped([z[r] / (vac * a) for z in zs], budget, decay, discount)
        rate = spatial + energy
        assert rate > 0
        initial.append(rate)
        ratios.append(a * (rate * (hi - lo)).exp())
        choices.append(choice)
    return Ys, Yt, zs, ps, multiplier, ground, decay, vac, discount, initial, ratios, shift, choices


def advance(data, start, end, threshold):
    Ys, Yt, zs, ps, multiplier, ground, decay, vac, discount, initial, ratios, shift, choices = data
    c = A(threshold) / DEN
    g = [m * q**3 / (c * vac) for m, q in zip(MULT, ratios)]
    spatial = (ps + sum(y * z for y, z in zip(Ys, g)).log()) / shift - ground
    weights = [sum(y * z for y, z in zip(row, g)) for row in zs]
    budget = multiplier * sum(m * q**2 * y / c for m, q, y in zip(MULT, ratios, Yt))
    temp, choice = capped(weights, budget, decay, discount)
    slope = 4 * (spatial + temp)
    assert slope > 0
    return dict(
        end=end,
        threshold=threshold,
        individual_cuts=choices,
        mixture_cut=choice,
        ratios=list(map(up, ratios)),
        spatial=up(spatial),
        temporal=up(temp),
        slope=up(slope),
        fourth=up(c * (slope * arb(F(end - start, 10**6))).exp()),
    )


def arm_counts():
    face = {O, ((1, 0, 0), 1), ((0, 1, 0), 0), ((0, 0, 0), 1)}
    options = [[w for w in U[e] if not face.intersection(w)] for e in sorted(face)]
    assert [len(o) for o in options] == [3] * 4
    hist = Counter()
    for word in product(*options):
        use = Counter(sum(word, ()))
        pool = [e for e, n in use.items() if n == 1]
        sets = [()]
        for e in pool:
            sets.extend([s + (e,) for s in sets if not N[e].intersection(s)])
        hist[max(map(len, sets))] += 1
    assert hist == {1: 2, 3: 16, 4: 63}
    return sorted(hist.items())


def deleted(a, b):
    # After replacing the four face integrations by auxiliary S^5
    # coordinates, the other edges still have at most four staples.
    k = visit.mean_square(b)
    assert 0 < k < 1
    y = (4 * b) ** 2
    m = min(y, A(16))
    H = m / (4 + m / (6 + m / 8)) ** 4
    assert y < 48
    k4 = H * b * b * (4 + 12 * k)
    scale = 1 - (1 - (4 / (4 + 9 * a * a / (6 + 9 * a * a / 8))) ** 4) * (1 - k) / 3
    return (b / 4) ** 4 * scale * (2 * k.sqrt() + 16 * (k * k4).sqrt() + 63 * k4)


def angular_pressure(lo, hi, cells=128):
    total = A(0)
    step = (hi - lo) / cells
    for i in range(cells):
        a, b = lo + i * step, lo + (i + 1) * step
        u, v = character(1, a), character(1, b)
        r = [A(1)] + [character(j, b) for j in range(1, 13)]
        y = [A(1)] + [character(j, 3 * b) for j in range(1, 12)]
        assert 1 / b > v and 3 * b < 5
        m = (3 * b) ** 2
        assert m < 16
        x0 = b * b * (3 + 6 * visit.mean_square(b))
        cap = m / (4 + m / (6 + m / 8)) ** 4 * x0
        # Both estimates used for a_1 must hold for a full cell [a,b].
        first = min(cap.upper(), deleted(a, b).upper())
        extra = 4 * ((1 / a - u) * v + r[2]) * first
        extra += (
            sum((j + 1) ** 2 * ((j / a - u) * r[j] + r[j + 1]) * y[j] ** 4 for j in range(2, 12))
            * cap
            / y[1] ** 4
        )
        extra += 2 * 13**2 * ((3 * b / 2) ** 12 / factorial(13)) ** 4
        assert 1 / b - v > extra
        total += (v + extra / (1 + 4 * u * first)) * step
    return total.upper()


def solve(bits, lines):
    import wilson_angular_shapes as shapes

    ctx.prec = bits
    base = json.loads((ROOT / "data/wilson_marked_pairs.json").read_text())
    assert base["denominator"] == DEN and base["max_length"] == MAX_N and B == mp.B
    checks = radial()
    table = radial_table()
    cs = local_costs(table)
    short = shapes.ShortShapes(LINKS, U, N, table, DG)
    data = prepare(lines, short)
    inputs = data[1]
    short = short.finish(inputs[0])
    u, co = visit.path_parameters(arb(B))
    X, _, walk = visit.sectors(*inputs, u, co, arb(mp.Q))
    assert list(map(up, X)) == base["trace"]
    small = shapes.exact_totals(short, arb(mp.Q), arb(RO), co, u, DG)
    rows = generating(data, 120)
    vals, choices = compressed(cs, rows, base, small)
    checks.update(
        support_tests=short[-1],
        patterns=len(table),
        empty=table[(0, 0, 0, 0)],
        full=table[(7, 7, 7, 7)],
        face_replacements=arm_counts(),
    )
    summary = []
    for r, rr in enumerate(rows):
        details = []
        for low, high in ((5, 12), (13, 30), (31, 60), (61, 120)):
            mass = A(0)
            cost = A(0)
            for n in range(low, high + 1):
                z, c, e = rr[n]
                if (n - r) % 2:
                    assert z.contains(0) and c.contains(0) and e.contains(0)
                    continue
                mass += z
                a, b, d = choices[n, r]
                assert a >= 0 and b >= 0 and d >= 0
                cost += small[r][n] if n <= 12 else (a * z + (b * c + d * e / 2) / n) / DG
            details.append(dict(degrees=[low, high], mass=up(mass), cost=up(cost)))
        summary.append(dict(odd=r, through_120=details, non_elementary_cost=up(vals[r])))
    interval = estimate(base, vals, base["below_endpoint"]["star"])
    fixed = estimate(base, vals, base["at_endpoint"]["star"])
    assert fixed["upper"] <= 87529 and interval["upper"] <= 107816
    running = fixed["upper"]
    clocks = []
    stages = []
    targets = (820000, 821650, 823000, 824000, 825000, 825500)
    for start in range(820000, targets[-1] + 1, 50):
        if start in targets:
            full = max(running, interval["upper"])
            clock = mp.replay.clock(full, 155, 110)
            rate = clock["rate_lower_1e8"]
            assert rate * clock["terminal"] > 15 * DEN
            clocks.append(dict(end=start, upper=full, gap_lower=rate, clock=clock))
        if start < targets[-1]:
            end = start + 50
            g = growth(inputs, base, end)
            row = advance(g, start, end, running)
            assert row["fourth"] > running
            running = row["fourth"]
            stages.append(row)
    return dict(
        denominator=DEN,
        degree_cut=120,
        checks=checks,
        base_trace=walk,
        sector_costs=summary,
        fixed=fixed,
        interval=interval,
        spatial_shift_milli=166,
        exponent_milli=333,
        continuation=stages,
        clocks=clocks,
    )


def main(bits):
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "counter"
        program = ROOT / "scripts/wilson_visit_bound.cpp"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-Wall",
                "-Wextra",
                "-O3",
                "-fsanitize=signed-integer-overflow",
                "-fno-sanitize-recover=all",
                str(program),
                "-o",
                str(exe),
            ],
            check=True,
        )
        plain = subprocess.check_output([str(exe), str(MAX_N)])
        assert plain == (ROOT / "data/wilson_visit_counts.txt").read_bytes()
        data = subprocess.check_output([str(exe), str(MAX_N), "--pairs"])
        lines = data.splitlines()
        assert len(lines) == MAX_N - 2
        return solve(bits, iter(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=(160, 256), default=160)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = json.dumps(main(args.bits), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        OUT.write_text(record)
    print(record, end="")
