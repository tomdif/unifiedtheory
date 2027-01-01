"""Angular residual of the Wilson compression. See WILSON_SHARED_TRANSFER.md."""

from fractions import Fraction as F
from math import factorial

from wilson_shared_sites import A, ctx, character, ROOT, B, CO, Q, arb, cf, TOP
from wilson_shared_cuts import C, GAMMA
import wilson_angular_shapes as shapes
import wilson_angular_transfer as ang
import wilson_visit_bound as visit
from wilson_visit_bound import up

ALPHA = F(104732, 10**6)
BETA = F(109825, 10**6)
SCALE = 10**6
D = F(B, 1000)
HIGH = 380000
LIMIT = 795000
CAP = F(LIMIT, SCALE)
END = 120


def square_cells(b):
    # Z(y), 2u(sqrt(y))/sqrt(y) via two positive series on 0 <= y <= 12.
    z = [A(1) / (4**j * factorial(j) * factorial(j + 1)) for j in range(21)]
    w = [q / (j + 2) for j, q in enumerate(z)]
    err = 2 * A(12) ** 21 / (4**21 * factorial(21) * factorial(22))

    def evaluate(v, y):
        t = A(0)
        for r in reversed(v):
            t = t * y + r
        return t + A(0, err.upper())

    def pair(y):
        u = evaluate(z, y)
        return u, evaluate(w, y) / u

    u0, p0 = pair(b * b)

    def prove(l, h, a, c, depth):
        x, t = l.union(h), a.union(c)
        y = b * b + x * x + 2 * x * b * t
        y = max(A(0), y.lower()).union(y.upper())
        if y.upper() < 12:
            g, p = pair(y)
            lhs = g / (evaluate(z, x * x) * u0) * (p * x * t + b * (p - p0)) ** 2
            v = max(A(0), a.lower(), -c.upper())
            rhs = A(1) / 1000 + l * l / (1 + l * l / 14) * (A(8) / 1000 + v * v / 4)
            if lhs < rhs:
                return 1
        assert depth < 50
        if (h - l).upper() > (c - a).upper():
            k = (l + h) / 2
            return prove(l, k, a, c, depth + 1) + prove(k, h, a, c, depth + 1)
        k = (a + c) / 2
        return prove(l, h, a, k, depth + 1) + prove(l, h, k, c, depth + 1)

    return prove(A(0), (3 * b).upper(), A(-1), A(1), 0)


def elementary(mom, B=B, C=C, first=820):
    b = arb(F(B,1000))
    cells = []
    for i in range(first, B, 3):
        cells.append(square_cells((A(i) / 1000).union(A(min(i + 3, B)) / 1000)))
    x = b * b * (3 + 6 * visit.mean_square(b))
    a = 3 * b
    tilt = character(2, a)
    norm = A(mom["full_normalizer_lower"]) / TOP
    one = (A(1) / 1000 + x / (1 + x / 14) * (A(8) / 1000 + (1 + 3 * tilt**3) / 16)) / norm
    scale = a * a / (4 + a * a / (6 + a * a / 8)) ** 4 / character(1, a) ** 4
    assert a * a < 16
    two = A(mom["pair_residual_upper"]) / TOP * scale * x
    c = A(C) / 10**6
    assert 0 < two < one
    star = ((1 + 3 * c) * one + 3 * (1 - c) * two) / 4
    return dict(
        lower_milli=first, cells=cells, field_square=up(x), one=up(one), two=up(two), star=up(star)
    )


def table(D=D, ALPHA=ALPHA, BETA=BETA, CAP=CAP, HIGH=HIGH, params=None):
    def coeff(a, b, c, n):
        return sum(a[i] * b[j] * c[n - i - j] for i in range(n + 1) for j in range(n + 1 - i))

    def deriv(a):
        return [(i + 1) * v for i, v in enumerate(a[1:])]

    z = [F(1, 4**j * factorial(j) * factorial(j + 1)) for j in range(35)]
    w = [v / (2 * j + 4) for j, v in enumerate(z)]
    d = [p - 3 * q for p, q in zip(z[1:], w[1:])]
    f = [
        2 * coeff(w, deriv(w), z, i) - coeff(w, w, deriv(z), i) - CAP * coeff(z, z, deriv(d), i)
        for i in range(32)
    ]
    assert min(f) > 0 and f[0] > 4 * 3000**3 * F(12, 64) ** 32
    assert A(8).exp() < 3000 and 16 * D * D < 12
    r = arb(4 * D)
    Z = 2 * r.bessel_i(1) / r
    W = Z * character(1, r) / r
    assert W * W / Z < arb(ALPHA) and (Z - 3 * W - A(1) / 4) / r**2 > arb(BETA)
    assert r < 6 and 9 * character(2, r) ** 2 / (1 + 3 * character(2, r)) < A(HIGH) / SCALE
    mu, v, var = params if params is not None else (F(508, 1000), F(190, 1000), F(535, 1000))
    assert character(1, arb(3 * D)) < arb(mu) and character(2, arb(3 * D)) < arb(v)
    for j in range(256):
        a, b = arb(3 * D * j / 256), arb(3 * D * (j + 1) / 256)
        hi = A(1) / 4 if not j else character(1, a) / a
        u = character(1, b)
        assert 3 * u / b > arb(var) and 1 - hi - u * u > arb(var)
    return ang.radial_table(D, ALPHA, BETA, mu, v, var, CAP)


class Short(shapes.ShortShapes):
    def __init__(self, T, floor, slope, high=HIGH, limit=LIMIT, gap_milli=630):
        super().__init__(ang.LINKS, ang.U, ang.N, T, SCALE, high, limit, gap_milli)
        self.floor = floor
        self.slope = slope

    def price(self, path):
        return max(0, super().price(path) - self.floor - self.slope * len(path))


def calc(work, inputs, sites, base=93000, slope=950, *, plan=None, frames=None, short_class=Short):
    if plan is None:
        assert GAMMA >= 630
        T = table()
        high, limit, gap = HIGH, LIMIT, 630
        endpoint, costs, square = D, CO, Q
    else:
        endpoint, costs, square = F(plan.B, 1000), plan.CO, plan.Q
        high, limit, gap = plan.high, plan.limit, plan.gap
        T = table(endpoint, plan.alpha, plan.beta, F(limit, SCALE), high, plan.params)
    calc = short_class(T, base, slope, high, limit, gap)
    with (work / "pairtab").open() as lines:
        counts, old, factors = ang.prepare(lines, calc, frames)
    loops = inputs[0]
    assert old[0] == loops and old[2] == inputs[2]
    short = calc.finish(loops)
    u = character(1, arb(endpoint))
    co = {k: arb(cf(v)) for k, v in costs.items()}
    q = arb(cf(square))
    small = shapes.exact_totals(short, q, arb(visit.RO), co, u, SCALE)
    data = (counts, inputs, factors)
    rows = ang.generating(data, END, (u, co, q))
    X, (_, exc), walk = visit.sectors(*inputs, u, co, q)
    cs = ang.local_costs(T, END, high, gap)
    options = {n: ang.slopes(cs, n, high, limit) for n in range(13, END + 1)}
    assert base >= 0 and slope >= 0
    result = []
    for r, row in enumerate(rows):
        # Upper bounds on mass and first degree of the shared-site majorant.
        mass = A(sites["Z"][0][1][r]) / TOP + A(sites["tail_1e18"]) / 10**18
        deg = 375 * A(sites["degree"][r]) / TOP
        if not r:
            mass -= 1 + 375 * u**4 * q
            deg -= 1500 * u**4 * q
        # The degree sums above omit all tail words. Charge all degrees
        # to END through the slope, then cover higher degrees separately.
        independent = X[r]
        if not r:
            independent -= 375 * u**4 * (q - 4 * u**2)
        tail = independent
        residual = (base * mass + slope * deg) / SCALE
        track = [residual]
        for n, (z, c, e) in enumerate(row):
            if n < 5 or (n - r) % 2:
                continue
            tail -= z
            if n <= 12:
                residual += small[r][n]
                continue

            def excess(t):
                a, b, d = t
                return max(0, a - base - slope * n), b, d

            a, b, d = min(
                map(excess, options[n]),
                key=lambda t: float(z) * t[0] + float(c) * t[1] / n + float(e) * t[2] / (2 * n),
            )
            residual += (a * z + (b * c + d * e / 2) / n) / SCALE
        assert tail > 0 and mass > 0 and deg > 0
        track.append(residual)
        residual += tail * limit / SCALE
        result.append(
            dict(
                mass=up(mass),
                degree=up(deg),
                tail=up(tail),
                steps=list(map(up, track)),
                residual=up(residual),
            )
        )
    return dict(
        cases=short[-1],
        patterns=len(T),
        empty=T[(0, 0, 0, 0)],
        full=T[(7, 7, 7, 7)],
        base=base,
        slope=slope,
        rows=result,
        independent=walk,
    )
