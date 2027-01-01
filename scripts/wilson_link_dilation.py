"""Replay the positive spatial-link dilation at b=1.020 on two open slices.

Exact Bernstein signs for the two-link estimate and outward-rounded Arb
bounds elsewhere. No input from the Wilson sampling programs.
"""

from argparse import ArgumentParser
from pathlib import Path
from math import factorial
import json

from flint import arb, ctx
import wilson_two_slice_square as base
import wilson_winding_moments as angles
import wilson_square_products as squares

RECORD = Path(__file__).resolve().parents[1] / "data/wilson_link_dilation.json"
if not __debug__:
    raise RuntimeError("Use python without -O")

# In each row the last four integers, in millionths, describe
# a + h exp(-d r^2) - k exp(-2d r^2), a majorant for R_1(r)^2.
# The first entry describes ell = 1 + n / 1000.
ENVELOPES = [
    (20, 464649, 297836, 400513, 11795),
    (25, 423637, 319357, 423982, 14363),
    (30, 390952, 334271, 445558, 17128),
    (35, 362679, 345722, 458673, 19693),
    (40, 337662, 355621, 467317, 22079),
    (45, 315773, 365143, 477647, 24523),
    (50, 295688, 377126, 490991, 26910),
    (60, 262537, 383774, 491175, 31284),
]


def setup(bits):
    global b, u, e, L
    ctx.prec = bits
    b = base.B = arb(51) / 50
    u = c(1, b)
    e = arb("0.0144")
    L = arb("0.000053")
    assert 4 * u**4 / (1 - 16 * u**8).sqrt() < e
    q = e**2 / (2 * (1 - e))
    for n in range(1, 9):
        assert (n * q / 2).sinh() < n * L


def up(x, D=10**9):
    return int((x * D).upper().ceil().unique_fmpz())


def c(j, x):
    return x.bessel_i(j + 1) / x.bessel_i(1)


def vmax(x, y):
    if x > y:
        return x
    if y > x:
        return y
    return x.union(y)


def angular_tail():
    # Same error test as the square verifier, using h<=1.16 and
    # the corresponding smaller lower bound on the normalizer.
    B = base.B
    n = 32
    x = 6 * B
    assert B <= arb("1.16001")
    assert x / 2 / (n // 2 + 1) < arb(1) / 2
    D = 2 * (x / 2) ** n / (factorial(n // 2) * factorial(n // 2 + 1))

    def w(j):
        return (B / 2) ** j / factorial(j + 1)

    l = 11
    assert x / (2 * (l + 1)) < 1
    assert arb(l + 2) ** 3 / (l + 1) ** 3 * (B / 2) / (l + 2) < arb(1) / 2
    temporal = 2 * (l + 1) ** 3 * w(l) * base.radial(l - 1, x) ** 2
    trunc = 2 * D * base.radial(0, x) * sum((i + 1) ** 3 * w(i) for i in range(l))
    rounded = arb(2 * 4 * 32**2 * 21) / base.V
    err = trunc + temporal + rounded
    den = (-B).exp() / base.radial(0, B)
    assert den - err > arb(".25")
    assert 2 * err / (den - err) < arb(4) / 10**6
    return {"error_e12": up(err, 10**12)}


class Grid(angles.Traces):
    def __init__(self):
        self.R, self.L, self.N, self.J, self.P = 6, 10, 31, 1, 2
        self.W, self.H = 65, 21
        self.error = angular_tail()


def pair():
    checks = {}
    for v in range(100, 117, 4):
        base.B = arb(v) / 100
        S = Grid()
        a, t = S.mat(1, 1, 0, 1, 0, 1)
        l, y = S.mat(1, 1, 0, 1, 1, 0)
        S.num = (a - l) * (t - y)
        S.den = S.mat(0, 0, 0, 0, 0, 0)[0] ** 2
        assert (1 + arb(4) / 10**6) ** 2 - 1 < arb(1) / 10**5
        intercept = 8560 + 144 * (v - 102)
        checks[str(v)] = S.test(
            intercept * 1000 * 102**2, 600000 * v**2, 0, 740000 * v**2, 10**8 * 102**2
        )
        S.coeffs.cache_clear()
    base.B = b
    return checks


def V(x):
    return arb(".35") + arb(".0175") * (x - arb("10.321"))


def radials():
    N = 1024
    for i in range(8 * N):
        x = arb(i + 1) / N
        r = c(1, x)
        y = (arb(i) / N) ** 2
        assert r**2 < V(y)
        if i >= N:
            assert r**4 < arb(".0119") * y
    # m(r)<=r/4 for r<=1
    assert arb(1) / 256 < arb(".0119")


def moments(S, T):
    # Unscaled couplings S and T are maxima over spatial & temporal faces.
    v, t = S / b, T / b
    assert S >= b - arb("1e-10") and T >= b - arb("1e-10")
    sm = vmax(S, b + e)
    xs, xt = 4 * sm + T, 6 * T
    assert xs < 8 and xt < 8 and 4 * sm < 6 and 5 * T < 6 and T < arb("1.16")

    def var(x):
        return (1 + 3 * c(2, x)) / 4

    def shift(h):
        return arb(".0865") + arb(".144") * (h - b)

    stop = arb("1.16")
    mid = sm if sm < stop else stop
    R = r = M = N = arb(1)
    x = 3 * e / b
    for _ in range(14):
        a = v * v * (3 + 6 * R) + t * t + 6 * v * t * r
        h = vmax(v, t) ** 2 * (13 * (R * N).sqrt() + 3 * (R * M).sqrt() + 16 * e)
        aa = v * v * (4 + 12 * R)
        bb = t * t * (5 + 20 * r)
        hh = v * t * (16 * (r * N).sqrt() + 4 * (r * M).sqrt() + 40 * e)
        rr = (
            (
                shift(mid)
                + arb(".012") * (a.sqrt() + x) ** 2
                + arb(".0074") * (h + 2 * x * a.sqrt() + x * x)
            ).sqrt()
            + (sm - mid) * var(xs)
            + 7 * L
        ) ** 2
        pp = (
            (
                shift(T)
                + arb(".006") * ((aa.sqrt() + 4 * e / b) ** 2 + bb)
                + arb(".0074") * (hh + 4 * e / b * bb.sqrt())
            ).sqrt()
            + 4 * L
        ) ** 2
        R = rr
        r = vmax(rr, pp) + e
        D = ((S * S * (4 + 12 * R) + T * T + 8 * S * T * r).sqrt() + 4 * e) ** 2
        M = (V(D).sqrt() + 4 * L) ** 2
        N = ((arb(".0119") * D).sqrt().sqrt() + 4 * L) ** 4
    A = ((S * S * (3 + 6 * R) + T * T + 6 * S * T * r).sqrt() + 3 * e) ** 2
    return A, S * S * (4 + 12 * R), T * T * (5 + 20 * r), R, r


def pressure(S, T, time=False):
    a, y, z, R, r = moments(S, T)
    B = T if time else S
    ex = 3 * vmax(S, b + e) + T
    assert B < arb("1.5")
    d = [(j + 1) * c(j, B) for j in range(17)]
    # j>=16, omit character moments and majorize the positive derivative.
    tail = 4 * 17**2 * (B / 2) ** 15 / factorial(16)
    assert arb(18) ** 2 / 17**2 * (B / 2) / 17 < arb(1) / 2
    den = arb(1)
    num = c(1, B) + tail
    for j in range(1, 16):
        if time:
            g = (
                arb(".0119")
                * (y * z).sqrt()
                * (c(j, 4 * S) * c(j, 5 * T) / c(1, 4 * S) / c(1, 5 * T)) ** 2
            )
        else:
            g = ((arb(".0119") * a).sqrt().sqrt() * c(j, ex) / c(1, ex) + 3 * L) ** 4
        den += (j + 1) * g * d[j]
        num += (j + 1) * g * (d[j - 1] + d[j + 1]) / 2
    p = num / den
    for j in range(1, 16):
        assert (d[j - 1] + d[j + 1]) / 2 > p * d[j]
    assert 0 < p < 1
    return p, [up(t) for t in (p, R, r)]


def face(l, m, n):
    if m == 1:
        return b * l, arb(0)
    if m == 2:
        return b * l**2, b * (l**2 - 1)
    if m == 3:
        s = arb(2250 + 6 * n // 5) / 1000
        R = arb(2735 + 3 * n) / 1000
        a = 1
    else:
        s = arb(1)
        R = arb(2600 + 11 * n // 2) / 1000
        a = 2
    t = b.sqrt() * (l**2 - 1) * ((a == 2) * s.sqrt() + 1 / s.sqrt())
    z = 1 - t / R
    assert 0 < z < 1
    C = b / 2 * ((s * l ** (2 * a) + l**4 / s) / z - s - 1 / s) + t * R / 2 - 2 * z.log()
    return b * l**m / z, C


def costs(l, n):
    pairs = [face(l, j, n) for j in (1, 2, 3, 4)]
    X, Y = pairs[0][0], pairs[1][0]
    assert b < X < Y < pairs[2][0] < pairs[3][0]

    # Raise all selected spatial couplings together, stopping at Y.
    # Then raise the temporal couplings. Finish the two higher groups.
    def integ(a, b1, T, time=False):
        nsteps = 32
        step = (b1 - a) / nsteps
        partial = arb(0)
        for i in range(1, nsteps + 1):
            S = a + i * step
            p, rec = pressure(T, S, True) if time else pressure(S, T)
            partial += p * step
        return partial, rec

    x, rx = integ(b, X, b)
    y, ry = integ(X, Y, b)
    y += x
    t, rt = integ(b, Y, Y, True)
    z, rz = integ(Y, pairs[2][0], Y)
    z += y
    w, rw = integ(pairs[2][0], pairs[3][0], Y)
    w += z
    q = []
    table = []
    for (B, C), A, rec in zip(pairs + [pairs[1]], [x, y, z, w, t], [rx, ry, rz, rw, rt]):
        q.append(A + C)
        table.append([up(B), up(C), *rec, up(A / (B - b)), up(q[-1])])
    return q, table


def angular(n, ai, hi, ki, di):
    l = 1 + arb(n) / 1000
    a, h, k, d = [arb(i) / 10**6 for i in (ai, hi, ki, di)]
    a += arb("0.000120")
    grid = 512
    assert 4 + 8 * l + 8 * l * l + 2 * h * d + 4 * k * d < 22
    slack = arb(22) / (8 * grid**2)
    assert a + h - k > slack
    X = arb(24)
    assert k * (-d * X**2).exp() < h
    assert (-2 * (l - 1) * X * c(1, X)).exp() < a
    for i in range(1, 24 * grid + 1):
        x = arb(i) / grid
        y = (-d * x * x).exp()
        H = (l * x.bessel_i(2) / (l * x).bessel_i(1)) ** 2
        assert a + h * y - k * y * y > H + slack, (n, i, H, a + h * y - k * y * y)
    return a, h, k, d


def smooth0(env, v):
    a, h, k, d = env
    B = h / (1 + 2 * v * d) ** 2
    C = k / (1 + 4 * v * d) ** 2
    r = (1 + 4 * v * d) / (2 + 4 * v * d)
    return a + B * (1 - r) * (r * B / C) ** (r / (1 - r))


def adjoint(l):
    x = arb(1)
    y = arb(40)

    def deriv(r):
        return r.bessel_i(4) / r.bessel_i(3) + 2 / r - l * c(1, l * r)

    assert deriv(x) > 0 and deriv(y) < 0
    for _ in range(36):
        z = (x + y) / 2
        if deriv(z) > 0:
            x = z
        else:
            assert deriv(z) < 0
            y = z
    return (l * y.bessel_i(3) / (l * x).bessel_i(1)) ** 2


def high(l):
    # At the maximum r>=sqrt(j(j+2)/(l^2-1)), use contour shift.
    z = l * (arb(15) / (l * l - 1)).sqrt()
    t = (l - (l * l - 1).sqrt()) ** 2
    return (l * z.bessel_i(0) / z.bessel_i(1)) ** 2 * t, t


# Upper envelopes for the signed second harmonic after temporal averaging.
# h', k', d' in millionths, with the same usage as ENVELOPES.
HARMONICS = {
    20: (228643, 424169, 12681),
    25: (237780, 441880, 15421),
    30: (238638, 453748, 18367),
    35: (238670, 457798, 21077),
    40: (239113, 457635, 23549),
    45: (238372, 456010, 25991),
    50: (240724, 457046, 28324),
    60: (234526, 441666, 32707),
}


def temporal(n, env):
    a, h, k, d = env
    g = h / (1 + 2 * b * d) ** 2
    j = k / (1 + 4 * b * d) ** 2
    r = d / (1 + 2 * b * d)
    t = 2 * d / (1 + 4 * b * d)
    p, q, u1 = [arb(i) / 10**6 for i in HARMONICS[n]]
    e1 = arb(".000120")
    # The same upper bound for the zeroth component is a two-exponential sum.
    X = arb(36)
    grid = 128
    assert 0 < a + h * h / (4 * k) < 1
    assert a + h - k > 0
    assert g * (-(X**2) * r).exp() < e1 and q * (-(X**2) * u1).exp() < p
    assert 2 / b + 2 * p * u1 + 4 * q * u1 < 3
    loss = arb(3) / (8 * grid**2)

    def angular2(z):
        return 1 - 2 * (z - 1 + (-z).exp()) / (z * z)

    assert a + e1 + p - q > loss
    for i in range(1, 36 * grid + 1):
        y = (arb(i) / grid) ** 2
        z = y / (2 * b)
        G = (
            a * angular2(z)
            + g * (-r * y).exp() * angular2(z / (1 + 2 * b * d))
            - j * (-t * y).exp() * angular2(z / (1 + 4 * b * d))
        )
        m = (-u1 * y).exp()
        assert a + e1 + p * m - q * m * m > G + loss, (n, i, G, a + e1 + p * m - q * m * m)
    return [(a, g, j, r, t), (a + e1, p, q, u1, 2 * u1)]


def smooth_square(env, v):
    # Sum u_i exp(-a_i y), y=|mean|^2. Allow unequal radii.
    a, g, j, r, t = env
    terms = [
        (a * a, 0),
        (2 * a * g, r),
        (-2 * a * j, t),
        (g * g, 2 * r),
        (-2 * g * j, r + t),
        (j * j, 2 * t),
    ]
    E = []
    for c0, h in terms:
        H = 1 + 2 * v * h
        E.append((c0 / H**2, h / (H * r)))
    # Grid in x=r y with error from the second derivative.
    M = sum(abs(x) * y * y for x, y in E)
    grid = 512
    right = arb(16)
    loss = M / (8 * grid**2)
    cap = 0
    val = [c0 for c0, _ in E]
    inc = [(-h / grid).exp() for _, h in E]
    for _ in range(16 * grid + 1):
        cap = max(cap, up(sum(val)))
        val = [x * y for x, y in zip(val, inc)]
    tail = sum(x * (-right * y).exp() for x, y in E if x > 0)
    return (arb(max(cap, up(tail))) / 10**9 + loss).sqrt()


def simple(n, A, q):
    env = temporal(n, A)
    M = []
    for i in range(5):
        price = u * (q[4] + 8 * q[0] + i * (q[1] - 2 * q[0])).exp()
        M.append([price * smooth_square(H, i * b) for H in env])
    return M


def run(bits):
    setup(bits)
    radials()
    result = {"pair": pair(), "rows": {}}
    P, Q, r = arb("1.145"), arb("1.164"), arb(".782")
    assert 6 * c(2, b) / (2 * u) ** 2 < arb("1.024")
    assert arb("1.024") * P * 2 / 3 < r
    assert b / (4 * u) < arb("1.05")
    assert (2 * arb("1.05")) ** 3 * Q**2 / 24 < r**2
    assert 2 * arb("1.05") * Q / 5 < r
    for row in ENVELOPES:
        n = row[0]
        l = 1 + arb(n) / 1000
        q, pr = costs(l, n)
        a0 = q[4] + 8 * q[0]
        delta = q[1] - 2 * q[0]
        A = angular(*row)
        ds = [smooth0(A, b * (i + 1)) for i in range(5)]
        W = up(u * a0.exp() * ds[0], 10**6)
        F = max(up((2 * delta).exp() * (ds[i] / ds[0]) ** (arb(2) / i), 10**6) for i in range(1, 5))
        w = arb(W) / 10**6
        f = arb(F) / 10**6
        a2 = adjoint(l)
        x, t = high(l)
        for i in range(5):
            h = f ** (arb(i) / 2)
            g = (a0 + i * delta).exp()
            assert u * g * ds[i] < w * h
            assert u**2 * g * a2 < w**2 * h * P
            assert (u * t) ** 3 * g * x < w**3 * h * Q**2
        assert u * t < w * Q
        phi = [up((2 * (q[i - 1] - i * q[0])).exp(), 10**6) for i in (3, 4)]
        M = simple(n, A, q)
        skew = 864 * arb("1.080704") / arb(".967086") * (M[2][0] ** 6 + 3 * M[2][1] ** 6)
        result["rows"][str(n)] = {
            "face_e9": pr,
            "single_e9": [up(u * (a0 + i * delta).exp() * ds[i]) for i in range(5)],
            "majorant_e6": [W, F, *phi],
            "simple_e9": [[up(z) for z in v] for v in M],
            "skew_lambda_e9": up(skew),
        }
        if n == 60:
            assert M[2][0] < arb(".141353")
            assert M[2][1] < arb(".126180")
            assert skew < arb(".019392")
    return result


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    output = run(160)
    assert output == run(256)
    output["geometry"] = squares.geom(6)
    data = json.dumps(output, sort_keys=True, indent=2) + "\n"
    if args.write:
        RECORD.write_text(data)
    assert RECORD.read_text() == data
    print("Matched 160 and 256 bits.")
    for n, v in output["rows"].items():
        print(n, v["majorant_e6"], v["simple_e9"][2], v["skew_lambda_e9"])


if __name__ == "__main__":
    main()
