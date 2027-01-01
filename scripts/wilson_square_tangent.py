"""Outward integer enclosures for WILSON_SQUARE_TANGENT.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

P = 10**15
U0 = 104 * P // 100
U1 = 59 * P // 100
STEP = P // 20000
C0 = P // 10**6
R0 = P // 10**6
H0 = P // 100
KMAX = P // 40
TIME = 96 * P // 1000
OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_square_tangent.json"


def up(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def mul(*args):
    v = args[0]
    for b in args[1:]:
        v = up(v * b, P)
    return v


def power(x, k):
    assert k >= 0
    return up(x**k, P ** (k - 1)) if k else P


def root(x):
    y = isqrt(P * x)
    return y + int(y * y < P * x)


def weighted(k, v, choice, m=None):
    # Each theta is the displayed rational number top / bot.
    vals = []
    for top, bot in choice:
        if k == 4:
            moment = up(P * (bot + 4 * top) ** 2, 16 * bot * top)
        else:
            moment = up(P * (4 * bot + k * top), 16 * bot)
        if m is None:
            total = sum(up(comb(k, d) * v[d] * bot, bot + d * top) for d in range(k + 1))
        else:
            assert k == 4
            total = sum(
                comb(3, d)
                * (up(v[d] * bot, bot + d * top) + up(mul(m, v[d]) * bot, bot + (d + 1) * top))
                for d in range(4)
            )
        vals.append(root(mul(moment, total)))
    return min(vals)


def family(f, a, R):
    # Right families excluding the singleton plaquette equal to the acting plaquette.
    U = f.copy()
    prev = f
    for j in range(1, 5):
        nxt = []
        for i in range(5 - j):
            high = max(up(prev[i + t], t) for t in range(1, 6 - j - i))
            val = up((4 - i) * (mul(a, prev[i + 1]) + mul(R, high)), j)
            U[i] += val
            nxt.append(val)
        prev = nxt
    return U


def prices(lo, hi, C, R, u_ref=U0):
    assert 0 < lo < hi
    inv = up(P * P, lo)
    hi2 = power(hi, 2)
    c = mul(power(hi, 4), C)
    a = 3 * c
    b = a + R
    v = power(mul(P + b, inv), 2)
    vs = [power(v, d) for d in range(5)]
    small = [(t, 1) for t in (1, 2, 3, 4, 6, 10, 20)]
    large = [(3, 5), (4, 5), (1, 1), (13, 10), (3, 2), (2, 1), (3, 1), (4, 1), (6, 1)]
    f = [0] + [mul(power(hi, 4 - k), weighted(k, vs, small)) for k in range(1, 4)]
    f.append(weighted(4, vs, large) + up(C, 2))
    z = root(P + v)
    g = [0, up(hi2, 4), up(mul(hi, z), 4), up(P + v, 4), up(mul(inv, z, P + v), 2)]
    U = family(f, a, R)
    G = family(g, a, R)
    b3 = power(P + b, 3)
    left = mul(a, G[1]) + mul(R, max(G[1:])) + up(mul(C, b3), 2)
    D = max(up(U[i] + left, i) for i in range(1, 5))
    # At a specified slot of a low neighbor on the left,
    # the bare same-plaquette vacuum contraction returns to low support.
    Q = U[1] + mul(a, G[1]) + mul(R, max(G[1:])) + up(mul(C, b3 - P), 2)
    m = power(mul(b, inv), 2)
    f[4] = weighted(4, vs, large, m) + up(C, 2)
    local = family(f, a, R)[0] + up(mul(C, b, b3), 2)
    full = family([0, 0, 0, 0, P], a, R)[0]
    self_high = up(mul(power(inv, 4), power(P + b, 4) - P + full), 2)
    r_source = 4 * local + 36 * mul(c, Q)
    c_source = (
        P // 2
        + C
        + up(13 * power(C, 2), 2)
        + up(2 * mul(R, max(power(inv, 6), power(inv, 7), up(3 * power(inv, 8), 4))), 3)
    )
    tang_low = mul(power(u_ref, 4), max(power(inv, 6), power(inv, 8)))
    tang_high = mul(power(up(P * hi, u_ref), 4), 12 * Q + self_high)
    return 4 * D, c_source, r_source, P + 13 * C, tang_low, tang_high


def flow(step=STEP, visitor=None):
    assert (U0 - U1) % step == 0
    C, R, L, H = C0, R0, P, H0
    ticks = 0
    digest = sha256()
    nodes = []
    for hi in range(U0, U1, -step):
        lo = hi - step
        # Fixed upper boxes enclose the entire linear barriers.
        cb, rb, lb, hb = C + 2 * step, R + 2 * step, L + 12 * step, H + 8 * step
        speed, dC, source, a, b, h = prices(lo, hi, cb, rb)
        dt = (step * P * P) // (hi * speed)
        assert dt > 0 and hi * dt * speed <= step * P * P
        dR = max(0, source - (speed * R) // P)
        dL = mul(a, lb) + mul(b, hb)
        dH = mul(h, lb)
        C += mul(dt, dC) + 1
        R += mul(dt, dR) + 1
        L += mul(dt, dL) + 1
        H += mul(dt, dH) + 1
        ticks += dt
        assert C <= cb and R <= rb and L <= lb and H <= hb, (hi, C - cb, R - rb, L - lb, H - hb)
        row = [lo, ticks, C, R, L, H, speed, dt]
        if visitor is not None:
            visitor(row)
        digest.update((" ".join(map(str, row)) + "\n").encode())
        if lo == U1 or (U0 - lo) % (P // 20) == 0:
            nodes.append(row)
    return dict(
        steps=(U0 - U1) // step,
        digest=digest.hexdigest(),
        ticks=ticks,
        final=[C, R, L, H],
        nodes=nodes,
    )


def checks(data):
    assert data["ticks"] >= TIME
    C, R, L, H = (F(x, P) for x in data["final"])
    k, u = F(KMAX, P), F(U0, U1)
    rho = F(169, 100)
    assert k * u < 1 and rho * k**4 < 1
    assert k**4 * C < F(C0, P)
    assert (k * u) ** 6 * R < F(R0, P)
    assert L <= rho and (k**2 * u**6) * H <= rho * F(H0, P)
    r = F(96, 1000)
    A = (1 - r * r / 8) / ((1 - r * r / 12) * (1 - r * r / 4))
    assert r * A / 4 <= k and rho * (F(7, 2) * A / 4) ** 4 < 1
    r0 = F(9595, 100000)
    assert r0 + r0**2 / (2 * (100 - r0**2)) < r
    t = 3 * F(31415, 10000) ** 2 * r0 / 22
    assert (F(7, 2) / r) ** 4 > (1 / t + t / 3) ** 7
    return dict(
        gap_multiplier=str(rho),
        maximum_norm=str(k),
        wilson_radius=str(r),
        inner_radius=str(r0),
        source=7,
        final_upper_e15=[
            up(x.numerator * P, x.denominator)
            for x in [k**4 * C, (k * u) ** 6 * R, L, (k**2 * u**6) * H, rho * (F(7, 2) * A / 4) ** 4]
        ],
    )


def run():
    data = flow()
    return dict(
        scale=P,
        step=STEP,
        flow=data,
        checks=checks(data),
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    obj = run()
    text = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
