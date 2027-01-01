#!/usr/bin/env python3
"""Arb calculation for WILSON_SPHALERON.md. The center is a cube center."""
from math import factorial
import argparse
import json
from pathlib import Path
from flint import arb, ctx
from itertools import combinations_with_replacement
from functools import lru_cache

OUT = Path(__file__).resolve().parents[1] / "data/wilson_sphaleron.json"
zero = arb(0)
one = arb(1)


def plus(p, q):
    return tuple(a + b for a, b in zip(p, q))


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def conj(p):
    return (p[0],) + tuple(-v for v in p[1:])


def scale(p, a):
    return tuple(x * a for x in p)


def sq(p):
    return sum(v * v for v in p)


@lru_cache(None)
def link(x, y, R, mode):
    # doubled positions relative to c0
    m = tuple((i + j) // 2 for i, j in zip(x, y))
    rr = arb(sq(m)) / 4
    q = scale(mul(conj(x), y), 1 / arb(sq(x) * sq(y)).sqrt())
    t = q[0].acos()
    if mode == "mid" or rr >= R * R and mode != "uncut":
        f = one / 2
        df = zero
    else:
        f = rr / (rr + R * R)
        df = -2 * R * f / (rr + R * R)
        if mode == "minus":
            f = 1 - f
            df = -df
    w = (t * f).cos()
    u = (t * f).sin()
    return ((w,) + scale(q[1:], u / t.sin()), (-u * t * df,) + scale(q[1:], w * t * df / t.sin()))


def face(z, R, mode):
    points = [plus(z, (i, j, 0, 0)) for i, j in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
    val = (one, zero, zero, zero)
    deriv = (zero,) * 4
    for x, y in zip(points, points[1:] + points[:1]):
        a, da = link(x, y, R, mode)
        val, deriv = mul(val, a), plus(mul(deriv, a), mul(val, da))
    return 1 - val[0], -deriv[0]


def select(R):
    for a, b in combinations_with_replacement(range(0, 2 * R + 2, 2), 2):
        for c, d in combinations_with_replacement(range(1, 2 * R + 1, 2), 2):
            z = (a, b, c, d)
            s = sq(z)
            if s + 1 - 2 * b < 4 * R * R:
                n = 6 * (1 + (a != b)) * (1 + (c != d)) * (1 + (a != 0)) * (1 + (b != 0)) * 4
                yield z, n, s <= 4 * R * R


# Truncated power series for the path f(u)=1/2+u(fplus-1/2).
ORDER = 12


@lru_cache(None)
def series(x, y, R):
    m = tuple((i + j) // 2 for i, j in zip(x, y))
    rr = arb(sq(m)) / 4
    q = scale(mul(conj(x), y), 1 / arb(sq(x) * sq(y)).sqrt())
    t = q[0].acos()
    delta = (rr / (rr + R * R) - one / 2) * t if rr < R * R else zero
    w = (t / 2).cos()
    a = (t / 2).sin()
    start = (w,) + scale(q[1:], a / t.sin())
    diff = (-a,) + scale(q[1:], w / t.sin())
    seq = [start]
    if delta != 0:
        seq.append(scale(diff, delta))
        for k in range(2, ORDER):
            seq.append(scale(seq[-2], -(delta**2) / (k * (k - 1))))
    return seq, abs(delta)


def path_face(z, R):
    pts = [plus(z, (i, j, 0, 0)) for i, j in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
    cur = [(one, zero, zero, zero)]
    freq = zero
    for x, y in zip(pts, pts[1:] + pts[:1]):
        ser, a = series(x, y, R)
        freq += a
        out = [(zero,) * 4] * min(ORDER, len(cur) + len(ser) - 1)
        for i, v in enumerate(cur):
            for j, w in enumerate(ser[: ORDER - i]):
                out[i + j] = plus(out[i + j], mul(v, w))
        cur = out
    assert len(cur) == ORDER
    return [1 - cur[0][0]] + [-v[0] for v in cur[1:]], freq**ORDER / factorial(ORDER)


def bounds(v, d=12):
    s = 10**d
    a = int((v.lower() * s).floor().unique_fmpz())
    b = int((v.upper() * s).ceil().unique_fmpz())
    assert 0 <= b - a <= 2
    return [a, b]


def profile(R):
    cells = list(select(R))
    rows = {}
    for mode in ["uncut", "plus", "minus", "mid"]:
        total, dt, peak, num = zero, zero, zero, 0
        for z, n, old in cells:
            if mode == "uncut" and not old:
                continue
            v, d = face(z, R, mode)
            peak = peak.max(v)
            total += n * v
            dt += n * d
            num += n
        rows[mode] = dict(
            plaquettes=num, action=bounds(total), derivative=bounds(dt), largest=bounds(peak)
        )
        if mode in ("plus", "minus"):
            assert dt < 0 and peak < arb("0.003")
        if mode == "plus":
            endpoint = total
        if mode == "mid":
            midpoint = total
    assert rows["plus"] == rows["minus"]
    c = [zero] * ORDER
    tail = zero
    for z, n, old in cells:
        p, e = path_face(z, R)
        c = [a + n * b for a, b in zip(c, p)]
        tail += n * e
    assert c[0].overlaps(midpoint)
    assert all(c[k].contains(0) for k in range(1, ORDER, 2))
    cost = c[2] + sum(max(zero, v.upper()) for v in c[4::2]) + tail
    assert cost < 0
    rows["path"] = dict(
        even_coeff=[bounds(x) for x in c[::2]],
        remainder=bounds(tail),
        quadratic_upper=bounds(cost),
        height=bounds(midpoint - endpoint),
    )
    return rows


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--bits", type=int, default=192)
    args = p.parse_args()
    ctx.prec = args.bits
    data = dict(grid=10**12, rows={str(r): profile(r) for r in (5, 7)})
    print(json.dumps(data))
    if args.write:
        OUT.write_text(json.dumps(data, indent=2) + "\n")
    else:
        assert data == json.loads(OUT.read_text())


if __name__ == "__main__":
    main()
