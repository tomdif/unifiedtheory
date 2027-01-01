"""Extrapolated square interpolation, projected hexagons and a joint HS bound."""

from pathlib import Path
import json
from argparse import ArgumentParser
from flint import arb, ctx
import wilson_two_slice_square as z
from wilson_square_products import a, down

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_joint_polygons.json"


def local(t):
    # Here 1 <= t <= 2.
    b = z.B
    u = z.char(1)
    w = u**4
    A = 2 * u
    delta = t * a(".01435") + (t - 1) * a(".00790")
    d = delta / (1 - delta**2).sqrt()
    e = (2 * (t - 1) * A * w + 4 * w * (t + A * A * w)) / (1 - 2 * (t - 1) * w * A)
    assert d < a(".037") and e < a(".0325")
    q = e**2 / (2 * (1 - e))

    def loss(k):
        return (k * q / 2).sinh()

    # On a spatial pair there are at most three singly modified staples per link.
    x = 3 * e / b
    y = 4 * e / b
    assert 4 + x < a("4.1") and 4 + y < 5
    r = R = M = N = P = H = arb(1)
    for _ in range(12):
        v = 4 + 6 * (r + R)
        va = 4 + 12 * R
        vb = 5 + 20 * r
        h = 13 * (R * N).sqrt() + 3 * (R * M).sqrt() + 16 * d
        l = 16 * (r * N).sqrt() + 4 * (r * M).sqrt() + 40 * d
        vs = (v.sqrt() + x) ** 2
        hs = h + 2 * x * v.sqrt() + x * x
        wt = (va.sqrt() + y) ** 2 + vb
        lt = l + y * vb.sqrt()
        common = e / (1 - e * e).sqrt() + loss(8)
        R = (((79520 + 5350 * 2 * vs + 9900 * hs) / 10**6).sqrt() + common) ** 2
        P = (((4040 + 1650 * 2 * vs + 3170 * hs) / 10**6).sqrt().sqrt() + common) ** 4
        J = (((89520 + 5300 * wt + 7900 * lt) / 10**6).sqrt() + loss(4)) ** 2
        r = max(R, J) + d
        v0 = (b * (5 + 12 * R + 8 * r).sqrt() + 5 * e) ** 2
        M = (((350000 + 17500 * (v0 - a("10.321"))) / 10**6).sqrt() + loss(5)) ** 2
        N = ((v0 * 119 / 10000).sqrt().sqrt() + loss(5)) ** 4
        H = (350000 + 17500 * (b * b * (6 + 30 * r) - a("10.321"))) / 10**6
        assert R < r and N < M
    s = 3 + 6 * R
    st = 9 + 36 * R + 24 * ((N * P**3).sqrt().sqrt() + 3 * d) + 12 * ((N * P).sqrt() + 4 * d)
    angle = 6 * (P * H).sqrt() + 3 * (R * M).sqrt() + 9 * d
    W = (595000 + 6800 * s + 80500 * st + 345000 * angle) / 10**8
    c = 1 + 3 * z.char(2, 4 * b)
    m0 = w * (2 * A * c.sqrt() + A * A * w * c) / (1 + A * A * w)
    m1 = w * c
    l2 = 3 * (1 + d) ** 2 * ((t - 1) * m0 + t * m1) / (1 - d) ** 3
    G = (W.sqrt().sqrt() + a("1.114") * l2) ** 4
    return [d, e, r, R, M, N, H, P, st, angle, W, l2, G]


def price():
    # Single-link tangent and fourth moment on the increased field range.
    top = 5 * (z.B + a(".0325"))
    for i in range(8192):
        x0 = top**2 * i / 8192
        x1 = top**2 * (i + 1) / 8192
        v = z.char(1, x1.sqrt())
        assert v**2 < a(".35") + a(".0175") * (x0 - a("10.321"))
        if i < 256:
            assert x1 / 4**4 < a(".0119")
        else:
            assert v**4 < a(".0119") * x0
    n = 256
    scale = 648 * z.char(1) ** 4 / (1 + 4 * z.char(1) ** 6) ** 2
    integral = sum(local(1 + arb(i) / n)[-1] for i in range(1, n + 1)) * scale / n
    v = local(arb(2))
    upper = a("1.080704") * integral.exp()
    d2 = upper * v[-1] * scale / a(".967086")
    return d2, dict(
        n=n, local2=[z.up(i) for i in v], integral=z.up(integral), T2=z.up(upper), d2=z.up(d2)
    )


def record(name):
    return json.loads((DATA.parent / ("wilson_" + name + ".json")).read_text())


def combine(d2):
    assert d2 < a(".195")
    assert record("bent_paths")["dressed"]["total"] <= 1950890000
    assert record("dressed_rectangles")["wind"] < 45320000
    caps = [arb(x) / 10**10 for x in record("magnetic_degrees")["caps"]]
    u = z.char(1)
    t = 2 * u**3
    c = 1 + t**2
    W = u**4 / c**2
    A = t * arb(324 * 12).sqrt()
    B = (2 + 2 * t + t**3) * arb(6).sqrt()
    s4 = a("1.02")
    s8 = a("2.15")
    j = 1 + (s4 + 2 * s8) / 3
    ca = 1 + j * W * A * (A + B * arb(2).sqrt())
    cb = j * W * B * (B + A / arb(2).sqrt())
    g = a(".967086")
    F = (1 + 1 / s4) * a(".090177") ** 2 + 2 * (1 + 1 / s8) * a(".195089") ** 2
    abs_polys = 1296 * u**6 * a("1.080704") * F / c**2 / g
    wind = a(".004532")

    def unit(i):
        return i * (a(".3") / a(".093702") + a(".7") * 2 ** (i - 1) / a(".195"))

    p = x = arb(0)
    pts = [(p, x)]
    for i, h in enumerate(caps, 1):
        gain = ca + i * cb
        if p + h * unit(i) > 1:
            pts.append((arb(1), x + (1 - p) * gain / unit(i)))
            break
        p += h * unit(i)
        x += h * gain
        pts.append((p, x))
    assert len(pts) == 6
    # x rounded up and p rounded down. These also feed WilsonJointPolygons.lean.
    vertices = [
        (0, 0),
        (15962601, 73315707),
        (21703197, 139707268),
        (28898859, 319213255),
        (35521501, 667416430),
        (38532592, 10**9),
    ]
    for (p, x), (hi, lo) in zip(pts, vertices):
        assert p * 10**9 >= lo and x * 10**9 <= hi
    assert abs_polys < a(".03953478")
    eta = max(x * x / p for p, x in pts[1:])
    rem = min((a(".1014889") ** 2 - eta * (1 - p)).sqrt() - x for p, x in pts)
    avail = (rem - wind - abs_polys) * a("1.67219")
    return dict(
        s4=z.up(s4),
        s8=z.up(s8),
        ca=z.up(ca),
        cb=z.up(cb),
        polygons=z.up(abs_polys),
        eta=z.up(eta),
        points=[[z.up(p), z.up(x)] for p, x in pts],
        rem_low=down(rem),
        available_low=down(avail),
    )


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    d2, p = price()
    out = combine(d2)
    return dict(price=p, result=out)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    q = run(160)
    assert q == run(256)
    data = json.dumps(q, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")
