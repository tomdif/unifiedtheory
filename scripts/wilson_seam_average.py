"""Exact rational per-degree response certificates for WILSON_SEAM_AVERAGE.md."""

from fractions import Fraction as Q
from math import isqrt
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("The verifier uses assertions.")
A = Q(61, 5)
B = Q(11, 10)
T = 10**8
DEN = 10**7


def floor(x):
    return (x * T) // 1


def sqrt_floor(x):
    return isqrt(floor(x * T))


def mean_upper(g):
    # Consecutive fractions for I_2 / I_1, ending on an upper bound.
    t = 6 * g
    q = Q(0)
    for j in range(24, 1, -1):
        q = t / (2 * j + t * q)
    upper = Q(floor(q) + 1, T)
    assert q < upper < 1
    return upper


def test(g, d, m, c):
    # Fourth moment comparison reduced to positive coefficients of x^4
    # and a positive quadratic in x for x=|shifted mean|.
    S = d * (1 - m * m)
    a = A / (g * g)
    k = 1 / c - B
    u = 2 * k - a / S - 4 * B / 3
    v = (k - Q(2, 3) * B * (1 - Q(1, d))) * S - a - B * m * m
    return k > 0 and u > 0 and v > 0 and u * v > B**2 * m**2


def certificate(g, d, m):
    lo, hi = 0, DEN // 2
    assert not test(g, d, m, Q(hi, DEN))
    while hi - lo > 1:
        h = (lo + hi) // 2
        if test(g, d, m, Q(h, DEN)):
            lo = h
        else:
            hi = h
    c = Q(lo, DEN)
    assert test(g, d, m, c)
    return c


def cuts(g):
    m = mean_upper(g)
    cs = [certificate(g, d, m) for d in range(1, 7)]
    hs = [Q(sqrt_floor(1 / (1 - c)), T) for c in cs]
    slope = (hs[-1] - hs[0]) / 5
    offset = hs[0] - slope
    assert slope > 0 and offset > 0
    for d, c in enumerate(cs, 1):
        assert (offset + slope * d) ** 2 * (1 - c) <= 1
    rt = Q(sqrt_floor(Q(12)), T)
    full = rt * hs[-1] / g
    punctured = rt * offset / (g - rt * slope)
    assert g > rt * slope and hs[-1] > hs[0]
    return cs, offset, slope, full, punctured, m


def row(g):
    cs, a, b, full, partial, m = cuts(g)
    up_pi = Q(3464102, 10**6)
    assert up_pi**2 > 12
    lim = []
    for typ, c in [("full", full), ("punctured", partial)]:
        l = min(Q(6), Q((c * 1000) // 1, 1000))

        def cost(z):
            lower = a + b * 6 if typ == "full" else a + b * z
            return (g * z / lower) ** 2 / 12

        assert cost(l) < 1
        gap = 1 - Q(sqrt_floor(cost(l)) + 1, T)
        assert 0 < gap and cost(l) <= (1 - gap) ** 2
        pi_gap = 1 - Q(sqrt_floor(cost(up_pi)) + 1, T)
        lim.append(
            dict(
                kind=typ,
                spectral_cut=str(l),
                guaranteed_gap=str(gap),
                pi_flux_gap=str(pi_gap) if pi_gap > 0 else None,
                threshold_below_true=float(Q(floor(c), T)),
            )
        )
    return dict(
        g=str(g), degrees=list(map(str, cs)), mean=str(m), intercept=str(a), slope=str(b), limits=lim
    )


def main():
    assert 4 * 11 * 200 > 90**2 and 4 * 852 * 2730 > 2655**2
    data = [
        row(Q(g, 1000))
        for g in [
            605,
            650,
            700,
            730,
            750,
            775,
            800,
            850,
            900,
            940,
            950,
            1000,
            1040,
            1045,
            1050,
            1052,
            1053,
            1054,
            1060,
            1080,
            1087,
        ]
    ]
    for r in data:
        f, h = r["limits"]
        print(
            "%6.3f" % float(Q(r["g"])),
            *[
                f"{a['threshold_below_true']:.6f} ({float(Q(a['pi_flux_gap'] or 0)):.6g})"
                for a in (f, h)
            ],
        )
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_seam_average.json"
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
