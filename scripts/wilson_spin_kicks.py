"""Outward-rounded evaluations and exact scalar controls for WILSON_SPIN_KICKS.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_spin_kicks.json"
SMALL = (
    ("0.0001", "0.00004047"),
    ("0.01", "0.00398"),
    ("0.05", "0.01858"),
    ("0.1", "0.03384"),
    ("0.2", "0.0554"),
    ("0.25", "0.06258"),
    ("0.4", "0.07493"),
)
LARGE = (
    ("0.5", "0", "0.08807"),
    ("0.75", "0.027", "0.11535"),
    ("1", "0.086", "0.1274"),
    ("1.5", "0.135", "0.1337"),
    ("2", "0.14", "0.13415"),
)


def lower(x, places=10):
    n = int((x * 10**places).floor().unique_fmpz())
    assert x > R(n) / (10**places)
    return f"{n // (10**places)}.{n % (10**places):0{places}d}"


def p(r, t):
    # Peak as computed from the closed form and the separate two-piece integral.
    r = R(r)
    h = (1 - (-12 * t).exp()) / (1 - (-r * t).exp())
    s = (r * h / 12).log() / (r - 12)
    assert 0 < s < t
    val = (-12 * s).exp()
    left = (-r * s).exp() * (((r - 12) * s).exp() - 1) / (r - 12)
    right = (-r * (s + t)).exp() * (((r - 12) * t).exp() - ((r - 12) * s).exp()) / (r - 12)
    check = r * (left + right) / (1 - (-r * t).exp())
    assert check.overlaps(val) and abs(check - val) < R("1e-46")
    assert 0 < val < 1
    return val


def envelope(ts, gs):
    t, g = R(ts), R(gs)
    p9, p13, p16 = [p(j, t) for j in (9, 13, 16)]
    a = 3 * p9 / 8 + 35 * p13 / 104 + p16 / 16
    b = (a - 8 * p13 / 104) / 8
    h = 1 - (-6 * t).exp()
    x = 24 * g / h
    y = a * x * x / 6
    disc = 9 - 6 * x + (1 - a) * x * x + b * x**3 / 3
    assert 0 < b < a < R(161) / 208 and x + y < 3 and disc > 0
    root = disc.sqrt()
    assert x + y < 3 - root
    gap = t * min(3 * root, 2 * root + 2 * (1 - R(161) / 208) * x)
    assert gap > 0 and g > h / 16
    return dict(
        tau=ts,
        g=gs,
        G_gt=lower(gap),
        disc_gt=lower(disc),
        peak_gt=[lower(v) for v in [p9, p13, p16]],
        improvement_gt=lower(16 * g / h),
    )


def cooling(ts, ds, gs):
    t, d, g = R(ts), R(ds), R(gs)
    w = 1 - 2 * d * d
    assert 0 < w <= 1
    z0, z1 = 1 - d, 1 + d
    rho, ell = (1 + w) / 2, R(1) / 2 + 3 * w / 8
    tc = 8 / (3 * R(2).sqrt()) * (R(2).sqrt() * d).atanh()
    assert 0 <= tc < t
    v = 6 * (t - tc)
    z = ell + (z1 - ell) * v.exp()
    gate = w * w / 8 * (1 / z0 - 1 / z)
    gap = v - rho / ell * ((z - ell) * z1 / ((z1 - ell) * z)).log()
    # Second expression uses partial fractions after changing to exp(-6 t).
    check = v - rho / ell * (z1 / (ell * (-v).exp() + z1 - ell)).log()
    assert abs(gap - check) < R("1e-46") and gap.overlaps(check)
    assert gate > g and gap > 0 and z > z1
    assert 3 / z + 24 * g / (w * w) < 3 / z0
    ratio = 16 * g / (1 - (-6 * t).exp())
    if ts == "1":
        assert gap > R("2.82") and ratio > 2
    return dict(tau=ts, d=ds, g=gs, G_gt=lower(gap), gate_gt=lower(gate), improvement_gt=lower(ratio))


def angular():
    count = 0
    for n in range(1, 65):
        for m in range(n, 65):
            positive = negative = 0
            for l in range(m - n, n + m + 1, 2):
                h = (n * (n + 2) + m * (m + 2) - l * (l + 2)) // 2
                if h > 0:
                    assert 3 * l <= 3 * n + 3 * m - 6
                    positive += (l + 1) * h
                else:
                    negative -= (l + 1) * h
            assert positive == negative
            assert 6 * (positive + negative) <= 9 * n * m * (n + 1) * (m + 1)
            count += 1
    return count


def radius_checks():
    for i in range(-70, 71):
        z = 1 + F(i, 100)
        w = 1 - 2 * (1 - z) ** 2
        assert 0 < w <= 1
        dz = 3 * w / 4
        rho = (1 + w) / 2
        x = 3 / z
        assert -4 * (1 - z) * dz / (6 * w) == F(1, 2) - rho * x / 6
        assert -3 * dz / z**2 == -w * x**2 / 4
        dz = 6 * (z - F(1, 2) - 3 * w / 8)
        assert -3 * dz / z**2 == -6 * x + (1 + 3 * w / 4) * x * x
    return 141


def run():
    ctx.prec = 192
    # Two actual gauge energies for the counterexample, tau=1.
    prob = lambda r: (1 - (-R(r) / 10).exp()) / (1 - (-R(r)).exp())
    excess = prob(16) - prob(9)
    assert excess > R("0.20")
    return dict(
        precision_bits=ctx.prec,
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        row_excess_gt=lower(excess),
        spin_pairs=angular(),
        exact_weight_checks=radius_checks(),
        envelope=[envelope(*row) for row in SMALL],
        cooling=[cooling(*row) for row in LARGE],
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
