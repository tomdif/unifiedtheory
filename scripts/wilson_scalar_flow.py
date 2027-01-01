"""Outward-rounded finite-box implications for WILSON_SCALAR_FLOW.md.

All scalar spectral hypotheses are inputs. No spectral gap is sampled or
assumed as an observed fact. Run with python-flint and assertions enabled.
"""

import argparse
import json
from pathlib import Path
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def directed(x, digits, upper=False):
    scale = 10**digits
    raw = (scale * x).ceil() if upper else (scale * x).floor()
    n = int(raw.unique_fmpz())
    assert n >= 0
    return f"{n//scale}.{n%scale:0{digits}d}"


def h2(x):
    v = (-x).exp()
    return 2 * (1 + v).log() - (1 + v * v).log()


def test_box(n, c):
    assert n >= 500
    b = A("2.30")
    r, d, k, y = A("0.20"), A("0.004"), 9, 4
    ell = c * (A(n).log() / (n - 1)) ** 2
    Q = r * b
    lam = ell * b
    delta = d * b
    assert Q > lam + delta
    mu = (1 + (Q - lam - delta) / (3 * b)).acosh()
    H = (n - 1) * mu - k * y
    assert H > 0
    root = (lam / Q).sqrt()
    v = y * root
    denominator = (1 + lam / Q) * (H * root).cosh() * (v.sinh() / v) ** k
    vol = (4 * n) ** 3
    # Units of the two squared gradients include b^2. Conditional seam
    # variance integrated in the common parameter is at most 3*b*vol.
    arc = 2 * Q / (Q - lam) / delta / (y**k)
    B = vol * (3 * b + 42 * b * b * arc) / denominator
    assert 0 < B < 1
    x_str = directed(-B.log() - A("0.002"), 2)
    x = A(x_str)
    assert x >= 11 and -2 * (1 - B).log() < h2(x)
    # A less stringent x=11 also accommodates some low-mode weight.
    allowance = 4 * (1 - (-h2(A(11)) / 2).exp() - B)
    assert allowance > 0
    ratio = 16 * ((6 * A(n).log() / (n - 1)).cosh() - 1) / ell
    return dict(
        half_clock=n,
        coefficient=c,
        time=2 * n,
        spatial=4 * n,
        required_scalar_lambda_upper=directed(lam, 13, True),
        angle_squared_upper=directed(B, 43, True),
        negative_log_B_lower=directed(-B.log(), 6),
        x=x_str,
        rate_lower=directed((x - A("3.01")) / (2 * n) - A("1e-30"), 11),
        extra_integrated_low_weight_allowed=directed(allowance, 11),
        wave42_lambda_ratio_lower=directed(ratio, 6),
    )


def check_gaussian():
    # A massive Gaussian chain with Hessian m^2 + 2 - S - S*, J=2.
    # These are comparisons with the exact energy, never a Wilson input.
    rows = []
    for j in [1, 2, 3, 5, 7, 9]:
        m = A(1) / 10**j
        lam = m * m
        exact = (1 + lam / 2).acosh()
        Q = (24 * lam).sqrt()
        limit = (lam / Q).sqrt() * (1 + (Q - lam) / 2).acosh()
        assert 0 < limit < exact
        rows.append(dict(power=j, bound_over_exact_lower=directed(limit / exact, 11)))
    return rows


def contour_examples():
    # Real and complex conic finite tests for the tilted off-diagonal
    # estimate, independent of any spin model.
    count = 0
    for i in [-99, -36, -11, 4, 43, 77, 97]:
        theta = A.pi() * i / 200
        u, v = theta.cos(), theta.sin()
        for j in [1, 13, 67, 128, 311]:
            x = A(j) / 100
            a = u * ((u * x).cosh() - (v * x).cos())
            b = -v * (u * x).sinh() + u * (v * x).sin()
            assert a * a + b * b < (u * (x.cosh() - 1)) ** 2
            count += 1
    return count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bits", type=int, default=192)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    ctx.prec = args.bits
    rows = [
        test_box(n, c)
        for n, c in [
            (512, 96),
            (1024, 64),
            (2048, 52),
            (4096, 44),
            (8192, 40),
            (16384, 38),
            (32768, 35),
            (65536, 34),
            (8192, 288),
        ]
    ]
    record = dict(
        inputs="Conditional scalar bounds at b=2.30, time 2L and spatial sides 4L.",
        boxes=rows,
        gaussian_checks=check_gaussian(),
        tilted_phase_tests=contour_examples(),
    )
    out = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.check:
        path = Path(__file__).resolve().parents[1] / "data/wilson_scalar_flow.json"
        assert out == path.read_text()
        print(f"Matched all scalar certificates at {args.bits} bits.")
    else:
        print(out, end="")


if __name__ == "__main__":
    main()
