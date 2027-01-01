"""Scalar checks for the infinite-volume Wilson transfer argument."""

import argparse
import json
from pathlib import Path

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_infinite_transfer.json"


def run(bits):
    ctx.prec = bits

    def lower(x):
        return int((x * 10**9).lower().floor().unique_fmpz())

    def upper(x):
        return -lower(-x)

    b = arb(51) / 50
    variance = 3 / ((4 + 6 * b) * (3 + 12 * b))
    cost = 6**10
    assert cost < variance * arb(22).exp()
    # Test the orientation-averaged comparison, the conditional
    # longitudinal variance and the harmonic estimate at fixed inputs.
    rows = []

    def z(x):
        return 2 * x.bessel_i(1) / x

    for n in [50, 51, 100, 250, 500, 3200, 25600]:
        scale = arb(n) / 50
        rate = (-5 * scale).exp() * z(6 * scale) / z(scale)
        assert rate**2 * 6**3 > 1
        h = 6 * scale
        u = h.bessel_i(2) / h.bessel_i(1)
        longitudinal = 1 - 3 * u / h - u**2
        assert longitudinal > 3 / ((4 + h) * (3 + 2 * h))
        assert u / h > 1 / (4 + h)
        weights = [scale.bessel_i(k + 1) / scale.bessel_i(1) for k in range(67)]
        shifts = [
            ((weights[k - 1] ** 2 if k > 0 else 0) + weights[k + 1] ** 2) / weights[k]
            for k in range(66)
        ]
        assert all(v < 6 for v in shifts)
        rows.append(
            [
                n * 20000000,
                lower(rate),
                lower(longitudinal),
                max(upper(v) for v in shifts),
            ]
        )
    return dict(
        variance_lower_e9=lower(variance),
        inverse_moment=cost,
        energy_upper_e9=upper((cost / variance).log()),
        samples_e9=rows,
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    a = run(160)
    assert a == run(256)
    body = json.dumps(a, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    assert body == OUT.read_text()
    print(body, end="")


if __name__ == "__main__":
    main()
