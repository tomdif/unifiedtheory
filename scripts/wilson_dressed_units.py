"""Unit and outward-rounding checks for the comparison with MH1F."""

from flint import arb, ctx
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Use python without -O")


def check(bits):
    ctx.prec = bits
    x = arb(51) / 50
    u = x.bessel_i(2) / x.bessel_i(1)
    d = arb("1.729105")
    g = arb(".967086")
    t = arb("1.080704")
    L = arb("1.67219")
    data = json.loads(
        (Path(__file__).resolve().parents[1] / "data/wilson_square_products.json").read_text()
    )
    box = data["boxes"]["6"]
    assert arb(box["denom_low"]) / 10**10 > g
    assert arb(box["vacuum_low"]) / 10**10 > d
    assert arb(box["lambda_ratio_low"]) / 10**10 > L
    assert arb(1) + arb(box["excess"]) / 10**10 < t
    assert 4 * u**4 < arb(".0144")
    for k, y in [(18, "1.3367"), (24, "1.2268"), (32, "1.0942")]:
        assert d / arb("1.0144") ** k > arb(y) > t
    a = arb(".420126")
    b = arb(".063492")
    assert (a * b).sqrt() < arb(".163324")
    assert 864 * u**6 * t * arb(".163324") < arb(".032674")
    for cost, y, r in [
        (".032674", ".033787", ".056497"),
        (".035252", ".036452", ".060955"),
        (".067926", ".070238", ".117451"),
        (".038932", ".040258", ".067318"),
    ]:
        assert arb(cost) / g < arb(y)
        assert L * arb(cost) / g < arb(r)
    assert arb(".067926") / g * L > arb(".094164")
    assert arb(".067926") > arb(".069325") * g / L


if __name__ == "__main__":
    for bits in (160, 256):
        check(bits)
    print("Passed at 160 and 256 bits.")
