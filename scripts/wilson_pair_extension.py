"""Exact row checks and two-precision scalar checks for WILSON_PAIR_EXTENSION.md."""

import argparse
import ast
import json
from fractions import Fraction as Q
from pathlib import Path
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_pair_extension.json"
B = Q(51, 50)


def source_rows(module, name):
    tree = ast.parse(Path(__file__).with_name("wilson_" + module + ".py").read_text())
    [item] = [
        n.value
        for n in tree.body
        if isinstance(n, ast.Assign) and any(getattr(x, "id", "") == name for x in n.targets)
    ]
    return ast.literal_eval(item)


def barrier():
    # Linear, product and angular coefficients in 1e-9.
    original = {
        "square_J2": (9000, 0, 0),
        "winding_J2_5": (5300, 0, 7900),
        "winding_J2_4": (5300, 0, 10000),
        "winding_J4": (1620, 0, 3150),
        "shifted_J2": (5350, 0, 9900),
        "shifted_J4": (1650, 0, 3170),
        "dilation_J2": (6000, 0, 7400),
        "square_W": (34, 805, 3450),
        "winding_S4": (880, 655, 4900),
        "winding_S6": (0, 253, 310),
    }
    rows = {k: tuple(1000 * x for x in v) for k, v in original.items()}
    for (j, k), (_, linear, c, d) in source_rows("rectangle_paths", "ROWS").items():
        rows[f"planar_{j}{k}"] = (linear, c, d)
    h = Q("1.16")
    assert h / (4 - 2 * h) < Q(".70") and B / (4 - 2 * B) < Q(".53")
    margins = {}
    for key, (linear, c, d) in rows.items():
        assert min(linear, c, d) >= 0
        diff = linear + 2 * c - Q(".35") * d
        assert diff > 0 and (10 * diff).denominator == 1
        margins[key] = int(10 * diff)
    for (j, k), (p0, linear, c, d) in source_rows("bent_paths", "ENDS").items():
        assert min(p0, linear, c, d) >= 0 and 4 * p0 * c >= max(d - 2 * linear, 0) ** 2
        diff = linear + 4 * c - Q(".53") * d
        assert diff > 0 and (10 * diff).denominator == 1
        margins[f"corner_{j}{k}"] = int(10 * diff)
    assert len(margins) == 16
    return margins


def bessel():
    # For i >= 3 the trivial 1/(2i+2) need not itself be <= .09.
    # Subtract a uniform lower bound on the next ratio before using the decreasing bound.
    assert B**2 / 8 < 1
    for i in range(1, 4):
        assert Q(1, 2 * i + 2) - 1 / (2 * i + 4 + B**2 / (2 * i + 6)) < Q(".09")
    assert Q(1, 10) - Q(1, 13) < Q(".09")
    assert Q(".09") * B**2 < Q(".1")
    assert B**2 / 4 < Q(".261")
    assert (2 * Q(".90")) ** 2 - 2 - Q(".261") > 0
    assert 1 / (4 + B**2 / 6) > Q(".239") and 1 / (8 + B**2 / 10) > Q(".123")
    assert Q(".239") - Q(1, 3) + Q(".123") > 0
    assert B**2 * (Q(".239") - Q(1, 2)) > -Q(".28")
    return dict(lower_percent=90, derivative_loss_percent=28)


def ceil12(y):
    return int((y * 10**12).ceil().unique_fmpz())


def local(bits):
    ctx.prec = bits
    a = arb
    b = a(51) / 50
    u = b.bessel_i(2) / b.bessel_i(1)
    v = b.bessel_i(3) / b.bessel_i(1)
    assert u < a(".24462") and v < a(".041")
    w = u**4
    A = 2 * u
    r = 2 * A * w
    h = A * A * w
    g0 = 2 * r + r * r + h
    g1 = 4 * w
    assert g0 < a(".00790") and g1 < a(".01435")
    assert a(".00790") / (1 - a(".00790") ** 2).sqrt() < a(".00792")
    assert a(".01435") / (1 - a(".01435") ** 2).sqrt() < a(".0144")
    e0 = (r + 4 * w * h) / (1 - r)
    e1 = 4 * w * (1 + h) / (1 - r)
    assert e0 < a(".00356") and e1 < a(".0144")
    assert 4 * w / (1 - 16 * w * w).sqrt() < a(".01435")
    cstar_slope = 12 * h + 4 * u**10 * (10 + 36 * v)
    assert cstar_slope < a(".011")
    assert h < a(".00086") and 6 * h < a(".0053")
    assert 648 * 6 * a(".00086") * (1 + a(".00086")) < a("3.5")
    assert v / u**2 < a(".681")
    D = (648 * (2 * h - r * r / (1 - r) - (1 + h).log())).exp()
    assert D * a(".967086") > a("1.67219")
    # All losses here are exponents of x^{-1}.
    assert Q(".9") * 4 > Q(".56") + 2 * Q(".0053")
    assert Q(".9") * 6 > Q("1.12") + 2 * Q(".0053")
    assert Q(".9") * 8 > Q("1.12") + 3 * Q(".0053")
    return dict(
        u=ceil12(u),
        v=ceil12(v),
        h=ceil12(h),
        g0=ceil12(g0),
        g1=ceil12(g1),
        e0=ceil12(e0),
        e1=ceil12(e1),
        cstar_slope=ceil12(cstar_slope),
        vacuum_slope=ceil12(648 * 6 * h * (1 + h)),
        lambda_lower_floor=int((D * a(".967086") * 10**12).floor().unique_fmpz()),
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = dict(margins_e10=barrier(), powers=bessel(), endpoint_e12=local(160))
    assert local(256) == data["endpoint_e12"]
    result = json.dumps(data, indent=2) + "\n"
    if args.write:
        OUT.write_text(result)
    assert OUT.read_text() == result
    print(result, end="")


if __name__ == "__main__":
    main()
