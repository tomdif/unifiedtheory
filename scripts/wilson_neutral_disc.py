"""Arb checks for WILSON_NEUTRAL_DISC.md. No input spectrum is assumed."""

import argparse
import json
from pathlib import Path
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_neutral_disc.json"
K = 224


def upper(x):
    return int(x.upper().floor().unique_fmpz()) + 1


def lower(x):
    return int(x.lower().floor().unique_fmpz())


def first_moment():
    r, t = A(19) / 4, A(5)
    a = t / r
    delta = A(46) / 10**5
    y = (A(3) / 4) ** (r - 1)
    v = (1 + 3 * y) / 4
    p = (t - 1) / (r - 1)
    assert p > a > 1 and p * y ** (p - 1) < a * v ** (a - 1)
    assert 1 + 3 * y**p - 4 * v**a > delta
    # In the remaining range S in (3*y,2.55], there are three equal
    # large terms X and one smaller term 3-3X at the constrained minimum.
    start, end = A(3) / 4, A(967) / 1000
    assert 3 * end**r > A("2.55")
    cells = 2048
    h = (end - start) / cells / 2
    lo = A(1)
    for j in range(cells):
        x = start + (2 * j + 1) * h
        z = 3 - 3 * x
        s = 3 * x**r + z**r
        f = 1 + 3 * x**5 + z**5 - 4 * ((1 + s) / 4) ** a
        d = 15 * (x**4 - z**4 - ((1 + s) / 4) ** (a - 1) * (x ** (r - 1) - z ** (r - 1)))
        # Uniform |f''| <= 2000 over all cells, proved below.
        m = f - h * abs(d) - 1000 * h * h
        assert m > delta
        lo = min(lo, m.lower())
    assert 240 + 4 * a * (a - 1) * 4 * (3 * r / 4) ** 2 + a * 12 * r * (r - 1) < 2000
    assert A(".45") / (1 - y) < A(".7")
    for z in [A(".12"), A(".7")]:
        assert 1 - z**r - (1 - z) ** r > A(".45")
    return dict(
        cells=cells,
        small_range_1e9=lower((1 + 3 * y**p - 4 * v**a) * 10**9),
        three_equal_1e9=lower(lo * 10**9),
    )


def solve(bits, *, integer_disc=False):
    ctx.prec = bits
    xi = A(1) / (2**K - 1)
    M = 8 * (1 + xi)
    e = 4 * xi**2
    assert 0 < e < A("1e-125")

    def defect(t):
        d = 1 / (2 * t - 1)
        V = M ** (1 - d) * xi**d
        if integer_disc:
            V *= A(1001) / 1000
        B = 4 ** (t - 1) * (1 + xi) ** t
        # c_1 >= 1/4 - sum_{i>=2} c_i. First c_2 <= V, then c_2 <= V^2/c_1.
        c = A(1) / 4 - B * V.sqrt()
        assert c > 0
        c = A(1) / 4 - B * V / c.sqrt()
        assert c > A(".249")
        return 4 * B * V / A(".249").sqrt() + 2 * t * e

    init = first_moment()
    loss = defect(A(5))
    assert loss < A(42) / 10**5
    init["error_1e9"] = upper(loss * 10**9)
    R = A(".12")
    rows = []
    for name, u, h, m in [
        ("A", "3.5", "4", "0.008"),
        ("B", "2.8", "3.1", "0.00008"),
        ("C", "2.5", "2.7", "0.000004"),
        ("D", "2.4", "2.55", "0.0000012"),
        ("E", "2.375", "2.5", "0.00000085"),
    ]:
        r, t, target = A(u), A(h), A(m)
        assert 2 < r < t < 2 * r
        a = t / r
        g = (1 - (1 - R) ** r) / R
        w = a * (a - 1) * g**2 / 24 - a * R ** (r - 2)
        f = defect(t)
        assert 0 < f < w * target**2
        rows.append(
            dict(
                step=name,
                r=u,
                t=h,
                tail=m,
                coefficient_1e8=lower(w * 10**8),
                error_1e20=upper(f * 10**20),
            )
        )
        R = target
    assert 1 - 2 * R - e > (1 + e) * R
    assert 7 * R + 8 * e < A("0.000006") and 8 * M - 1 < 64

    # n = ceil(.91 L), n/L <= .911 for L>=1000
    b = A(1000) / 911
    assert A("0.000006") ** A(".82") * A(64) ** A(".18") < A(".000111")
    prev = A(".000111")
    for step in (".00035", ".00122", ".00495"):
        z = A(step)
        assert b * z.log1p() - (z**b).log1p() > 2 * prev.log1p()
        prev = z
    assert (1 + prev) ** (-2) > A(".99")
    assert A(".785") / A(".911") > A(".86") and prev < (-A(1)).exp()
    return dict(
        impurity_power=K,
        initial=init,
        rows=rows,
        cube_upper_1e9=upper((7 * R + 8 * e) * 10**9),
        enlarged_purity_lower_1e8=lower((1 + prev) ** (-2) * 10**8),
        rate_hundredths=86,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    v = solve(192)
    assert v == solve(320)
    line = json.dumps(v, sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(line)
    else:
        assert OUT.read_text() == line
    print(line, end="")
