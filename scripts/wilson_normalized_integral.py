"""Normalized SU(2) chain controls for WILSON_NORMALIZED_INTEGRAL.

The toy chains keep every link integrated and freeze only the radial
multipliers. These checks test the sign and size of the normalizer effect.
They do not evaluate an interacting, four-dimensional Wilson integral.
"""

from flint import arb as A, ctx
from pathlib import Path
import json
import argparse

if not __debug__:
    raise RuntimeError("Run with assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_normalized_integral.json"


def coeffs(x, D):
    # I_{d+1}(x)/I_d(x), enclosed by a backwards continued fraction.
    # Keep endpoints separately while the initial interval is wide.
    hi_index = D + int(x.upper().ceil().unique_fmpz()) + 128
    lo = A(0)
    hi = (x / (2 * (hi_index + 1))).upper()
    ratio = [None] * D
    for d in range(hi_index - 1, 0, -1):
        lo, hi = (x / (2 * (d + 1) + x * hi)).lower(), (x / (2 * (d + 1) + x * lo)).upper()
        if d < D:
            assert 0 < lo and hi < 1
            ratio[d] = lo.union(hi)
    out = [A(0), A(1)]
    for d in range(1, D):
        out.append(out[-1] * ratio[d])
    assert (out[2] - x.bessel_i(2) / x.bessel_i(1)).contains(0)
    return out


def cut(x, mul=10**10):
    i = int((x * mul).floor().unique_fmpz())
    assert i <= x * mul < i + 1
    return [i, i + 1]


def record(b, J, den, kappa, cache):
    dmax = max(128, 2 * b)

    def modes(m):
        x = m * b
        key = x.str(ctx.prec // 4)
        if key not in cache:
            cache[key] = (x, coeffs(x, dmax))
        center, values = cache[key]
        assert center.contains(x)
        return values

    def partition(masses):
        cols = [modes(m) for m in masses]
        z = A(0)
        for d in range(1, dmax + 1):
            v = A(d * d)
            for col in cols:
                v *= col[d]
            z += v
        # Use only the first factor at b to bound the remaining terms.
        r = A(b) * (dmax + 1) / (2 * dmax**2)
        assert 0 < r < 1
        tail = dmax**2 * cols[0][dmax] * r / (1 - r)
        assert tail < A(2) ** (-85)
        return z + A(0).union(tail)

    c = A(1) / den
    m = [A(1)]
    for h in range(J):
        t = (A(4) / (5 * 4**h)).cos() ** 2
        m.append(kappa * t / (c + (1 - c) * t * t).sqrt())
    p = [A(1)] + [kappa] * J
    z0 = partition(p)
    z = partition(m)
    delta = (z0 / z).log()
    leading = A(3) / 2 * (sum(1 / t for t in m) / sum(1 / t for t in p)).log()
    assert delta > 0 and leading > 0
    if J == 1:

        def direct(a):
            return (
                (a * b / 2)
                * (b / 2)
                * 2
                / ((1 + a) * b)
                * ((1 + a) * b).bessel_i(1)
                / (b * A(1)).bessel_i(1)
                / (a * b).bessel_i(1)
            )

        for col, total in [(m, z), (p, z0)]:
            residual = total - direct(col[1])
            assert residual.contains(0) and abs(residual) < A(2) ** (-65)
    assert abs(b * (delta - leading)) < 1
    return dict(
        b=b,
        J=J,
        inverse_c=den,
        exact_e10=cut(delta),
        stationary_e10=cut(leading),
        scaled_error_e10=cut(b * (delta - leading)),
    )


def run(bits):
    ctx.prec = bits
    rows = []
    for b in [16, 64, 256, 1024]:
        cache = {}
        for J in [1, 3, 6, 12]:
            for den in [1, 401]:
                rows.append(record(b, J, den, A(12), cache))
    return dict(kappa=12, temperature_cases=4, controls=rows)


def main():
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    opt = par.parse_args()
    a = run(160)
    print("160 bits", len(a["controls"]), flush=True)
    assert a == run(256)
    doc = json.dumps(a, indent=2) + "\n"
    if opt.write:
        OUT.write_text(doc)
    assert OUT.read_text() == doc
    print(a["controls"][0], a["controls"][-1], flush=True)


if __name__ == "__main__":
    main()
