"""Scalar budgets for WILSON_INTEGER_DISC.md. No physical trace is computed."""

import argparse
import json
from pathlib import Path
from flint import arb as A, ctx
import wilson_neutral_disc as limits

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_integer_disc.json"
L = 1 << 1024


def dyadic(k):
    return A(2) ** k


def interpolation(D, log_delta, j, ell, M, norm):
    delta = dyadic(log_delta)
    freq = 2**j
    alpha = 2**ell
    R = 2 ** (j + 6)
    K = M * freq
    l1 = (2 * K + 1) * (2 * R + 1)
    assert l1 < 2**norm
    pi = A.pi()
    log2 = A(2).log()
    assert A(D) < M and A(D) >= (192 if j == 320 else 24) * log2
    assert 4 * (M + 1 + pi) * 2 / delta < dyadic(104)
    v = pi**2 * freq / 2 + alpha
    horiz = pi * freq * delta / 2 - alpha
    vert = A(alpha) / 2 * (A(M - D) / 3).cosh() - v
    assert horiz > dyadic(214) and vert > dyadic(214)
    reach = A(R + 1) / L
    assert reach < A(-M).exp() / 16
    # Sum the residue and real interpolation errors in log space.
    assert 104 * log2 + A(5).log() - dyadic(214) < -dyadic(211)
    assert A(2 * K + 1).log() + v - 2 * R < -dyadic(211)
    assert dyadic(211) - log2 > dyadic(210)
    if j == 760:
        assert reach <= dyadic(-257)
        assert alpha * dyadic(-516) / 18 > dyadic(205)
        assert dyadic(-263) + 2 * dyadic(-258) + reach < dyadic(-253)
    return dict(
        h_log2=-j,
        alpha_log2=ell,
        nodes_log2_upper=l1.bit_length(),
        horizontal_saving_log2_floor=limits.lower(horiz.log() / log2),
        vertical_saving_log2_floor=limits.lower(vert.log() / log2),
    )


def solve(bits):
    ctx.prec = bits
    log2 = A(2).log()
    assert limits.K == 224
    xi = A(1) / (2**224 - 1)
    sigma = dyadic(-454)
    assert sigma * (1 + xi**2 / 2) * dyadic(229) + 8 * dyadic(-228) < dyadic(-221)
    # Subtract the unit term before evaluating at working precision.
    assert xi**2 / 2 + (dyadic(-474) + 8 * dyadic(-506)) / sigma < dyadic(-19)
    rows = [interpolation(134, -90, 320, 216, 384, 660), interpolation(17, -24, 760, 726, 128, 1540)]
    p = A(1) / 2 + dyadic(-22)
    T = 2**34
    eta = dyadic(-20)
    m, n, Y = 2**156, 2**20, 2**135
    dstar = (1 - p) / (5 - p)
    d = dstar * n / (n + 1 - dstar)
    assert d > A(".1")
    assert (5 - p) * (1 + A(1) / n) / d / Y**2 < dyadic(-263)
    for a, c, N, loge, logmax in [
        (T * eta - 1, T * (1 - eta), m, 90, 192),
        (p - A(1) / 2, 5 - p, n, 24, 24),
    ]:
        assert 1 + (c * (N + 1) / a).sqrt() < dyadic(loge)
        assert a + c * (N + 1) + 1 < dyadic(logmax)
    loss = dyadic(-22) + A(1) / n + eta + A(1) / m + A(4) * Y / m
    assert loss < 5 * dyadic(-20)
    assert 454 * log2 < 320
    assert dyadic(205) - 320 * dyadic(192) > 100 * log2
    assert dyadic(210) - 320 * T > 1600 * log2
    extra = 1601 * log2 / (2 * T) + 5 * dyadic(-20) * 227 * log2 + dyadic(-19).log1p() / 2
    assert extra < A(".0008") < A(1001).log() - A(1000).log()
    assert A(8) / L <= A("2.49") * 2 * xi**2
    return dict(
        L_log2_min=L.bit_length() - 1,
        interpolation=rows,
        loss_1e12_upper=limits.upper(loss * 10**12),
        extra_1e12_upper=limits.upper(extra * 10**12),
        comparisons=limits.solve(bits, integer_disc=True),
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
