"""Finite checks for WILSON_TWO_LENGTH_FOLD.md. No spectral input is inferred."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from math import ceil

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_two_length_fold.json"


def log2up(x):
    x = F(x)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    k += int(F(2) ** k < x)
    assert F(2) ** (k - 1) < x <= F(2) ** k
    return k


def lengths(P, Q, d):
    assert 1 <= P <= Q**4 and Q >= 8 and 0 < d <= 1
    B = 16
    while True:
        R = P * (1 + log2up(B * Q))
        if B * Q >= 10**60 * R and Q * d * B * B >= 10**60 * P * R:
            break
        B *= 2
    a = ceil(B + 10**8 * R / d)
    A = ceil(32 * Q * B / d)
    w = min(F(1, 16), F(d * B, 64 * P))
    # Test the two extreme choices of the short offset.
    for lam in (w, 2 * w):
        assert (1 - 2 * lam) * d - 2 * lam * F(P, 2 * B) >= d / 2
        assert lam >= F(1, 64 * P * Q * B) and lam <= F(1, 8)
    assert a * P / B + 8 * R < Q * B / 1000
    assert F(Q * B, 32) > 10**6 * R
    assert (a - F(B, 4)) * d / 2 - 8 * R >= 10**6 * R
    # Second comparison assumes that the first pass has achieved h(B/2)<=d/10^8.
    assert A * d / 10**8 + 8 * R < Q * B / 1000
    assert (A - F(B, 4)) * d / 3 - 8 * R > Q * B
    assert 16 * P / (Q * B) <= F(1, 3**100)
    return dict(
        P_ceil_log2=log2up(P),
        Q_ceil_log2=log2up(Q),
        weak_ceil_log2=log2up(d),
        pivot_log2=log2up(B),
        weak_times_pivot_ceil_log2=log2up(B * d),
        short_doubled_ceil_log2=log2up(2 * a),
        long_doubled_ceil_log2=log2up(2 * A),
        budget_ceil_log2=log2up(R),
    )


def seam_test(n):
    # All cochains use addition modulo two. Test every translate and reflection
    # of the two transverse seams. A doubled-wall gauge realizes the difference.
    assert n % 2 == 0
    count = 0
    for bits in range(4):
        for flip in (False, True):
            for k in range(n):
                j = (k - int(flip)) % n
                for i in range(2):
                    q = (bits >> i) & 1
                    parity = lambda x: int(0 < x % n <= j) * q
                    for x in range(n):
                        assert parity(x) ^ parity(x + 1) == q * (int(x == 0) ^ int(x == j))
                        for t in range(2 * n):
                            g = lambda t, x: parity(x) * int(t % (2 * n) >= n)
                            assert g(t, x) ^ g(t + n, x) == parity(x)
                            assert g(t, x) ^ g(t + 1, x) ^ g(t + n, x) ^ g(t + n + 1, x) == 0
                            count += 1
    return count


def slit():
    # Unit disk, z0=-2/3. Check the extremal ratio at the far end of [0,1/3].
    v = F(2, 3)
    t = F(1, 3)
    assert (1 + t * v) / (v + t) == F(11, 9)
    assert 1 - F(9, 11) > F(1, 6)
    # Distance of the continuation disk to the sides of the isolation sector.
    assert 1 - F(3, 4) - F(1, 8) == F(1, 8)
    assert 1 + F(3, 4) - F(1, 8) == F(13, 8)
    assert 13 * 100 < 2**50
    return dict(lower="1/54", value_at_test="11/9", radius="3/4")


def run():
    rows = []
    for k in [16, 64, 128, 256, 512]:
        for j in [1, 2, 4]:
            Q = F(2**k)
            P = Q**j
            for d in [F(1), Q ** (-8), F(1, 2 ** (4 * k + 512))]:
                rows.append(lengths(P, Q, d))
    return dict(
        samples=rows,
        seams=sum(seam_test(n) for n in [4, 6, 8, 10, 16]),
        slit=slit(),
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    data = run()
    s = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if parser.parse_args().write:
        OUT.write_text(s)
    print(s, end="")
