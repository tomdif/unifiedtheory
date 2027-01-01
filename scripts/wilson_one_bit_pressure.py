"""Calculations for WILSON_ONE_BIT_PRESSURE. Float tests are diagnostics only."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import argparse
import json
import numpy as np
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_one_bit_pressure.json"


def verify(bits):
    ctx.prec = bits
    pi = A.pi()
    assert pi < A(22) / 7
    assert Q(22, 7) < Q(2036, 1000) ** 2 - 1
    assert 16 * Q(1, 100) * Q(99, 100) ** 2 > Q(17, 1000) * Q(3036, 1000) ** 2
    assert Q(4, 3) / 9 > Q(17, 1000)
    assert Q(17, 1000) * Q(9, 10) ** 2 > Q(137, 10000)
    assert Q(1, 4 * 2500) == Q(1, 100) * Q(1, 100)
    assert Q(1, 99) < Q(102, 10000)
    # Use D_heavy <= C * s/(10000*C) <= 1/10000.
    assert Q(1, 10000) == Q(1, 100) ** 2
    calibrations = []
    for rate, n in [(A(".0267"), 100), (A(".0102"), 260)]:
        x = (-2 * rate * n).exp()
        test = 2 * x * (54 * x).exp()
        assert 2 * n >= 200 and test < A(".0137")
        calibrations.append(int((test * 10**9).ceil().unique_fmpz()))

    def floor(x):
        return int((x * 10**9).floor().unique_fmpz())

    lo = 16 * A(".01") * A(".99") ** 2 / (1 + (1 + pi).sqrt()) ** 2
    return dict(
        lower_e9=floor(lo),
        truncated_lower_e9=floor(lo * A(".81")),
        above_third_e9=floor((A(4) / 3) / (1 + pi.sqrt()) ** 2),
        cap_e9=floor(A(1) / 99),
        fixed_upper_e9=calibrations,
    )


def gaussian_sign_average(e, centered):
    r = np.sqrt(np.sum(e**2, axis=1))
    z = r < 1.0e-14
    unit = e / np.where(z, 1, r)[:, None]
    a = unit @ unit.T
    a[np.abs(a) > 1 - 1.0e-13] = np.sign(a[np.abs(a) > 1 - 1.0e-13])
    a = (2 / np.pi) * np.arcsin(a)
    a[np.ix_(z, z)] = 1
    return (a * centered).sum()


def diagnostic():
    # Dense symmetric positive kernels. Use the exact sign formula in
    # floating point instead of sampling Gaussian directions.
    rng = np.random.default_rng(726004)
    total = signs = calls = 0
    for m in range(2, 10):
        eps = np.array(list(product((-1.0, 1.0), repeat=m - 1)))
        eps = np.column_stack((np.ones(eps.shape[0]), eps))
        for rep in range(20):
            b = rng.gamma(0.6, 1, (m, m))
            t = b @ b.T
            if rep % 3 == 0:
                t = t + 10 * np.trace(t) * np.eye(m)
            h = np.linalg.matrix_power(t / np.linalg.norm(t), 2 + 2 * (rep % 2))
            h = h / np.linalg.norm(h)
            a, u = np.linalg.eigh(h)
            a = a[::-1].copy()
            u = u[:, ::-1].copy()
            if u[0, 0] < 0:
                u[:, 0] *= -1
            s = a[0]
            D = max(0, 1 - s**2)
            C = np.trace(h)
            p = h**2
            mu = p.sum(axis=1)
            cov = p - np.outer(mu, mu)
            f = np.where(u[:, 0] ** 2 >= mu, 1.0, -1.0)
            g0 = max(0, f @ cov @ f)
            peak = max(0.0, np.max(((eps @ cov) * eps).sum(axis=1)))
            assert peak * C**2 + 1.0e-7 >= 16 * D * (1 - D) ** 2 / (1 + np.sqrt(1 + np.pi)) ** 2
            if s**2 >= 0.5:
                assert peak <= 2 * s * np.sqrt(D) + 1.0e-7
            assert abs(C**2 - (np.trace(h) ** 2 / np.trace(h @ h))) < 1.0e-11
            for k in range(1, m):
                e = u[:, 1 : k + 1] * a[1 : k + 1]
                g = max(0, gaussian_sign_average(e, cov))
                assert g <= peak + 1.0e-7
                Qh = np.sum(a[k + 1 :] ** 2)
                B = np.sum(a[1 : k + 1])
                assert 4 * k * Qh <= np.sum(a[1:]) ** 2 + 1.0e-10
                rhs = np.sqrt(g0) + np.sqrt(np.pi * s * B * g)
                assert 2 * s * (np.sqrt(D) - np.sqrt(Qh)) <= rhs + 3.0e-7
                calls += 1
            total += 1
            signs += len(eps)
    return total, signs, calls


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    report = verify(160)
    assert report == verify(256)
    body = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text() == body
    print(body, end="")
    if args.test:
        print("Float diagnostics (matrices, sign choices, ranks):", diagnostic())


if __name__ == "__main__":
    main()
