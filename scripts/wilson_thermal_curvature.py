"""Small curvature checks. No four-dimensional Wilson curvature bound is assumed.

The four-level counterexample and the normalization use Arb. The Bessel and
analytic controls are numerical diagnostics. Use --write to save their record.
"""

import os

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from pathlib import Path
import argparse
import json
import itertools
import numpy as np
from scipy.special import ive
import mpmath as mp
from flint import arb, ctx


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_thermal_curvature.json"


def control(beta):
    # (log(1-exp(-R)))'' for the product of two binary transfers.
    def one(s):
        z = (-arb(s) / beta).exp()
        p = z / (1 + z)
        return ((1 + z).log(), p * s / beta**2, p * (1 - p) * s**2 / beta**4 - 2 * p * s / beta**3)

    t = [one(s) for s in (1, 32, 2, 64)]
    x, y, z = [2 * (r[0] + r[1]) - r[2] - r[3] for r in zip(*t)]
    return (z - y * y / (1 - (-x).exp())) / (x.exp() - 1)


def normalization():
    # Truncate on a cube in the spatial frequency lattice. A shell of maximum
    # norm j has 24*j*j+2 entries and Euclidean norm at least j.
    count = {}
    for m in itertools.product(range(-10, 11), repeat=3):
        k = sum(i * i for i in m)
        if k:
            count[k] = count.get(k, 0) + 1

    def loga(l):
        pi = arb.pi()
        q = (-2 * pi * l).exp()
        h = -arb(9) / 2 * (2 * l).log() - pi.log() / 2
        for k, n in count.items():
            h -= 6 * n * (1 - (-2 * pi * l * arb(k).sqrt()).exp()).log()
        bound = 6 * 26 * 11**2 * q**11 / (1 - q) / (1 - q * arb(12) ** 2 / 11**2)
        return h, bound

    x, dx = loga(arb(1) / 2)
    y, dy = loga(arb(1))
    lo, hi = 2 * x - y - dy, 2 * (x + dx) - y
    assert lo > arb("8.376586965") and hi < arb("8.376586969")
    return "8.376586965 < C0 < 8.376586969"


def arb_part(bits):
    ctx.prec = bits
    low, high = control(arb(1)), control(arb(8))
    assert low < 0 and high > 0
    return dict(
        normalization=normalization(), examples=[float(format(float(r), ".11g")) for r in (low, high)]
    )


def finite_spectrum():
    # Truncated SU(2) convolution multipliers. Degeneracies 1 and dimension squared.
    # This finite diagnostic is not a Wilson model in four dimensions.
    v = np.arange(1, 256)
    B = np.exp(np.linspace(np.log(0.5), np.log(256.0), 4097))
    w = ive(v, B[:, None]) / ive(1, B)[:, None]
    rows = []
    for k, d in itertools.product((2, 4, 16, 128), (0, 2)):
        u = w**k
        c = v.astype(float) ** d
        c[0] = 0
        t = u @ c
        q = np.square(u) @ c
        y = (2 * t + t * t - q) / (1 + t) ** 2
        keep = (y >= 1e-5) & (y <= 1 - 1e-8)
        h = B[keep]

        def direction(f):
            grad = np.diff(f) / np.diff(h)
            return (np.diff(grad) * 2 / (h[2:] - h[:-2])) * h[1:-1] ** 2

        p = direction(np.log(y[keep]))
        f = direction(-np.log1p(-y[keep]))
        assert max(p) < 0 < max(f)
        rows.append(
            dict(
                power=k,
                dimension_exponent=d,
                count=int(len(p)),
                log_deficit_increases=int((p > 0).sum()),
                cost_increases=int((f > 0).sum()),
            )
        )
    return rows


def smooth_control():
    mp.mp.dps = 61
    # Two scalar profiles with the same derivatives at large positive argument
    # to every algebraic order, and different behavior on the left.
    a = mp.mpf(2) / 3
    C0 = mp.mpf("8.376586967")

    def R(x, lift):
        b = mp.log1p(mp.exp(x))
        return mp.log1p(b) / a + mp.log1p(mp.log1p(b)) + C0 * (1 - mp.exp(-b)) + lift * mp.exp(-b)

    def Y(x, lift, weight):
        r = R(x, lift)
        return mp.exp(a * (r - C0)) / (1 + a * r) ** a + weight * mp.log(-mp.expm1(-r))

    out = []
    for lift, weight in itertools.product((0, 1), (0, 2)):
        y = lambda x: Y(x, lift, weight)

        def second(x):
            x = mp.mpf(x)
            r = R(x, lift)
            r1 = mp.diff(lambda t: R(t, lift), x)
            r2 = mp.diff(lambda t: R(t, lift), x, 2)
            u = a - a * a / (1 + a * r)
            v = a**3 / (1 + a * r) ** 2
            f = mp.exp(a * (r - C0)) / (1 + a * r) ** a
            value = f * (u * r2 + (u * u + v) * r1 * r1)
            return value + weight * (r2 - r1 * r1 / (-mp.expm1(-r))) / mp.expm1(r)

        for t in (-15, -3, 0, 8, 85):
            assert abs(second(t) - mp.diff(y, t, 2)) < mp.mpf("1e-45")
        B, X, Z = mp.mpf(-20), mp.mpf(10), mp.mpf(20)
        rhs = (y(Z) - y(X)) / (Z - X) - (y(X) - y(B)) / (X - B)
        # Gauss-Legendre quadrature of the two linear pieces of the tent.
        g, h = np.polynomial.legendre.leggauss(36)
        lhs = mp.mpf(0)
        for i, j in zip([-20, -8, -4, 0, 4, 10], [-8, -4, 0, 4, 10, 20]):
            for x, t in zip(g, h):
                q = mp.mpf((j + i + (j - i) * x) / 2)
                l = (q - B) / (X - B) if q < X else (Z - q) / (Z - X)
                lhs += float(t) * (j - i) / 2 * l * second(q)
        assert abs(lhs - rhs) < mp.mpf("2e-13")
        grid = list(map(mp.mpf, [-20, -12, -5, -1, 0, 1, 5, 10, 20]))
        slopes = [(y(r) - y(l)) / (r - l) for l, r in zip(grid, grid[1:])]
        cost = sum(max(0, z - w) for w, z in zip(slopes, slopes[1:]))
        assert slopes[-1] - min(slopes) <= cost + mp.mpf("1e-45")
        out.append(
            dict(
                lift=lift,
                weight=weight,
                curvature_integral=mp.nstr(rhs, 13),
                grid_cost=mp.nstr(cost, 13),
            )
        )
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    x = arb_part(192)
    assert x == arb_part(320)
    result = dict(
        scope="Finite and scalar checks only",
        arb=x,
        spectral=finite_spectrum(),
        profiles=smooth_control(),
    )
    if args.write:
        OUT.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    else:
        assert result == json.loads(OUT.read_text())
    print("Passed 192/320-bit controls, 8 truncated spectra and 4 analytic profiles")


if __name__ == "__main__":
    main()
