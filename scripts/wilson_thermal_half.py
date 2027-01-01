"""Numerical cross-checks of the pressure coefficient in WILSON_THERMAL_HALF.md.

This is a binary64 diagnostic. It is independent of the analytic error estimates.
Use --sizes 6 8 12 16 24 for a moderate-memory run.
"""

from __future__ import annotations
import argparse
from itertools import combinations
import numpy as np


def det3(a):
    return (
        a[0][0] * (a[1][1] * a[2][2] - a[2][1] * a[1][2])
        - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[2][0] * a[1][1])
    )


def fourth(c):
    """E[-S4] per face for covariance c of signed boundary entries per color."""

    def w(i, j, k, l):
        return 9 * c[i, j] * c[k, l] + 3 * (c[i, k] * c[j, l] + c[i, l] * c[j, k])

    v = sum(w(i, i, i, i) / 24 for i in range(4))
    for i, j in combinations(range(4), 2):
        v += w(i, i, j, j) / 4
        v += sum(w(i, j, k, k) / (6 if k in (i, j) else 2) for k in range(4))
    return v + w(0, 1, 2, 3) - w(0, 2, 1, 3) + w(0, 3, 1, 2)


def symbols(shape, cutoff=1.0e-12):
    p = [
        2 * np.pi * np.fft.fftfreq(n).reshape((1,) * i + (n,) + (1,) * (3 - i))
        for i, n in enumerate(shape)
    ]
    d = [np.expm1(1j * x) for x in p]
    lam = sum(abs(x) ** 2 for x in d)
    keep = sum((abs(x) >= cutoff).astype(int) for x in p) > 0
    il = np.divide(1.0, lam, out=np.zeros_like(lam), where=keep)
    return p, d, il


def check_flat(shape, cutoff):
    """Evaluate the coefficient two ways, including a band with several omitted modes."""
    p, d, il = symbols(shape, cutoff)
    k = np.count_nonzero(il == 0)
    phase = np.broadcast_to(d[0] + 1, shape)[il != 0]
    d0 = np.stack(np.broadcast_arrays(*d), axis=-1)[il != 0]
    il = il[il != 0, None, None]
    theta2 = 2 * phase.real * il[:, 0, 0] - (2 * phase.imag * il[:, 0, 0]) ** 2
    expected = -4 * theta2
    identity = np.eye(4)

    def outer(u, v):
        return u[:, :, None] * v[:, None, :].conj()

    proj = identity - il * outer(d0, d0)
    got = np.full(len(phase), -1.0 / 3)
    for h in (2j, -2j):
        d1 = np.zeros_like(d0)
        d2 = np.zeros_like(d0)
        d1[:, 0] = h * phase
        d2[:, 0] = h * h / 2 * phase
        ell = il[:, 0, 0]
        m = d0[:, 0].conj() * (phase + 1) * h / 2 * ell
        n = h * h / 12 * abs(d0[:, 0]) ** 2 * ell
        got += (n - m * m / 2).real
        r1 = np.diag([h / 2, 0, 0, 0])
        r2 = np.diag([h * h / 6, 0, 0, 0])

        def twist(x):
            return (np.trace(x, axis1=-2, axis2=-1)[:, None, None] * identity - x) * il

        a = twist(outer(d1, d0) + outer(d0, d1))
        b = twist(outer(d2, d0) + outer(d0, d2) + outer(d1, d1))
        a1 = proj @ (a + r1.conj() @ proj + proj @ r1) @ proj
        a2 = (
            proj
            @ (b + r1.conj() @ a + a @ r1 + r1.conj() @ proj @ r1 + r2.conj() @ proj + proj @ r2)
            @ proj
        )
        got -= np.trace(a2 - a1 @ a1 / 2, axis1=-2, axis2=-1).real / 2
    err = np.max(abs(got - expected))
    assert err < 2.0e-10, (got, expected, err)
    print(
        "flat",
        shape,
        "omitted",
        k,
        "max mode error %.3g" % err,
        "q0 %.12g" % ((got.sum() - k / 3) / np.prod(shape)),
    )


def local_check():
    rng = np.random.default_rng(42191)
    z = rng.normal(size=(300, 4, 3))
    s3 = sum(
        (z[:, i] * np.cross(z[:, j], z[:, k])).sum(axis=1) for i, j, k in combinations(range(4), 3)
    )
    t = np.stack([z[:, 0] + z[:, 3], z[:, 1] - z[:, 3], z[:, 2] + z[:, 3]], axis=1)
    assert np.max(abs(s3 - np.linalg.det(t))) < 5.0e-13
    # Single surviving axis and a link followed by its exact inverse.
    assert np.isclose(fourth(np.diag([1.0, 0.0, 0.0, 0.0])), 15.0 / 24)
    assert abs(fourth(np.outer([1.0, -1.0, 0.0, 0.0], [1.0, -1.0, 0.0, 0.0]))) < 1.0e-13


def compute(n, full=False):
    """Use periodic inverse FFT for covariance. Sum Wick contractions in position space."""
    shape = (n,) * 4
    _, d, il = symbols(shape)
    zero = (0,) * 4
    reverse = tuple((-np.arange(n)) % n for _ in range(4))

    def fftinv(x):
        out = np.fft.ifftn(x)
        assert np.max(abs(out.imag)) < 2.0e-13
        return out.real.copy()

    def cov(i, j):
        return fftinv(((1.0 if i == j else 0.0) - d[i] * d[j].conj() * il) * il)

    def ghost(i, j):
        return fftinv((2 + d[i]) * d[j].conj() * il)

    c = cov(0, 0)[zero]
    haar = -4 * c
    longitudinal = -8 * c * np.mean(abs(d[0]) ** 2 * il)
    trace = 0.0
    for i, j, mult in ((0, 0, 4), (0, 1, 12)):
        trace += 3 * mult * np.sum(cov(i, j) * ghost(i, j) * ghost(j, i)[np.ix_(*reverse)])
    unit = np.eye(4, dtype=int)
    o = np.zeros(4, dtype=int)

    def plaquette(i, j):
        return [(i, o, 1), (j, unit[i], 1), (i, unit[j], -1), (j, o, -1)]

    base = plaquette(0, 1)
    local = np.empty((4, 4))
    for a, (i, x, s) in enumerate(base):
        for b, (j, y, t) in enumerate(base):
            local[a, b] = s * t * cov(i, j)[tuple(x - y)]
    assert np.isclose(local.sum(), 0.5 * (1.0 - n**-4))
    quartic = 6 * fourth(local)

    def triple(p):
        i, j = p
        # z0+z3, z1-z3, z2+z3. Symbols include signed orientations and shifts.
        return [{i: 1, j: -1}, {j: 2 + d[i]}, {i: -(1 + d[j]), j: -1}]

    def cross(a, b):
        val = sum(a[i] * np.conj(b[i]) for i in a.keys() & b.keys())
        ad = sum(u * d[i] for i, u in a.items())
        bd = sum(u * d[i] for i, u in b.items())
        return fftinv((val - ad * bd.conj() * il) * il)

    def pair(p, q):
        return np.sum(det3([[cross(a, b) for b in triple(q)] for a in triple(p)]))

    same = pair((0, 1), (0, 1))
    one = pair((0, 1), (0, 2))
    none = pair((0, 1), (2, 3))
    cubic = 18 * (same + 4 * one + none)
    if full:
        pairs = list(combinations(range(4), 2))
        total = 3 * sum(pair(p, q) for p in pairs for q in pairs)
        assert abs(total - cubic) < 5.0e-12
    raw = haar + longitudinal + trace + quartic + cubic
    print(
        "%3d" % n,
        " ".join(
            "% .11f" % v
            for v in (haar, longitudinal, trace, quartic, cubic, raw, raw / 6, raw + 9 / 8)
        ),
        flush=True,
    )
    return raw


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sizes", type=int, nargs="+", default=[4, 6, 8, 12, 16])
    sizes = cli.parse_args().sizes
    local_check()
    for shape, cut in [((4, 4, 4, 4), 0.01), ((5, 6, 7, 9), 0.01), ((5, 6, 7, 9), 1.1)]:
        check_flat(shape, cut)
    print("  n Haar N -M2/2 -S4 S3^2/2 raw raw/6 normalized")
    data = np.array([compute(n, n <= 6) for n in sizes])
    if len(data) >= 4 and len(set(sizes)) == len(data):
        nn = np.array(sizes, dtype=float)
        design = np.stack([np.ones(len(nn)), 1 / nn**2, np.log(nn) / nn**4, 1 / nn**4], axis=1)
        a = np.linalg.lstsq(design, data, rcond=None)[0][0]
        print(
            "diagnostic extrapolation only: raw %.10f plaquette %.10f normalized %.10f"
            % (a, a / 6, a + 9 / 8)
        )


if __name__ == "__main__":
    main()
