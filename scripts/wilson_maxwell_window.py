"""Two-body energy-momentum coefficients and a lattice projection scaling test."""

import argparse
import itertools as it
import json
import math
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import sympy as s


def symbolic():
    E, p, m, z, r = s.symbols("E p m z r", real=True)
    t = s.symbols("t", real=True)
    mean = (
        z**2
        + 2 * z * (2 * m + z) / 3
        + (8 * m**2 + 8 * m * z + 3 * z**2) / 15
        - 4 * (m * z + z**2) / 3
    ) / 16
    assert s.expand(mean - (m**2 + m * z + z**2) / 30) == 0
    shape = s.expand(
        (1 - r**2) ** 2 + s.Rational(2, 3) * r**2 * (1 - r**2) + s.Rational(8, 15) * r**4
    )
    a = s.integrate(r**2 * shape, (r, 0, 1))
    b = s.integrate(t**3 * (1 - t) ** 3, (t, 0, 1))
    factor = Q(6 * 2, 4 * 2**6 * 30)
    assert Q(4) * factor * Q(a) == Q(6, 6**2) * Q(b) == Q(1, 840)
    r1 = (E + p * t) / 2
    parallel = (p + E * t) / 2
    perp2 = (E**2 - p**2) * (1 - t**2) / 4
    assert s.expand(parallel**2 + perp2 - r1**2) == 0
    assert s.expand((p - parallel) ** 2 + perp2 - (E - r1) ** 2) == 0
    return {
        "angular": str(s.factor(mean)),
        "angular_integral": str(a),
        "beta_integral": str(b),
        "cone_times_pi5": str(factor),
        "energy_times_pi4": str(Q(4) * factor * Q(a)),
    }


def quadrature():
    # Independently integrate over orientations for several momenta, including
    # a nearly lightlike one. No low-frequency expansion of a test is used.
    u, v = np.polynomial.legendre.leggauss(18)
    tx = np.arange(48) * 2 * np.pi / 48
    a = np.sqrt(1 - u**2)
    dirs = np.stack(
        [np.outer(a, np.cos(tx)), np.outer(a, np.sin(tx)), np.outer(u, np.ones_like(tx))], axis=-1
    )

    def mean(f):
        return np.sum(f * v[:, None]) / 96

    out = []
    for vec in [
        [0.0, 0.0, 0.0],
        [0.0, 0.0, 0.8],
        [0.35, -0.47, 0.2],
        [0.99, 0.03, 0.05],
        [0.99999999, 0.0, 0.0],
    ]:
        p = np.asarray(vec)
        M = math.sqrt(1 - p @ p)
        z = p[:2] @ p[:2]
        q = (p + M * dirs + (dirs @ p)[..., None] * p / (1 + M)) / 2
        r = p - q
        w = (q[..., :2] ** 2).sum(axis=-1) * (r[..., :2] ** 2).sum(axis=-1)
        length = float(abs(np.linalg.norm(q, axis=-1) + np.linalg.norm(r, axis=-1) - 1).max())
        err = float(abs(mean(w) - (M**4 + M**2 * z + z**2) / 30))
        assert max(length, err) < 2e-14
        out.append(dict(p=vec, energy_error=length, angular_error=err))
    return out


def lattice():
    # On n^4 modes at mesh 1/n with fixed continuum period, project a
    # smooth trigonometric polynomial (support fixed in momentum units).
    # Several orientations and their relative phases test the mixed symbol.
    rng = np.random.default_rng(405166)
    k = np.asarray(list(it.product(range(-3, 4), repeat=4)))
    k = k[np.any(k, axis=1)]
    F = np.zeros((len(k), 4, 4), complex)
    for i, j in it.combinations(range(4), 2):
        # Conjugation under k -> -k yields a real row.
        coeff = rng.normal(size=len(k)) + 1j * rng.normal(size=len(k))
        F[:, i, j] = coeff + coeff[::-1].conj()
        F[:, j, i] = -F[:, i, j]
    F /= np.linalg.norm(F) / math.sqrt(2)

    def cov(D):
        Z = np.einsum("ni,nik->nk", D.conj(), F)
        return float(np.sum(np.sum(abs(Z) ** 2, axis=1) / np.sum(abs(D) ** 2, axis=1)))

    target = cov(k)
    vals = [
        dict(n=n, cov=cov(np.expm1(2j * np.pi * k / n))) for n in (16, 32, 64, 128, 256, 512, 1024)
    ]
    assert abs(vals[-1]["cov"] - target) < abs(vals[0]["cov"] - target) / 10
    return dict(continuum_periodic=target, lattice=vals)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    t = json.dumps(dict(exact=symbolic(), angular=quadrature(), mixed=lattice()), indent=2) + "\n"
    if args.out:
        args.out.write_text(t)
    print(t, end="")
