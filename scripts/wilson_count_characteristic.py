#!/usr/bin/env python3
"""Discrete seam, exponent and Fourier checks for WILSON_COUNT_CHARACTERISTIC.md."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import ceil, cos, erfc, exp, pi, sin, sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def exponents():
    """Exact powers of m for the two differentiations and annulus summation."""
    tau = Fraction(25, 8)
    q, a, r = Fraction(1, 500), Fraction(1, 50), Fraction(1, 5)
    half = Fraction(1, 2)
    e = {
        "near_expansion": 8*q-half,
        "outer_boundary": half-tau*r,
        "isolated_shell": (4-tau-tau/3)*q,
        "refined_shell_cost": (4-tau+Fraction(4, 3))*r-half,
        "deletion_remainder": (4-tau)*r-half,
        "crossing_pairs": 5*q-a,
        "same_block_tail": (4-2*tau)*q,
        "same_block_removal": 8*a-half,
        "gaussian_derivative": 4*q+4*a-half,
    }
    assert e["isolated_shell"] == -Fraction(1, 3000) == max(e.values())
    assert e["refined_shell_cost"] == -Fraction(7, 120)
    assert e["outer_boundary"] == -Fraction(1, 8)
    assert 4*r < 1 and 12*13 < 243
    return {name: str(value) for name, value in e.items()}


def seam_checks():
    # Any unit face in a closed coarse cell has four vertices in a common
    # fine cell even after reversing any subset of the four coordinates.
    counts = Counter()
    coarse, fine = 6, 2
    for axes in combinations(range(4), 2):
        bases = list(product(*(range(coarse+1-int(i in axes)) for i in range(4))))
        lower = np.asarray(bases)
        span = np.array([int(i in axes) for i in range(4)])
        for flips in product((0, 1), repeat=4):
            lo = np.where(np.array(flips), coarse-lower-span, lower)
            hi = lo+span
            chosen = np.minimum(lo//fine, coarse//fine-1)
            assert np.all(chosen*fine <= lo)
            assert np.all(hi <= (chosen+1)*fine)
            assert np.unique(lo, axis=0).shape[0] == len(bases)
            counts["reflected_plaquette_placements"] += len(bases)
    # In one direction a fold preserving the run to the left of a wall
    # copies it to the right and swaps parity across that wall.
    for n in range(2, 66, 2):
        for start in range(n):
            labels = list(range(n))
            length = 1
            while length < n:
                keep = min(length, n//2)
                wall = (start+keep) % n
                for j in range(n//2):
                    left, right = (wall-j-1) % n, (wall+j) % n
                    assert (right-left) % 2 == 1
                    labels[right] = labels[left]
                length = 2*keep
                assert all(labels[(start+j) % n] == start for j in range(length))
                counts["folds"] += 1
            assert len(set(labels)) == 1
            counts["collapsed_slices"] += 1
    return dict(counts)


def gaussian_identity():
    # The auxiliary real normal replaces a block-square penalty by phases.
    z, w = np.polynomial.hermite.hermgauss(56)
    z, w = z*sqrt(2), w/sqrt(pi)
    counts = Counter()
    for t, s, y in product((-.8, 0., 1.2), (0., .01, .5, 1.7), (-1.25, -.1, 0., .6, 1.3)):
        lam = t+sqrt(2*s)*z
        phase = np.exp(1j*lam*y)
        truth = np.exp(1j*t*y-s*y*y)
        assert abs(w @ phase-truth) < 1e-12
        assert abs(w @ (lam*phase)-(t+2j*s*y)*truth) < 1e-12
        counts["phase_and_derivative"] += 1
    return dict(counts)


def rounded_gaussian():
    counts = Counter()
    for m, variance, mu in product((1, 5, 19), (.04, .5, 2.), (-1.25, 0., .5, .72)):
        sd = sqrt(m*variance)
        radius = ceil(14*sd+abs(mu)+2)
        ks = np.arange(-radius, radius+1)
        pmf = np.array([.5*(erfc((k-.5-mu)/(sqrt(2)*sd))
                             -erfc((k+.5-mu)/(sqrt(2)*sd))) for k in ks])
        assert abs(pmf.sum()-1) < 1e-12
        for fraction in (-1, -.91, -.52, -.13, 0, .11, .42, .87, 1):
            omega = fraction*pi
            direct = np.sum(pmf*np.exp(1j*omega*(ks-mu)))
            series = 0j
            for k in range(-32, 33):
                x = omega+2*pi*k
                sinc = sin(.5*x)/(.5*x) if x else 1
                phase = cos(2*pi*k*mu)+1j*sin(2*pi*k*mu)
                series += phase*sinc*exp(-.5*sd*sd*x*x)
            assert abs(direct-series) < 1e-11
            counts["rounded_fourier_values"] += 1
        center = round(2*mu)
        shifted = {center-k: p for k, p in zip(ks, pmf)}
        original = dict(zip(ks, pmf))
        variation = sum(abs(original.get(k, 0)-shifted.get(k, 0)) for k in original.keys() | shifted.keys())
        assert variation <= sqrt(2/pi)*abs(center-2*mu)/sd+1e-12
        counts["reflected_variation_bounds"] += 1
    return dict(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Finite exponent, closed-cell, normal integration and rounding checks only.",
                exponents=exponents(), seams=seam_checks(),
                gaussian=gaussian_identity(), rounding=rounded_gaussian())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_count_characteristic.json").write_text(result)
    print(result, end="")
