#!/usr/bin/env python3
"""Replay the full-space 3D Wilson parent estimate at b<=47/50.

The JSON contains 172 local witnesses. See WILSON_PARENT_GAP.md.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from wilson_staple_gap import ROOT, SOURCE, GRID, Bounds, cover
from wilson_staple_geometry import cosh_upper
import wilson_staple_entropy


def verify(source, bits):
    B = Bounds(source, bits, 940, exterior=3)
    data = json.loads((ROOT / "data" / "wilson_parent_gap.json").read_text())
    assert data["inputs"] == [940, 760, 0]
    report = cover(B, data["tree"], rate=760, slope=0)
    assert report == data["report"]
    c = F(23, 100)
    assert F(report["pair_ceiling"], GRID) < c
    mu = F(19, 25)
    assert 2 * (1 - 3 * c) / (1 - c) > mu
    gamma = 4 * mu - 3
    assert gamma == F(1, 25)
    beta = F(47, 50)
    assert 3 * beta == F(141, 50)
    assert 3 * gamma / 2 == F(3, 50)
    rate = F(338, 1000)
    assert cosh_upper(rate) < 1 + gamma / (3 * c)
    assert 4 * beta < 6 * F(7, 10)
    assert 8 * beta < 12 * F(7, 10)
    assert 4 * beta**2 / 64 < 6 * F(7, 10) ** 2
    assert gamma - 3 * c * (cosh_upper(F(1, 8)) - 1) > F(6, 1000)
    scalar = wilson_staple_entropy.run()
    report.update(
        beta=str(beta),
        d=str(3 * beta),
        heat_bath=str(gamma),
        diffusion=str(3 * gamma),
        parent=str(3 * gamma / 2),
        mass_lower=str(rate),
        grad_entropy=scalar["gradient_LSI"],
    )
    return report


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--bits", type=int, default=192)
    a = p.parse_args()
    print(json.dumps(verify(a.source, a.bits), indent=2))
