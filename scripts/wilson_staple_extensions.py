#!/usr/bin/env python3
"""Verify the improved local bounds at .700 and .710 in separate processes.
The closed-loop coupling bounds in wilson_staple_wall.py use the .700 case.
"""
import argparse
from fractions import Fraction as R
import gzip
import json
import sys
import subprocess
from pathlib import Path

from flint import fmpq as Q, fmpq_poly as Poly
from wilson_staple_gap import Bounds, ROOT, SOURCE, cover, GRID
from wilson_staple_geometry import geometry, bernstein_min, sqrt_up, cosh_upper, mean_check
import wilson_staple_wall


def constants(beta):
    assert beta in (700, 710)
    if beta == 700:
        mean_check()
        wall = wilson_staple_wall.run()
        assert json.loads(json.dumps(wall)) == json.loads(wilson_staple_wall.RECORD.read_text())
        M = R(452, 1000)
        intercept = R(103, 1000)
        c = R(173, 1000)
        gap = R(33, 1000)
        mass = R(3547, 10000)
    else:
        M = R(458, 1000)
        intercept = R(108, 1000)
        c = R(175, 1000)
        gap = R(69, 10000)
        mass = R(161, 1000)
        t = Poly([0, 1])
        x = Q(213, 50) ** 2 * t
        a, b = Poly([12]), Poly([1])
        for k in (10, 8, 6, 4):
            a, b = k * a + x * b, a
        assert x(1) < 24
        assert x(1) * b(1) ** 2 < Q(458, 1000) * a(1) ** 2
        assert bernstein_min((Q(108, 1000) + Q(44, 100) * t) * a**2 - x * b**2, 32) > 0
        lo = 4 + x / 6
        assert 3 * lo + x - Q(3, 4) * lo**2 == x * (24 - x) / 48
    levels = geometry()
    p = [R(freq, cnt // n) for (cnt, _, freq), n in zip(levels, (5, 6, 6, 6))]

    def avg(n, z, v):
        V = R(n - 1, n**3) * ((n - 1) * M + R(1, 2))
        return [a + R(n - 1, n) * b for a, b in zip([R(1, n), 2 * sqrt_up(V * z), z], v)]

    v = [M, 0, 0]
    for z in p[:0:-1]:
        v = [R(44, 100) * x for x in avg(6, z, v)]
        v[0] += intercept
    q = avg(5, p[0], v)
    ceiling = (
        [R(43, 100), R(25, 100), R(15, 100)]
        if beta == 700
        else [R(436, 1000), R(245, 1000), R(141, 1000)]
    )
    assert all(x < y for x, y in zip(q, ceiling))
    a, b, d = ceiling
    h = R(865 if beta == 700 else 861, 1000)
    assert 2 * (1 - 3 * c) / (1 - c) > h
    result = 6 * h - 5 - R(36, 100) * a - (R(36, 100) * b) ** 2 / (4 * (1 - R(36, 100) * d))
    assert result > gap
    assert cosh_upper(mass) < 1 + gap / (3 * c)
    return dict(
        beta=beta,
        pair=str(c),
        mean_limit=list(map(str, ceiling)),
        square_result=str(result),
        gap=str(gap),
        mass_strict_lower=str(mass),
    )


def verify(source, beta, bits):
    info = constants(beta)
    r = 865 if beta == 700 else 861
    data = json.loads(gzip.decompress((ROOT / "data" / f"wilson_staple_{beta}.json.gz").read_bytes()))
    assert data["inputs"] == [beta, r, 60]
    B = Bounds(source, bits, beta)
    report = cover(B, data["tree"], rate=r, slope=60)
    assert report == data["report"]
    assert R(report["pair_ceiling"], GRID) < R(info["pair"])
    print(json.dumps({**info, **report}, indent=2), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--bits", type=int, default=192)
    p.add_argument("--beta", type=int, choices=(700, 710))
    p.add_argument("--constants", action="store_true")
    args = p.parse_args()
    if args.constants:
        for b in (700, 710):
            print(constants(b))
    elif args.beta is not None:
        verify(args.source, args.beta, args.bits)
    else:
        # The companion kernel caches use a single fixed B.
        for b in (700, 710):
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(Path(__file__).resolve()),
                    "--source",
                    str(args.source),
                    "--bits",
                    str(args.bits),
                    "--beta",
                    str(b),
                ],
                check=True,
            )
