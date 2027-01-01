"""Replay the fourth trace on a 5^3 Wilson slice. See WILSON_EXTERIOR_TRANSFER.md."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Use the regular interpreter, with assertions enabled.")
sys.dont_write_bytecode = True
import wilson_exterior_moments as moments
import wilson_shared_sites as sites
import wilson_shared_readout as readout
import wilson_shared_cuts as cuts
import wilson_shared_transfer as transfer
from wilson_shared_sites import A, D, TOP, ROOT, arb, character, ctx, mp, visit

B = 842
C = 206006
MU = 735
ALPHA = 510
GAMMA = 616
SHIFT = tuple(F(x, 1000) for x in [680, 609, 612, 595])
TARGET = (None, F(80, 100), F(77, 100), None)
SQUARES = ROOT / "data/wilson_exterior_squares.json"
PACKETS = ROOT / "data/wilson_exterior_packets.json"
OUT = ROOT / "data/wilson_exterior_transfer.json"
WINGS = ((5, 90), (7, 104), (9, 123), (12, 143))
QUAD = 60


def plan(bits):
    p = moments.plan(B, bits)
    p.gap = GAMMA
    p.alpha = F(105680, 10**6)
    p.beta = F(110841, 10**6)
    p.high = 385689
    p.limit = 795350
    p.params = (F(510665, 10**6), F(191348, 10**6), F(535, 1000))
    return p


def generate(work):
    sites.generate(work)
    for last, length in WINGS:
        with (work / f"pair{last}").open("wb") as out:
            subprocess.run(
                [str(work / "visits"), str(length), "--wing", str(last), "68"], stdout=out, check=True
            )
    exe = work / "quadratic"
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-O3",
            "-fsanitize=signed-integer-overflow",
            "-fno-sanitize-recover=all",
            str(ROOT / "scripts/wilson_quadratic_visits.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )
    with (work / "quadratic.txt").open("wb") as out:
        subprocess.run([str(exe), str(QUAD), "2"], stdout=out, check=True)


def frames(work):
    with (work / "pairtab").open() as f:
        raw, tab = mp.tables(f)
        assert not f.read()
    audit = []
    # Each entry bounds the same weighted path sum for the same specified arcs.
    for name, n in [(f"pair{j}", n) for j, n in WINGS] + [("quadratic.txt", QUAD)]:
        replaced = 0
        path = work / name
        with path.open() as f:
            for i in range(3, n + 1):
                row = list(map(int, next(f).split()))
                assert len(row) == 6000 and 0 <= min(row) <= max(row) <= D
                assert all(q == 0 or r > 0 for q, r in zip(row, raw[i]))
                replaced += sum(x < y for x, y in zip(row, tab[i]))
                tab[i] = list(map(min, row, tab[i]))
            assert not f.read()
        audit.append(
            dict(file=name, length=n, sha256=sha256(path.read_bytes()).hexdigest(), improved=replaced)
        )
    return (raw, tab), audit


def prepare(work, data):
    raw, tab = data
    mark = mp.Mark()
    loops, audit = visit.short_words(mark)
    inputs, single = sites.windows(work, loops, audit, tab)
    for n in range(4, 13):
        for f in visit.FLUX:
            exact = sum(audit[n, f, m] * visit.RO**m for m in range(n + 1)) / (2 * 5**n)
            assert exact <= F(single[n][f], D)
            if n <= 10:
                assert F(single[n][f], D) - exact < F(1, 10**10 if n <= 9 else 10**8)
    return inputs, mark, sites.marked(mark, raw, tab, single)


def operators(sums):
    return cuts.operators(
        sums,
        PACKETS=PACKETS,
        C=C,
        A=F(ALPHA, 1000),
        M=F(MU, 1000),
        GAP=F(GAMMA, 1000),
        SHIFT=SHIFT,
        TARGET=TARGET,
    )


def solve(work, bits):
    square = cuts.verify_squares(bits, SQUARES, B, C, MU, ALPHA)
    p = plan(bits)
    data, checks = frames(work)
    inputs, mark, products = prepare(work, data)
    sums = sites.bounds(inputs, mark, products, p)
    ops = operators(sums)
    ctx.prec = bits
    el = readout.elementary(p.record["raw"], B, C, moments.FIRST)
    angular = readout.calc(work, inputs, sums, plan=p, frames=data)
    u = character(1, A(B) / 1000)
    vacuum = visit.up(1 + 1500 * u**6 + 246000 * u**12) - 1
    seed = transfer.estimate(sums, ops, el, angular, B, vacuum)
    old = json.loads(transfer.OUT.read_text())
    assert (old["endpoint"], old["seed"]["upper"]) == (moments.FIRST, 267929)
    clock = transfer.replay.clock(max(seed["upper"], old["seed"]["upper"]), 155, 110)
    return dict(
        endpoint=B,
        denominator=TOP,
        lower_endpoint=moments.FIRST,
        moments=p.record,
        squares=square,
        counts=checks,
        sites=sums,
        operators=ops,
        elementary=el,
        angular=angular,
        seed=seed,
        clock=clock,
    )


def record(data):
    return json.dumps(data, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--both", action="store_true", help="Recheck at 320 bits with the same integer counts."
    )
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        generate(work)
        line = record(solve(work, 192))
        if args.both:
            assert line == record(solve(work, 320))
    if args.write:
        OUT.write_text(line)
    else:
        assert line == OUT.read_text()
    print(line, end="")
