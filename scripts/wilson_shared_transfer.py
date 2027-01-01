"""Shared-site Wilson transfer proof. See WILSON_SHARED_TRANSFER.md."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Assertions are required.")
sys.dont_write_bytecode = True
import wilson_shared_cuts as cuts
import wilson_shared_sites as sites
import wilson_shared_readout as readout
from wilson_shared_sites import A, B, ROOT, TOP, Q, MULT, arb, cf, ctx, character, visit
import wilson_820_replay as replay

VAC = 110597907
OUT = ROOT / "data/wilson_shared_transfer.json"


def estimate(sums, operators, elementary, angular, B=B, VAC=VAC):
    u = character(1, A(B) / 1000)
    assert A(VAC) / TOP < 1 + 1500 * u**6 + 246000 * u**12
    total = F(0)
    rows = []
    for r, (op, res) in enumerate(zip(operators["rows"], angular["rows"])):
        assert r == op["odd"]
        trace = A(sums["Z"][0][1][r]) / TOP + A(sums["tail_1e18"]) / 10**18
        residual = A(res["residual"]) / TOP
        if r == 0:
            trace -= 1 + 1500 * u**6
            residual += 375 * u**4 * A(elementary["star"]) / TOP
        assert trace > residual > 0
        a, b = arb(F(op["c0"])), arb(F(op["c1"]))
        eff = visit.up(a * trace + b * residual)
        score = F(MULT[r] * eff * op["operator_upper"] ** 3, VAC**4)
        total += score
        rows.append(
            dict(
                odd=r,
                trace=visit.up(trace),
                residual=visit.up(residual),
                effective=eff,
                contribution=visit.up(arb(score)),
            )
        )
    assert len(rows) == 4
    return dict(vacuum=VAC, rows=rows, upper=visit.up(arb(total)))


def solve(work, bits):
    sq = cuts.verify_squares(bits)
    rec = sites.check_inputs(bits)
    inputs, mk, raw = sites.prepare(work)
    vals = sites.bounds(inputs, mk, raw)
    assert json.loads(sites.OUT.read_text()) == dict(endpoint=B, moments=rec, sites=vals)
    ops = cuts.operators(vals)
    ctx.prec = bits
    el = readout.elementary(rec)
    ang = readout.calc(work, inputs, vals)
    seed = estimate(vals, ops, el, ang)
    # Take the existing interval certificate below b=0.820.
    old = json.loads((ROOT / "data/wilson_marked_pairs.json").read_text())
    assert old["below_endpoint"]["upper"] == 229026 and el["lower_milli"] == 820
    clock = replay.clock(max(seed["upper"], 229026), 155, 110)
    return dict(
        endpoint=B,
        denominator=TOP,
        squares=sq,
        operators=ops,
        elementary=el,
        angular=ang,
        seed=seed,
        clock=clock,
    )


def main(bits):
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        sites.generate(work)
        return solve(work, bits)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, choices=(192, 320), default=192)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = main(args.bits)
    record = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(record)
    print(record, end="")
