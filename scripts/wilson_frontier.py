#!/usr/bin/env python3
"""Replay the fixed-mesh SU(2) frontier estimates in WILSON_FRONTIER.md.

python3 -B scripts/wilson_frontier.py --write
Dependencies: python-flint and a C++17 compiler with 128-bit integers.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from flint import arb
import json
import sys
import subprocess

sys.dont_write_bytecode = True
import wilson_link_ends as ends
import wilson_frontier_rows as rows

HERE = Path(__file__).resolve()
ENGINE = HERE.with_suffix(".cpp")
OUT = HERE.parents[1] / "data" / "wilson_frontier.json"
JOBS = [
    ("HK", 750, 1245, 1315, 1033, 1033, 878, 22, 18014398, 2),
    ("W", 500, 1251, 1254, 1033, 1033, 895, 22, 18014398, 2),
]


def parse(raw, output, job):
    line, *rest = output.splitlines()
    n = int(line)
    assert len(rest) == job[7]+1
    details = [list(map(int, v.split())) for v in rest]
    for i, record in enumerate(details):
        assert len(record) == 7 and record[0] == i and min(record) >= 0
    assert details[0][1] == 1 and details[0][5:] == [rows.DEN, n]
    assert 0 < n < rows.DEN and n*1000 < (job[5]-1000)*rows.DEN
    lam = arb(job[5])/1000
    mu = arb(n)/rows.DEN
    rate = 8*(lam/(1+mu)).log()
    assert rate > 0
    return dict(job=job, root_numerator=n, scale_bits=rows.DIG,
                mu_upper_e12=rows.up(mu, 10**12), rate_lower_e12=rows.down(rate),
                min_period=2*job[7]+4, search_nodes=sum(r[1] for r in details),
                grouped_branches=sum(r[2] for r in details),
                input_sha256=sha256(raw.encode()).hexdigest(),
                output_sha256=sha256(output.encode()).hexdigest(),
                by_depth=details)


def result(locals_, prefixes):
    assert len(locals_) == len(prefixes) == len(JOBS)
    for j, x, y in zip(JOBS, locals_, prefixes):
        assert tuple(x["prices_milli"]) == tuple(j[:7]) and y["job"] == j
    return dict(precision=rows.ctx.prec, local=locals_, full=prefixes,
                depth_columns=["level", "nodes", "grouped", "stopped", "cut", "prior", "expanded"],
                sources={p.name: sha256(p.read_bytes()).hexdigest()
                         for p in (ENGINE, ends.END, ends.vc.ENGINE,
                                   Path(ends.__file__), Path(rows.__file__),
                                   Path(rows.forest.__file__))})


def replay(jobs):
    loc = ends.verify(jobs)
    full = []
    with TemporaryDirectory() as td:
        binary = Path(td)/"frontier"
        ends.compile_cpp(ENGINE, binary)
        for j in jobs:
            t = rows.Rows(*j[:6])
            raw = t.encode(*j[6:])
            out = subprocess.run([binary], input=raw, text=True,
                                 stdout=subprocess.PIPE, check=True).stdout
            full.append(parse(raw, out, j))
            print("prefix", j[:2], full[-1]["root_numerator"], file=sys.stderr, flush=True)
    return result(loc, full)


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    opts = ap.parse_args()
    rows.forest.run()
    text = json.dumps(replay(JOBS), indent=2, sort_keys=True)+"\n"
    if opts.write:
        OUT.write_text(text)
    print(text,end="")

