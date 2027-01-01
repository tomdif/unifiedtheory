"""Integer continuation bounds from WILSON_STAR_CAPS.md."""

from argparse import ArgumentParser
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

sys.dont_write_bytecode = True
import wilson_spin_bundles as bundles
import wilson_frontier as frontier
from wilson_frontier import ends, rows

HERE = Path(__file__).resolve()
ENGINE = HERE.with_suffix(".cpp")
OUT = HERE.parents[1] / "data" / "wilson_star_caps.json"
JOBS = [
    ("HK", 780, 1196, 1256, 1030, 1030, 966, 24, 18014398, 2),
    ("W", 570, 1206, 1207, 1030, 1030, 998, 24, 14411518, 2),
]


@contextmanager
def prices():
    """Use the new verified vector in the previous, unmodified row generators."""
    old = rows.forest.REDUCED
    try:
        rows.forest.REDUCED = bundles.PRICES[0]
        yield
    finally:
        rows.forest.REDUCED = old


def replay():
    graph = bundles.run()
    with prices(), TemporaryDirectory() as td:
        assert list(rows.forest.REDUCED[2:]) == list(graph["checks"][0]["prices_d2_to_d6"])
        local = ends.verify(JOBS)
        binary = Path(td) / "star_caps"
        ends.compile_cpp(ENGINE, binary)
        full = []
        for job in JOBS:
            assert job[4] == job[5] and job[6] < 1000
            tab = rows.Rows(*job[:6])
            raw = tab.encode(*job[6:])
            out = subprocess.run(
                [binary], input=raw, text=True, stdout=subprocess.PIPE, check=True
            ).stdout
            full.append(frontier.parse(raw, out, job))
            print("prefix", job[:2], full[-1]["root_numerator"], file=sys.stderr, flush=True)
    sources = [HERE, ENGINE, ends.END, ends.vc.ENGINE]
    sources += [
        Path(m.__file__) for m in (bundles, frontier, ends, rows, rows.forest, bundles.p, ends.vc)
    ]
    return dict(
        precision=rows.ctx.prec,
        graph=graph,
        local=local,
        full=full,
        depth_columns=["level", "nodes", "grouped", "stopped", "cut", "prior", "expanded"],
        sources={x.name: sha256(x.read_bytes()).hexdigest() for x in sources},
    )


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    opts = ap.parse_args()
    text = json.dumps(replay(), indent=2, sort_keys=True) + "\n"
    if opts.write:
        OUT.write_text(text)
    print(text, end="")
