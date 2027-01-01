#!/usr/bin/env python3
"""Dictionary-based, small checks of the new lexicographic boundary."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.dont_write_bytecode = True
import wilson_lowest_site as lab
import wilson_star_cap_checks as ref

ZERO = (0, 0, 0, 0)
D = ref.D
OUT = lab.OUT.with_name("wilson_lowest_site_checks.json")


class Levels(Counter):
    # Include incoming links from a negative site in the traversal key.
    # Just as before, star centers are endpoints of processed links.
    def __getitem__(self, x):
        return super().__getitem__(x) + sum(ref.shift(x, j, -1) < ZERO for j in range(4))


class Lowest(ref.StarReference):
    def __init__(self, tab, j):
        super().__init__(tab, j)
        self.tau = D

    def moves(self, prior):
        if any(i > 0 for i in prior):
            return super().moves(prior)
        assert prior == (-1, 0, -1, 0, -1, 0)
        results = []
        for word in product(range(4), repeat=3):
            w = self.cost(0, 0, 0, word.count(1), word.count(2), word.count(3), 0)
            if w:
                results.append((word, w))
        return sorted(results, key=lambda t: (-t[1], ref.code(t[0])))

    def run(self, board, done, order, mass, factor):
        # Build forbidden faces explicitly at every vertex being inspected.
        for x, i in done | set(order):
            for v in (x, ref.shift(x, i)):
                for f, a, b in ref.vertex_faces(v):
                    if f[0] < ZERO:
                        assert board.get(f, 0) == 0
                        board[f] = 0
        return super().run(board, done, order, mass, factor)

    def cap(self, board, l):
        # An immediate child cost can involve an edge one step farther.
        word = tuple(0 if sq[0] < ZERO else board.get(sq, -1) for sq in ref.incident(l))
        return self.future(ref.state(word))


def replay(sanitize):
    result = []
    with lab.stars.prices(), TemporaryDirectory() as td:
        binary = lab.build(td, sanitize=sanitize)
        for j in lab.JOBS:
            t = lab.rows.Rows(*j[:6])
            for d, cut, mode in ((6, D // 75000, 2), (10, D // 30000, 1)):
                trial = (*j[:7], d, cut, mode)
                raw = lab.prefix_input(t, d, cut, mode)
                for axis in range(4):
                    run = subprocess.run(
                        [binary, str(axis)], input=raw, text=True, check=True, stdout=subprocess.PIPE
                    )
                    n, *lines = run.stdout.splitlines()
                    stats = [list(map(int, line.split())) for line in lines]
                    py = Lowest(t, trial)
                    root = (ZERO, axis)
                    with patch.object(ref, "ROOT", root), patch.object(ref, "Counter", Levels):
                        bound = py.run({}, set(), [root], D, D)
                    assert bound == int(n) and stats == py.stats, (
                        trial,
                        axis,
                        n,
                        bound,
                        stats,
                        py.stats,
                    )
                    result.append(
                        dict(
                            job=trial,
                            axis=axis,
                            numerator=bound,
                            levels=stats,
                            graphs=len(py.mem),
                            usage=dict(py.usage),
                        )
                    )
                    lab.log(j[0], axis, d, bound, sum(r[1] for r in stats))
    return result


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    data = json.dumps(replay(args.sanitize), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(data)
    print(data, end="")
