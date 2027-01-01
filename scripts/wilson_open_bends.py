#!/usr/bin/env python3
"""Local check for WILSON_OPEN_BENDS.md, using standard-library integer arithmetic."""
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def adjacent(i, j):
    return i // 2 != j // 2


def neighbors(x, y, i):
    # i is present, y absent. List all choices at x independently.
    options = [j for j in range(8) if j not in (i, y) and adjacent(j, x)]
    for n in range(len(options) + 1):
        for s in combinations(options, n):
            yield frozenset(s) | {i}


def geometry():
    hist = Counter()
    choices = 0
    for i in range(8):
        for a, b in combinations((x for x in range(8) if adjacent(x, i)), 2):
            if not adjacent(a, b):
                continue
            choices += 1
            for A, B in product(neighbors(a, b, i), neighbors(b, a, i)):
                # Nodes other than a,b can gain only through a new triangle.
                common = A & B
                possible = (common - {i}) | {x for x, s in ((a, A), (b, B)) if len(s) == 2}
                assert i in common and len(common) <= 4
                assert len(possible) <= 3
                for debit, budget in [(2, 8), (3, 12)]:
                    assert debit * (1 + len(possible)) <= budget
                hist[len(possible)] += 1
    assert choices == 96 and sum(hist.values()) == choices * 16 * 16
    return {"direction_triples": choices, "possible_increases": dict(sorted(hist.items()))}


def rounded(k):
    d = 2**55
    lo, hi = 0, d
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 2 * mid**k >= d**k:
            hi = mid
        else:
            lo = mid
    assert 2 * (hi - 1) ** k < d**k <= 2 * hi**k
    return hi


def main():
    # exp(-.212) >= (1-.106)^2
    assert 894**2 >= 799 * 1000
    assert 3 * 799**4 * 3**3 > 4 * 1000**4 * 2**3
    out = geometry()
    out.update(scale=2**55, pure=rounded(12), high=rounded(8))
    record = json.dumps(out, indent=2) + "\n"
    (Path(__file__).resolve().parents[1] / "data" / "wilson_open_bends.json").write_text(record)
    print(record, end="")


if __name__ == "__main__":
    main()
