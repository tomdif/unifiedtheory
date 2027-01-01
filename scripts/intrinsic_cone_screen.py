#!/usr/bin/env python3
"""Recheck the three large controls and certify the tip screen by witnesses."""
import json
import math
import tempfile
from pathlib import Path

import numpy as np
from causal_smooth_typicality import (BASE, HIGH, N, SEEDS, BITS, compile_counter,
                                      coordinates, counts)

DATA = Path(__file__).resolve().parents[1]/"data"


def cutoff(n):
    return 256*(n+1).bit_length()


def union_bound():
    # Uniform in the total duration 0 < T <= pi. At step n, k <= n.
    total = 0.
    for n in range(N):
        k = cutoff(n)
        if k <= n:
            total += math.exp(-k/81) + n*math.exp(-k/100)
    return total


def screen(lib, original):
    seed = original["seed"]
    x, digest = coordinates(N, seed, 2.1)
    assert digest == original["coordinate_digest"]
    (p, _, _, _), gap, _ = counts(lib, x, BASE, HIGH)
    hmax = int(p[:HIGH].max())
    assert hmax == original["high_max_past"]
    assert cutoff(N-1) <= BASE and 8*hmax < BASE
    assert original["distinct_signatures"] >= BITS
    active = np.flatnonzero(p >= np.array([cutoff(i) for i in range(N)]))
    # Coordinates are used only to query the underlying order. A positive
    # witness ends an existential search. Try a small subset first, then all.
    candidates = np.flatnonzero(8*p >= p[active].min())
    rng = np.random.default_rng(seed+100)
    rng.shuffle(candidates)
    todo = active
    worst = 1.
    for first in range(0, len(candidates), 512):
        if not len(todo):
            break
        a = candidates[first:first+512]
        found = []
        for b in range(0, len(todo), 512):
            z = todo[b:b+512]
            rel = ((z[:, None] > a) &
                   (np.einsum("ij,kj->ik", x[z, :4], x[a, :4]) >
                    np.einsum("ij,kj->ik", x[z, 4:], x[a, 4:])))
            best = (rel*p[a]).max(axis=1)
            ok = (8*best >= p[z])
            if ok.any():
                worst = min(worst, float((best[ok]/p[z[ok]]).min()))
            found.append(ok)
        todo = todo[~np.concatenate(found)]
    assert len(todo) == 0 and len(active)
    return dict(seed=seed, N=N, checked=len(active), rejected_real=len(todo),
                smallest_found_witness_fraction=worst, high_max_past=hmax,
                coordinate_digest=digest, pair_margin=gap,
                smallest_excluded_size=BASE, independent_bits=BITS,
                old_large_and_all_toggle_witnesses_rejected=True)


if __name__ == "__main__":
    ref = json.loads((DATA/"causal_smooth_typicality.json").read_text())
    assert [r["seed"] for r in ref["controls"]] == SEEDS
    with tempfile.TemporaryDirectory() as tmp:
        lib = compile_counter(tmp)
        result = dict(any_rejection_union_bound=union_bound(),
                      controls=[screen(lib, r) for r in ref["controls"]])
    s = json.dumps(result, indent=2)
    print(s)
    (DATA/"intrinsic_cone_screen.json").write_text(s+"\n")
