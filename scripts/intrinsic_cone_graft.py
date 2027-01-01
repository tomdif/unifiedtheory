#!/usr/bin/env python3
"""Adversarial witness against adding the tip screen to harmonic selection."""
import json
import tempfile
from pathlib import Path

import numpy as np
from causal_smooth_typicality import (HIGH, LIMIT, BITS, N, LAST, SEEDS, counts,
                                      compile_counter, coordinates, finite_constants)
from causal_smooth_selection import budget

DATA = Path(__file__).resolve().parents[1]/"data"
B, MAX_EXTRA, MAX_DEPTH = 13000, 400, 5500


def comparable(x, y):
    return (np.einsum("ij,kj->ik", x[:, :4], y[:, :4]) >
            np.einsum("ij,kj->ik", x[:, 4:], y[:, 4:]))


def graft(lib, ref):
    x, digest = coordinates(N, ref["seed"], 2.1)
    assert digest == ref["coordinate_digest"]
    (p, f, e, internal), gap, _ = counts(lib, x, B, HIGH)
    assert int(f[:HIGH].min()) >= LAST and int(p.max()) <= LIMIT
    assert gap > 1.e-12 and 2*(HIGH+MAX_EXTRA) <= N-LAST
    guard = 4*(B-2)*(budget(N-LAST)+1)
    inside = int(p[:HIGH].max())*(int(e[:HIGH].max())+MAX_EXTRA)
    outside = MAX_DEPTH*MAX_EXTRA
    assert max(inside, outside) <= guard

    # Distinct signatures among the minimal elements of H minus the base.
    pool = np.flatnonzero(internal[B:HIGH] == 0)+B
    seen = {}
    for j in range(0, len(pool), 128):
        inds = pool[j:j+128]
        pasts = comparable(x[inds], x[:B])
        for i, row in zip(inds, pasts):
            assert int(row.sum()) == p[i]
            sig = np.bincount(p[:B][row]).astype("<i4").tobytes()
            seen.setdefault(sig, int(i))
    toggles = np.array(list(seen.values()), dtype=int)
    # z lies outside H. The closed past of z can be appended to either cut.
    cand = np.flatnonzero((np.arange(N) >= HIGH) & (8*p >= HIGH+MAX_EXTRA)
                         & (p <= MAX_DEPTH) & (B+internal+1+BITS <= LIMIT))
    good, excess, free = [], [], []
    for j in range(0, len(cand), 128):
        z = cand[j:j+128]
        in_high = comparable(x[z], x[:HIGH])
        added = p[z]+1-in_high.sum(axis=1)
        available = len(toggles)-in_high[:, toggles].sum(axis=1)
        ok = (added <= MAX_EXTRA) & (available >= BITS)
        good.extend(z[ok].tolist())
        excess.extend(added[ok].tolist())
        free.extend(available[ok].tolist())
    print(ref["seed"], "pool", len(toggles), "possible", len(cand),
          "eligible", len(good), "min free", min(free, default=0), flush=True)
    assert len(good) > LAST
    return dict(seed=ref["seed"], coordinate_digest=digest, gap=gap,
                eligible_anchors=len(good), max_added_to_high=max(excess),
                max_added_to_base=int(internal[good].max())+1,
                max_weak_size=int(internal[good].max())+1+B+BITS,
                min_anchor_depth=int(p[good].min()), max_anchor_depth=int(p[good].max()),
                distinct_signatures=len(toggles), min_available=min(free),
                inside_product_bound=inside, outside_product_bound=outside, guard=guard)


if __name__ == "__main__":
    prev = json.loads((DATA/"causal_smooth_typicality.json").read_text())["controls"]
    assert [r["seed"] for r in prev] == SEEDS
    const = finite_constants()
    const.update(base=B, max_extra=MAX_EXTRA, max_depth=MAX_DEPTH)
    with tempfile.TemporaryDirectory() as tmp:
        lib = compile_counter(tmp)
        out = dict(constants=const, controls=[graft(lib,r) for r in prev])
    (DATA/"intrinsic_cone_graft.json").write_text(json.dumps(out, indent=2)+"\n")
