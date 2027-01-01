#!/usr/bin/env python3
"""Detect a forced shortcut in a round order. The shortcut is a toy control."""
from intrinsic_light_cone import np, directions, cone, fit, save


def score(p):
    T, t, w, vals = fit(p)
    if w.shape[1] != 4:
        return dict(detected=w.shape[1]), None
    j, i = np.nonzero(p)
    gap = np.arccos(np.clip(np.einsum("ij,ij->i", w[i], w[j]), -1., 1.)) - (t[j]-t[i])
    k = gap.argmax()
    return dict(detected=4, T=T, max_gap=float(gap[k]), flags=int((gap>.5).sum())), (
        (int(i[k]), int(j[k])), i[gap>.5], j[gap>.5])


def trial(n, seed):
    rng = np.random.default_rng(seed)
    t = rng.uniform(0, 2.1, n)
    w = directions(rng, n, 4)
    a, b = rng.choice(n, size=2, replace=False)
    t[a], t[b], w[b] = .4, 1.7, -w[a]
    p = cone(t, w, t, w)
    assert not p[b, a]
    ancestors = p[a].copy()
    descendants = p[:, b].copy()
    ancestors[a] = True
    descendants[b] = True
    # Transitive closure of the single added relation a < b.
    q = p | (descendants[:, None] & ancestors)
    extra = q & ~p
    added = int(extra.sum())
    before, _ = score(p)
    after, hits = score(q)
    if hits is not None:
        winner, i, j = hits
        after.update(found_endpoint=winner == (a, b), top_is_new=bool(extra[winner[::-1]]),
                     true_flags=int(extra[j,i].sum()), false_flags=int(p[j,i].sum()))
    return dict(n=n, seed=seed, added=added, changed_fraction=added/(n*(n-1)//2),
                control=before, shortcut=after)


if __name__ == "__main__":
    records = [trial(n, 731000+n+s) for n in (512, 1024, 2048, 4096) for s in range(5)]
    for row in records:
        print(row["n"], row["added"], row["control"], row["shortcut"])
    save(records, "intrinsic_cone_relay")
