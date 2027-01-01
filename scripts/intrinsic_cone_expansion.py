#!/usr/bin/env python3
"""Separate the rank clock and conformal time in a closed homogeneous universe.

The adapter knows the round family. It is not given a duration, scale
factor, coordinates, chronological labels, or links to any new events.
"""
from intrinsic_light_cone import (np, rankdata, unit_rows, directions, brentq, eigsh,
                                  isotonic_regression, calibrate, cone, save)


def cap(a):
    return (a-np.sin(a)*np.cos(a))/np.pi


def inverse(p):
    if p <= 0:
        return 0.
    if p >= 1:
        return np.pi
    return brentq(lambda a: cap(a)-p, 0., np.pi)


def recover_times(p):
    n = len(p)
    h = p.sum(axis=1, dtype=np.int64)-p.sum(axis=0, dtype=np.int64)
    r = (rankdata(h, method="average")-.5)/n
    C = p | p.T
    static = r * calibrate(float(C.sum())/(n*(n-1)), 4)
    b = round(n**(5/12))
    bins = np.floor(r*b).astype(int)
    count = np.bincount(bins, minlength=b)
    if min(count) == 0:
        raise ValueError("empty time stratum")
    i, j = np.nonzero(C)
    hits = np.bincount(bins[i]*b+bins[j], minlength=b*b).reshape(b,b)
    freq = hits/np.outer(count,count)
    # Fit signed differences between well-separated time strata. A linearly
    # varying conformal clock is a special case, with no prescribed endpoints.
    later, earlier = np.tril_indices(b, -int(np.ceil(b/5)))
    dt = np.array([inverse(v) for v in freq[later, earlier]])
    design = np.eye(b)[later] - np.eye(b)[earlier]
    y = np.linalg.lstsq(design, dt, rcond=None)[0]
    y = isotonic_regression(y).x
    mid = (np.arange(b)+.5)/b
    def clock(u):
        return np.interp(u, np.r_[0, mid, 1], np.r_[1.5*y[0]-.5*y[1], y, 1.5*y[-1]-.5*y[-2]])
    return C, static, clock(r), clock


def space(C, t):
    B = cap(np.minimum(np.abs(t[:,None]-t), np.pi))
    B *= -1.
    B += C
    vals, v = eigsh(B, k=4, which="LA", tol=1.e-9,
                    v0=np.random.default_rng(711).normal(size=len(t)))
    return unit_rows(v)


def excess(p, t, w, new):
    j,i = np.nonzero(p)
    d = np.arccos(np.clip(np.einsum("ij,ij->i", w[j], w[i]), -1., 1.))
    g = d-(t[j]-t[i])
    flags = (g > .5)
    return dict(max_gap=float(g.max()), false_flags=int((flags & ~new[j,i]).sum()),
                true_flags=int((flags & new[j,i]).sum()),
                max_is_new=bool(new[j[g.argmax()],i[g.argmax()]]))


def ratio(clock):
    a,b,c,d = clock(np.array([.15,.45,.55,.85]))
    return float(((b-a)/(d-c))**.25)


def trial(n, seed, expansion, relay):
    T = 2.1
    def true_time(r):
        if expansion == 1.:
            return T*r
        return T*np.log1p((expansion**4-1)*r)/(4*np.log(expansion))
    rng = np.random.default_rng(seed)
    t = true_time(rng.uniform(0,1,n))
    w = directions(rng,n,4)
    a,b = rng.choice(n, size=2, replace=False)
    t[a],t[b],w[b] = .4,1.7,-w[a]
    truth = cone(t,w,t,w)
    p = truth.copy()
    if relay:
        A = p[a].copy()
        D = p[:,b].copy()
        A[a] = D[b] = True
        p |= (D[:,None] & A)
    extra = p & ~truth
    C, sta, dyn, clock = recover_times(p)
    ws, wd = space(C, sta), space(C, dyn)
    def mae(y):
        return float(np.abs((y-y.mean())-(t-t.mean())).mean())
    return dict(n=n, seed=seed, ratio_endpoints=expansion, inserted=int(extra.sum()),
                true_scale_ratio=ratio(true_time), scale_ratio=ratio(clock),
                static_time_mae=mae(sta), dynamic_time_mae=mae(dyn),
                static=excess(p, sta, ws, extra), dynamic=excess(p, dyn, wd, extra))


if __name__ == "__main__":
    records = []
    for factor in (1., 1.5, 2., 2/3):
        for s in range(5):
            for link in (False, True):
                row = trial(4096, 980000+s, factor, link)
                print(row, flush=True)
                records.append(row)
    save(records, "intrinsic_cone_expansion")
