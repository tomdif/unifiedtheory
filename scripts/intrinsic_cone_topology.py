#!/usr/bin/env python3
"""Challenge the sphere fit with equal-density three-tori and five-spheres.

Both have six leading spatial functions. No coordinates or times are supplied
to identify(). Report abstentions alongside successful fits.
"""
import itertools
from intrinsic_light_cone import (
    np, spectrum, infer_dimension, calibrate, unit_rows, repair, extend, cone,
    assert_valid, sample, save, stats, joint_benchmark, dim_info
)


def periodic(tnew, xnew, told, xold):
    sd = np.zeros((len(tnew), len(told)))
    for j in range(3):
        delta = np.abs(xnew[:, j, None] - xold[:, j])
        sd += np.minimum(delta, 2*np.pi-delta)**2
    dt = tnew[:, None] - told
    return (dt > 0) & (sd < dt*dt)


def torus(n, T, seed):
    rng = np.random.default_rng(seed)
    t = rng.uniform(0, T, n)
    x = rng.uniform(-np.pi, np.pi, (n, 3))
    return periodic(t, x, t, x), t, x


def quadratic_test(w):
    # Frobenius-orthonormal basis of the symmetric matrices on R^6.
    a, b = np.triu_indices(6)
    X = w[:, a]*w[:, b]*np.where(a == b, 1, np.sqrt(2.))
    e, v = np.linalg.eigh((X.T @ X)*24/len(w))
    forms = np.zeros((2, 6, 6))
    forms[:, a, b] = v[:, :2].T/np.where(a == b, 1, np.sqrt(2.))
    forms[:, b, a] = forms[:, a, b]
    return e, forms


def split_planes(w, forms, rng):
    # Choose a generic linear combination of the two weakest quadrics.
    # Optimize separation of the three two-dimensional spaces on a shifted grid.
    best = -np.inf
    for theta in (np.arange(32)+rng.random())*np.pi/32:
        lam, U = np.linalg.eigh(np.cos(theta)*forms[0]+np.sin(theta)*forms[1])
        gap = min(lam[2]-lam[1], lam[4]-lam[3])
        if gap > best:
            best, Q = gap, U
    v = w @ Q
    return np.arctan2(v[:, 1::2], v[:, ::2]), float(best)


def identify(p, rng):
    r, f, vals, vec = spectrum(p)
    d = infer_dimension(vals, len(p))
    res = dict(detected=d, density=f, **dim_info(vals))
    if d != 6:
        return "unresolved", res, None
    w = unit_rows(vec[:, :6])
    e, forms = quadratic_test(w)
    res["quadratic_spectrum"] = e.tolist()
    if e[0] > .4:
        T = calibrate(f, 6)
        return "sphere5", res, (T, T*r, w, vals)
    if e[1] < .4 < e[2]:
        T = min(np.pi, (60*np.pi**2*f)**(1/3))
        x, res["plane_gap"] = split_planes(w, forms, rng)
        return "torus3", res, (T, T*r, x, vals)
    return "unresolved", res, None


def periodic_extend(past, model, m, rng):
    T, t, x, _ = model
    q = T*(1 + (np.arange(m)+.5)/len(past))
    v = rng.uniform(-np.pi, np.pi, (m, 3))
    raw = periodic(q, v, t, x)
    packed = np.packbits(past, axis=1)
    cross = np.array([repair(packed, row) for row in raw])
    late = periodic(q, v, q, v)
    return q, v, raw, cross, late


def align_torus(x, y, v):
    # Evaluation only. Align by a signed permutation and three translations.
    best = -np.inf
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product([-1, 1], repeat=3):
            z = x[:, perm]*signs
            mean = np.exp(1j*(y-z)).mean(axis=0)
            score = np.abs(mean).sum()
            if score > best:
                best = score
                shift = np.angle(mean)
                aligned = np.angle(np.exp(1j*(v[:, perm]*signs+shift)))
                errors = np.angle(np.exp(1j*(y-z-shift)))
    return aligned, float(np.linalg.norm(errors, axis=1).mean())


def trial(kind, n, seed):
    T = 3. if kind == "torus3" else calibrate(27/(60*np.pi**2), 6)
    p, t, w = torus(n, T, seed) if kind == "torus3" else sample(n, T, 6, seed)
    label, res, model = identify(p, np.random.default_rng(seed+1000))
    res.update(n=n, seed=seed, actual=kind, T=T, inferred=label)
    if model is None:
        return res
    est, th, wh, _ = model
    m = n//2
    op = periodic_extend if label == "torus3" else extend
    q, v, raw, pred, late = op(p, model, m, np.random.default_rng(seed+10000))
    assert_valid(p, pred, late)
    # Metrics below use the hidden geometry, after the extension has been built.
    rng = np.random.default_rng(seed+20000)
    order = np.argsort(th)
    perm = np.arange(n)
    for inds in np.array_split(order, 32):
        perm[inds] = rng.permutation(inds)
    control = pred[:, perm]
    tor = kind == "torus3"
    res.update(estimate=est, invalid_transitive_triples=0,
               independent_joint=joint_benchmark(t, w, T, .5, pred, control, rng,
                                                periodic if tor else None))
    if label != kind:
        return res
    times = np.sort(rng.uniform(T, T*1.5, m))
    if tor:
        aligned, error = align_torus(wh, w, v)
        truth = periodic(times, aligned, t, w)
        new = periodic(times, aligned, times, aligned)
    else:
        U, _, Vh = np.linalg.svd(wh.T @ w)
        rot = U @ Vh
        error = float(np.arccos(np.clip(((wh @ rot)*w).sum(axis=1), -1, 1)).mean())
        truth = cone(times, v @ rot, t, w)
        new = cone(times, v @ rot, times, v @ rot)
    tri = np.tril_indices(m, -1)
    res.update(mean_geodesic_error=error, raw=stats(truth, raw), projected=stats(truth, pred),
               matched_shuffle=stats(truth, control), new_pairs=stats(new[tri], late[tri]))
    return res


if __name__ == "__main__":
    rows = []
    for n in (1024, 2048, 4096):
        for idx, label in enumerate(("sphere5","torus3")):
            for i in range(5):
                r = trial(label, n, 301000+n+100*idx+i)
                print(n, r["seed"], label, r["inferred"], r.get("projected", {}).get("error"),
                      flush=True)
                rows.append(r)
    save(dict(reference_fraction=27/(60*np.pi**2), records=rows), "intrinsic_cone_topology")
