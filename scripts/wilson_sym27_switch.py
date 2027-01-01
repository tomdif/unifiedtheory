#!/usr/bin/env python3
"""Finite checks of the time exchange and flat bridges in WILSON_SYM27_SWITCH.

The binary enumeration checks the orientation at the wrap independently of
Haar and analyticity. The quaternion tests use pointwise SU(2) fields. No
simulation here estimates a Wilson spectral gap.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def binary_exchange(t=9):
    # A range-two interaction uses the angle at the starting site and
    # its two successors. A two-site common string before OR after the
    # cut suffices. Here we use the two sites after the cut.
    one = np.arange(2 ** (2*t), dtype=np.uint32)
    bits = ((one[:, None] >> np.arange(2*t, dtype=np.uint32)) & 1).astype(np.int8)
    x = bits.reshape(-1, 2, t)
    candidates = (1, 4, 7)
    def choose(a):
        first = np.full(len(a), t)
        for i in reversed(candidates):
            first[np.all(a[:, :, i:i+2] == 0, axis=(1, 2))] = i
        return first
    def change(a, where):
        return np.where(np.arange(t)[None, None, :] >= where[:, None, None],
                        a[:, ::-1], a)
    def hist(a):
        v = 4*a + 2*np.roll(a, -1, axis=-1) + np.roll(a, -2, axis=-1)
        return np.stack([np.sum(v == k, axis=(1, 2)) for k in range(8)], axis=1)

    where = choose(x)
    success = where < t
    y = change(x, where)
    assert np.array_equal(choose(y), where)
    assert np.array_equal(x, change(y, choose(y)))
    image = np.packbits(y[success].reshape(-1, 2*t), axis=1)
    assert len(np.unique(image, axis=0)) == int(success.sum())
    # Compare counts of each ordered length-three word, including every wrap.
    old_hist = hist(x[success])
    new_hist = hist(y[success].reshape(-1, 1, 2*t))
    assert np.array_equal(old_hist, new_hist)
    # Negative control. Closing the two lists WITHOUT swapping suffixes
    # should change some of the counts on the successful set.
    wrong = hist(x[success].reshape(-1, 1, 2*t))
    mismatches = int(np.count_nonzero(np.any(old_hist != wrong, axis=1)))
    assert mismatches > 0
    return dict(time=t, pairs=len(where), eligible=int(success.sum()),
                chosen=[int(np.count_nonzero(where == k)) for k in candidates],
                word_count_mismatches=0, inverse_failures=0,
                unswitched_word_count_mismatches=mismatches)


def norm(q):
    return np.linalg.norm(q, axis=-1)


def unit(v):
    return v / norm(v)[..., None]


def inv(q):
    return q * np.array([1., -1., -1., -1.])


def mul(a, b):
    a, b = np.broadcast_arrays(a, b)
    u, v = a[..., 1:], b[..., 1:]
    re = a[..., 0]*b[..., 0] - np.sum(u*v, axis=-1)
    im = a[..., :1]*v + b[..., :1]*u + np.cross(u, v)
    return np.concatenate((re[..., None], im), axis=-1)


def torus(axis, angles):
    return np.concatenate((np.cos(angles)[..., None],
                           np.sin(angles)[..., None]*axis), axis=-1)


def seam_field(m, windings):
    u = np.tile(ONE, (m, m, m, 3, 1))
    for d in range(3):
        i = [slice(None)] * 3
        i[d] = m-1
        u[(*i, d)] = windings[d]
    return u


def spatial_faces(u):
    ans = []
    for i, j in combinations(range(3), 2):
        a = mul(u[..., i, :], np.roll(u[..., j, :], -1, axis=i))
        b = mul(u[..., j, :], np.roll(u[..., i, :], -1, axis=j))
        ans.append(norm(a-b))
    return np.stack(ans, axis=-1)


def trial_field(rng, m, eps, kind):
    if kind == "ordinary":
        windings = torus(unit(rng.normal(size=3)), rng.uniform(-np.pi, np.pi, 3))
    else:
        # Near the center with nonparallel axes. The perpendicular
        # displacement can be of order sqrt(curvature).
        angles = np.array([np.pi, 0., -np.pi]) + (1. if kind == "central" else 90.)*eps**.5
        axes = unit(np.array([[1., 0., 0.], [1., 1e-5, 0.], [1., 0., 1e-5]])) \
            if kind == "project" else np.eye(3)
        windings = torus(axes, angles)
    u = seam_field(m, windings)
    u = mul(u, unit(ONE + eps*rng.normal(size=u.shape)))
    g = unit(rng.normal(size=(m, m, m, 4)))
    for d in range(3):
        u[..., d, :] = mul(mul(inv(g), u[..., d, :]), np.roll(g, -1, axis=d))
    return u


def fitted(u):
    m = len(u)
    f = float(spatial_faces(u).max())
    p = np.tile(ONE, (m, m, m, 1))
    w = np.tile(ONE, (3, 1))
    for x in product(range(m), repeat=3):
        if any(x):
            d = max(i for i in range(3) if x[i])
            y = list(x)
            y[d] -= 1
            p[x] = mul(p[tuple(y)], u[(*y, d)])
    for d in range(3):
        x = [0, 0, 0]
        for h in range(m):
            x[d] = h
            w[d] = mul(w[d], u[(*x, d)])
    v = np.stack([mul(mul(p, u[..., d, :]), np.roll(inv(p), -1, axis=d))
                  for d in range(3)], axis=-2)
    rearrange = float(norm(v - seam_field(m, w)).max())
    comm = max(float(norm(mul(w[i], w[j])-mul(w[j], w[i])))
               for i, j in combinations(range(3), 2))
    assert comm <= (m*m)*f + 1.e-12
    assert rearrange <= 4*m*m*f + 1.e-12
    axis = w[np.argmax(norm(w[:, 1:])), 1:]
    central = bool(norm(axis) <= m*np.sqrt(f))
    if central:
        a = np.array([0., 0., 1.])
        angle = np.where(w[:, 0] < 0., np.pi, 0.)
    else:
        a = unit(axis)
        angle = np.arctan2(w[:, 1:] @ a, w[:, 0])
    flat = seam_field(m, torus(a, angle))
    jump = float(norm(v-flat).max())
    assert jump <= 4*m*m*f + 3*m*np.sqrt(f) + 1.e-12
    assert spatial_faces(flat).max() < 2.e-14
    return (p, a, angle), dict(central=central, u=f, jump=jump,
                               comm_ratio=comm/(m*m*f), sort_ratio=rearrange/(m*m*f))


def bridge(rng, m, eps, kind, r=9):
    left, right = (trial_field(rng, m, eps, kind) for _ in range(2))
    (pl, al, xl), dl = fitted(left)
    (pr, ar, xr), dr = fitted(right)
    l = [seam_field(m, torus(al, xl*(q/r))) for q in range(r, -1, -1)]
    h = [seam_field(m, torus(ar, xr*(q/r))) for q in range(r+1)]
    chain = [left] + l + h + [right]
    times = [inv(pl)] + [np.broadcast_to(ONE, pl.shape)]*(len(chain)-3) + [pr]
    assert len(chain) == len(times)+1
    total = 0.
    for i, temporal in enumerate(times):
        faces = np.stack([norm(mul(chain[i][..., d, :], np.roll(temporal, -1, axis=d))
                              - mul(temporal, chain[i+1][..., d, :])) for d in range(3)])
        if i == 0 or i == len(times)-1:
            jump = dl["jump"] if i == 0 else dr["jump"]
            assert abs(faces.max()-jump) < 1.e-12
        else:
            assert faces.max() <= np.pi/r + 1.e-14
            assert spatial_faces(chain[i]).max() < 2.e-14
        total += float(np.sum(faces**2))
    # The estimates here count just the seam faces in the smooth part.
    bound = 3*m**3*(dl["jump"]**2+dr["jump"]**2) + 6*m*m*np.pi**2/r
    assert total <= bound + 1.e-11
    return [dl, dr], total/bound


def run():
    rng = np.random.default_rng(261223)
    cases, costs = [], []
    for m, eps, kind in product((3, 4, 6), (1.e-7, 1.e-10, 1.e-13),
                                ("ordinary", "central", "project")):
        rows, cost = bridge(rng, m, eps, kind)
        cases.extend(rows)
        costs.append(cost)
    rounded = sum(c["central"] for c in cases)
    assert 0 < rounded < len(cases)
    return dict(binary=binary_exchange(),
                su2=dict(bridges=len(costs), endpoints=len(cases),
                         rounded_to_center=rounded, projected=len(cases)-rounded,
                         max_commutator_over_m2u=max(d["comm_ratio"] for d in cases),
                         max_sort_over_m2u=max(d["sort_ratio"] for d in cases),
                         max_temporal_energy_over_bound=max(costs)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    report = json.dumps(run(), indent=2) + "\n"
    if args.save:
        (ROOT / "data" / "wilson_sym27_switch.json").write_text(report)
    print(report, end="")

