"""Finite checks for WILSON_RAY_CORRECTIONS.md. No equilibrium simulation."""

import json
import math
from collections import Counter

import numpy as np
from scipy.integrate import quad

from check_wilson_shift_rays import adj, around, price, prod, step, unit

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

rng = np.random.default_rng(428819)
counts = Counter()
L = 8
indices = np.indices((L, L, L))
colors = [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)]
identity = np.eye(4)[0]


def norm(a):
    return np.linalg.norm(a, axis=-1)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2.e-9, rtol=2.e-11)


def masks(z):
    out = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        out.append(((indices[j]+z[j]) % 2 == 0) &
                   ((indices[k]+z[k]) % 2 == 1))
    return np.stack(out)


mask = [masks(z) for z in colors]
rows = []
for direction, group in enumerate(mask[0]):
    a = np.moveaxis(group, direction, -1)
    assert (a == a[..., :1]).all()
    rows.append(a[..., 0].sum())
assert sum(rows) == 3*L**2//4
assert np.all(np.sum(mask, axis=0) == 1)
counts["first_color_rows"] = int(sum(rows))


def row_at(U, time):
    return U[1:, time][mask[0]]


def all_staples(U):
    out = np.zeros_like(U[1:])
    for i in range(1, 4):
        x = U[i]
        for j in range(4):
            if i == j:
                continue
            y = U[j]
            forward = around(x, y, i, j)
            backward = np.roll(prod(prod(adj(y), x), step(y, i)), 1, axis=j)
            out[i-1] += forward + backward
    return out


def phi(fields, r):
    a, h, left = fields
    s = unit(h+r)
    return prod(a, 2*(s*left).sum(axis=-1, keepdims=True)*s-left)


def free_links(U, m):
    t = L-1-m
    y = row_at(U, t-m)
    for tick in range(t-m+1, t+m, 2):
        y = prod(y, prod(adj(row_at(U, tick)), row_at(U, tick+1)))
    return y


def trajectory(initial, steps=3):
    U = initial.copy()
    base = price(U)
    out = []
    H0 = all_staples(U)[:, -1][mask[0]]
    for i in range(1, steps+1):
        t = L-1-i
        assert t-i >= 0 and (t+i) % 2 == 1
        for color, group in enumerate(mask):
            H = all_staples(U)
            if color == 0:
                x = row_at(U, t)
                left = row_at(U, t-1)
                right = row_at(U, t+1)
                fields = (prod(left, adj(x)), H[:, t][group]-right, left)
                expect = phi(fields, right)
            active = group[:, None] & (np.arange(L)[None, :, None, None, None] % 2
                                       == (i-1) % 2)
            x = U[1:][active]
            left = np.roll(U[1:], 1, axis=1)[active]
            s = unit(H[active])
            U[1:][active] = prod(prod(left, adj(x)), prod(prod(s, adj(left)), s))
            close(price(U), base)
            counts["stationary_map_algebra"] += len(x)
        new = row_at(U, t)
        close(new, expect)
        out.append((fields, new))
    return H0, out


def frontier_checks(aligned):
    raw = rng.normal(size=(4, L, L, L, L, 4))
    U = unit(identity+.012*raw if aligned else raw)
    U[0] = identity
    W = U.copy()
    W[1:, -1][mask[0]] = unit(rng.normal(size=row_at(U, -1).shape))
    H0, a = trajectory(U)
    H1, b = trajectory(W)
    close(H0, H1)
    z, w = row_at(U, -1), row_at(W, -1)
    begin = norm(z-w)
    stretch = np.ones_like(begin)
    z0 = unit(H0)
    z1 = unit(z0+.002*rng.normal(size=z0.shape))
    local = norm(z0-z1)
    for m, ((f, x), (g, y)) in enumerate(zip(a, b), 1):
        for first, second in zip(f, g):
            close(first, second)
        close(x, phi(f, z))
        close(y, phi(f, w))
        factor = 2/norm(f[1]+z)
        stretch *= factor
        assert np.all(norm(x-y) <= norm(z-w)*factor+1.e-11)
        assert np.all(norm(x-y) <= begin*stretch+1.e-11)
        v, vv = free_links(U, m), free_links(W, m)
        close(prod(v, adj(row_at(U, -1))), prod(vv, adj(row_at(W, -1))))
        counts["diagonal_edges"] += len(x)
        if aligned:
            assert np.all(stretch <= (4/9)**m)
            assert np.all(norm(x-y) <= (.8*(36/65)**(m-1))*begin+1.e-11)
            z0, z1 = phi(f, z0), phi(f, z1)
            near = 3**m*norm(z0-z1)/local
            assert np.all((.98 < near) & (near < 1.02))
            R = unit(rng.normal(size=x.shape))
            r, s = prod(prod(adj(x), R), v), prod(prod(adj(y), R), vv)
            assert np.all(norm(r-s) >= .2*begin-1.e-11)
            assert np.all(norm(r-s) <= 1.8*begin+1.e-11)
            counts["aligned_metric_edges"] += len(x)
        z, w = x, y


def traces():
    for _ in range(32):
        U, V = unit(rng.normal(size=(2, 6, 4)))
        left, right = identity.copy(), identity.copy()
        transform = np.eye(4)
        for u, v in zip(U, V):
            left, right = prod(left, u), prod(right, v)
            transform = prod(prod(adj(u), transform), v)
        close(transform, prod(prod(adj(left), np.eye(4)), right))
        close(np.trace(transform), 4*left[0]*right[0])
        counts["trace_products"] += 1


def cap_spectra():
    for a in (.02, .15, .5, 1.):
        for l in (2, 3, 4, 12, 28, 50, 131):
            value = (math.sin((l-1)*a)/(l-1)-math.sin((l+1)*a)/(l+1))
            value /= l*(a-.5*math.sin(2*a))
            check = quad(lambda x: math.sin(l*x)*math.sin(x)/l, 0, a,
                         epsabs=1.e-15)[0]/quad(lambda x: math.sin(x)**2, 0, a)[0]
            close(value, check)
            assert abs(value) <= 1-.01*min(1, (l*a)**2)
            assert abs(value) <= 4/(l*a)
            counts["cap_spectra"] += 1


def aligned_control():
    """Independent input tilts and exactly aligned known staples, a toy control."""
    records = []
    for m, beta in ((3, 4), (6, 8), (9, 12)):
        def weight(angle):
            return math.sin(angle)**2*math.exp(-12*beta*math.sin(angle/2)**2)

        def scaled_loss(angle):
            u = angle
            for _ in range(m):
                u = 2*math.atan2(math.sin(u), 5+math.cos(u))
            return 2*math.sin(u/2)**2*9**m*weight(angle)

        step = quad(scaled_loss, 0, math.pi, epsabs=1.e-14)[0]
        step /= quad(weight, 0, math.pi, epsabs=1.e-14)[0]*9**m
        for length in (9**(m-1)*beta, 9**m*beta, 9**(m+1)*beta):
            z = length/(beta*9**m)
            variance = -math.expm1(2*length*math.log1p(-step))
            assert abs(variance+math.exp(-z/2)-1.) < .025
            records.append([m, beta, length, round(z, 6), round(variance, 8)])
    return records


if __name__ == "__main__":
    frontier_checks(False)
    frontier_checks(True)
    traces()
    cap_spectra()
    print(json.dumps(dict(scope="Finite algebra plus an aligned control, no Wilson sampling.",
                          checks=dict(counts),
                          aligned_control_m_beta_row_length_z_variance=aligned_control()),
                     sort_keys=True, indent=2))
