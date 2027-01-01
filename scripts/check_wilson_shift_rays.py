"""Wilson staple transport, finite identities only."""
import json
import math
from collections import Counter

import numpy as np
from scipy.special import ive

if not __debug__:
    raise RuntimeError("These checks require assertions.")

rng = np.random.default_rng(639692)
checks = Counter()


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3.e-9, rtol=3.e-10)


def unit(a):
    return a/np.linalg.norm(a, axis=-1, keepdims=True)


def ordered_check(origin, state, corrections):
    # Time is the leading array index, in a fixed temporal frame.
    L = len(state)
    m = len(corrections)
    ids = np.arange((m-1) % 2, L, 2)
    x = origin[(ids-m) % L]
    for j in range(1, m+1):
        times = ids-m+2*j
        z = prod(adj(origin[(times-1) % L]), origin[times % L])
        for u in range(1, j+1):
            z = prod(z, corrections[u-1][(times-u) % L])
        x = prod(x, z)
    close(x, state[ids])
    close(z, prod(adj(state[(ids-1) % L]), state[ids]))
    checks["ordered_endpoints"] += int(np.prod(x.shape[:-1]))


def prod(a, b):
    u, v = a[..., 1:], b[..., 1:]
    return np.concatenate((a[..., :1]*b[..., :1]-(u*v).sum(axis=-1, keepdims=True),
                           a[..., :1]*v+b[..., :1]*u+np.cross(u, v)), axis=-1)

def adj(a):
    return a*np.array([1., -1., -1., -1.])

def step(a, i):
    return np.roll(a, -1, axis=i)

def around(x, y, i, j):
    return prod(prod(y, step(x, j)), adj(step(y, i)))

def price(U):
    p = 0.
    for i in range(4):
        for j in range(i):
            x, y = U[i], U[j]
            p += (x*around(x, y, i, j)).sum()
    return p


def wilson_steps():
    L = 4
    t, *space = np.indices((L,)*4)
    coeffs = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    U = unit(rng.normal(size=(4,)+(L,)*4+(4,)))
    U[0] = [1., 0., 0., 0.]
    origin = U[1:].swapaxes(0, 1).copy()
    cost = price(U)
    corrections = []
    for phase in range(6):
        delta = np.zeros_like(U)
        delta[..., 0] = 1.
        for colors in coeffs:
            sel = np.zeros(U.shape[:-1], dtype=bool)
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                sel[i+1] = ((t % 2 == phase % 2) & ((space[j]+colors[j]) % 2 == 0)
                            & ((space[k]+colors[k]) % 2 == 1))
            h = np.zeros_like(U)
            for i in range(4):
                if not sel[i].any():
                    continue
                for j in range(4):
                    if i == j:
                        continue
                    x, y = U[i], U[j]
                    h[i] += around(x, y, i, j)
                    h[i] += np.roll(prod(prod(adj(y), x), step(y, i)), 1, axis=j)
            x, s = U[sel], unit(h[sel])
            left, right = np.roll(U, 1, axis=1)[sel], np.roll(U, -1, axis=1)[sel]
            r = prod(prod(s, adj(left)), s)
            close(r, 2*np.sum(s*left, axis=-1, keepdims=True)*s-left)
            delta[sel] = prod(adj(right), r)
            new = prod(prod(left, adj(x)), r)
            close(prod(prod(r, adj(new)), left), x)
            oldbond = prod(adj(x), right)
            prior = prod(adj(left), x)
            close(prod(adj(left), new), prod(oldbond, delta[sel]))
            close(prod(adj(new), right),
                  prod(prod(adj(delta[sel]), adj(oldbond)), prod(prior, oldbond)))
            U[sel] = new
            close(cost, price(U))
            checks["four_dimensional_updates"] += len(x)
        corrections.append(delta[1:].swapaxes(0, 1))
        ordered_check(origin, U[1:].swapaxes(0, 1), corrections)


def cylinder():
    L = 50
    x = unit(rng.normal(size=(L, 5, 4)))
    origin = x.copy()
    unity = np.zeros_like(x)
    unity[..., 0] = 1.
    for m in range(1, 13):
        ids = np.arange((m-1) % 2, L, 2)
        left, right = x[ids-1], x[(ids+1) % L]
        s = unit(left+right)
        close(prod(prod(s, adj(left)), s), right)
        x[ids] = prod(prod(left, adj(x[ids])), right)
        ordered_check(origin, x, [unity]*m)
        for original in range(50):
            times = set(range(24-m+1, 24+m, 2))
            count = (len(times ^ set(range(24-m, original)))
                     if original >= 24-m else 24-original)
            expected = (abs(original-24) if abs(original-24) >= m
                        else m+((original-24+m) % 2))
            assert count == expected
            checks["relative_exponents"] += 1


def sums():
    rows = []
    for b, theta in ((1., 1.5), (.75, 2.), (1.25, 1.)):
        mu = 1.5*b/theta
        a = .25
        target = (1+4*mu*a)*math.exp(-4*mu*a)
        for D, P in ((16, 32), (64, 128), (256, 512)):
            q = ive(2, theta*D*D)/ive(1, theta*D*D)
            mu_D = -D*round(b*D)*math.log(q)
            assert abs(mu_D/mu-1.) < .01
            N, k = (D*P//2-1)//2, math.ceil(a*D)
            offset = np.arange(N+1)
            # These are the leading geometric sums, without endpoint weights.
            mult = 2*(N+1-offset)
            mult[0] = N+1
            scale = -2*mu_D/D
            num = mult @ np.exp(scale*np.maximum(offset, 2*k))
            den = mult @ np.exp(scale*offset)
            if P == 512:
                assert abs(num/den-target) < .005
            checks["geometric_limits"] += 1
            rows.append([b, theta, D, P, round(mu_D, 7), round(num/den, 7),
                         round(target, 7)])
    return rows


if __name__ == "__main__":
    wilson_steps()
    cylinder()
    rows = sums()
    print(json.dumps(dict(scope="Finite algebra and control asymptotics only.",
                          checks=dict(checks), b_theta_D_P_gap_geometricRatio_limit=rows),
                     sort_keys=True, indent=2))
