"""Independent finite checks of the open Coulomb chart and its derivative.

The finite comparison projections are on a larger periodic grid.  The
analytic Wilson estimates in WILSON_COULOMB_BOX_LAW.md are separate.
"""

import argparse
import itertools as it
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import solve


def grid(m):
    vertices = list(it.product(range(m + 1), repeat=4))
    vid = {x: i for i, x in enumerate(vertices)}
    axes = list(range(4))
    step = np.eye(4, dtype=int)
    links = [(x, i) for x in vertices for i in axes if x[i] < m]
    lid = {e: i for i, e in enumerate(links)}
    faces = [
        (x, i, j) for x in vertices for i, j in it.combinations(axes, 2) if x[i] < m and x[j] < m
    ]
    D = np.zeros((len(links), len(vertices)))
    d = np.zeros((len(faces), len(links)))
    for k, (x, i) in enumerate(links):
        D[k, vid[x]] = -1
        D[k, vid[tuple(x + step[i])]] = 1
    for k, (x, i, j) in enumerate(faces):
        d[k, lid[x, i]] = 1
        d[k, lid[tuple(x + step[i]), j]] = 1
        d[k, lid[tuple(x + step[j]), i]] = -1
        d[k, lid[x, j]] = -1
    assert np.all(d @ D == 0)
    J = solve(D.T @ D + 1 / len(vertices), D.T, assume_a="pos")
    H = solve(D @ D.T + d.T @ d, d.T, assume_a="pos")
    return vertices, links, faces, D, d, J, H


def periodic_green(n):
    w = 4 * np.sin(np.arange(n) * np.pi / n) ** 2
    lap = sum(np.ix_(w, w, w, w))
    lap[(0,) * 4] = np.inf
    return np.fft.ifftn(1 / lap).real


def image_inverse(items, m, green):
    # Images of all positive k-cells on the doubled grid.
    points = np.asarray([x[0] for x in items])
    comp = np.array([sum(1 << i for i in x[1:]) for x in items])
    n = 2 * (m + 1)
    out = np.zeros((len(items), len(items)))
    for k in np.unique(comp):
        ii = np.nonzero(comp == k)[0]
        p = points[ii]
        odd = np.array([(k >> i) & 1 for i in range(4)])
        acc = 0
        for mask in it.product((0, 1), repeat=4):
            q = np.where(mask, n - 1 - p - odd, p)
            diff = p[:, None] - q[None, :]
            acc = acc + (-1) ** int(odd @ mask) * green[tuple(np.moveaxis(diff, -1, 0))]
        out[np.ix_(ii, ii)] = acc
    return out


def compressed_projection(links, d, n):
    # On the torus the operator is d G d*. Only link slots in this
    # open cube occur on the boundary of its internal faces.
    G = periodic_green(n)
    p = np.asarray([x[0] for x in links])
    a = np.asarray([x[1] for x in links])
    diff = p[:, None] - p[None, :]
    S = G[tuple(np.moveaxis(diff, -1, 0))] * (a[:, None] == a[None, :])
    return d @ S @ d.T


def linear(m):
    v, e, p, D, d, J, H = grid(m)
    G = periodic_green(2 * (m + 1))
    A = image_inverse([(x,) for x in v], m, G)
    F = image_inverse(p, m, G)
    C = compressed_projection(e, d, 4 * (m + 1))
    lam = np.linalg.eigvalsh(C)
    rank = len(e) - len(v) + 1
    assert len(lam[lam > 1e-9]) == rank
    assert lam[-rank] > 0.1 and lam[-1] < 1 + 1e-10
    gaps = [
        A @ D.T - J,
        d.T @ F - H,
        H @ d + D @ J - np.eye(len(e)),
        d @ H @ C - C,
        D.T @ H,
        d @ H @ d - d,
    ]
    err = max(float(np.max(abs(g))) for g in gaps)
    assert err < 1e-10
    return dict(
        m=m,
        vertices=len(v),
        links=len(e),
        faces=len(p),
        rank=rank,
        projection_min=round(float(lam[-rank]), 10),
        max_error=err,
    )


def prod(g, h):
    w = g[..., :1] * h[..., :1] - (g[..., 1:] * h[..., 1:]).sum(axis=-1, keepdims=True)
    a = g[..., :1] * h[..., 1:] + g[..., 1:] * h[..., :1] + np.cross(g[..., 1:], h[..., 1:])
    return np.concatenate((w, a), axis=-1)


def conj(g):
    return g * np.array([1.0, -1.0, -1.0, -1.0])


def expq(x):
    w = np.linalg.norm(x, axis=-1, keepdims=True)
    return np.concatenate((np.cos(w), x * np.sinc(w / np.pi)), axis=-1)


def logq(g):
    r = np.linalg.norm(g[..., 1:], axis=-1, keepdims=True)
    return g[..., 1:] / np.sinc(np.arctan2(r, g[..., :1]) / np.pi)


def rotate(g, h):
    a = np.zeros_like(g)
    a[..., 1:] = h
    return prod(prod(g, a), conj(g))[..., 1:]


def cross_matrix(a):
    i, j, k = np.moveaxis(a, -1, 0)
    z = i * 0
    return np.stack((z, -k, j, k, z, -i, -j, i, z), axis=-1).reshape(a.shape[:-1] + (3, 3))


def nonlinear(m):
    v, e, p, D, d, J, H = grid(m)
    rng = np.random.default_rng(1739081 + m)
    a = (np.eye(len(e)) - D @ J) @ rng.normal(size=(len(e), 3))
    assert np.max(abs(D.T @ a)) < 1e-12
    lo = D.argmin(axis=1)
    hi = D.argmax(axis=1)
    g = expq(rng.normal(size=(len(v), 3)))
    h = rng.normal(size=(len(e), 3))
    u = rotate(g[lo], h)
    E = np.eye(3)
    results = []
    for B in [16, 32, 64, 128]:
        raw = prod(prod(conj(g[lo]), expq(a / B)), g[hi])

        # Arbitrary raw tangent, with independent nonlinear correction
        # in a mean-zero vertex chart at the given representative.
        def read(t):
            w = prod(expq(t * h / B), raw)
            w = prod(prod(g[lo], w), conj(g[hi]))
            z = np.zeros((len(v), 3))
            for _ in range(100):
                G = expq(z / B)
                out = B * logq(prod(prod(G[lo], w), conj(G[hi])))
                if np.max(abs(D.T @ out)) < 5e-13:
                    return out, z
                z += J @ out
            raise ValueError("nonlinear gauge solve did not converge")

        eps = 2e-5
        ap, zp = read(eps)
        am, zm = read(-eps)
        az = (ap - am) / (2 * eps)
        zz = (zp - zm) / (2 * eps)
        # Exact infinitesimal log derivative from a second implementation.
        x = a / B
        theta = np.linalg.norm(x, axis=1)
        proj = a / np.linalg.norm(a, axis=1)[:, None]
        radial = (theta / np.tan(theta))[:, None, None]
        sym = radial * E + (1 - radial) * (proj[:, :, None] * proj[:, None, :])
        left = sym - cross_matrix(x)
        right = sym + cross_matrix(x)
        W = np.zeros((len(e), 3, len(v), 3))
        W[np.arange(len(e)), :, lo, :] = left
        W[np.arange(len(e)), :, hi, :] = -right
        W = W.reshape(3 * len(e), 3 * len(v))
        K = np.kron(J, E)
        direct = np.einsum("eij,ej->ei", left, u)
        A = K @ W - np.kron(np.ones((len(v), len(v))) / len(v), E)
        lift = -solve(A, K)
        z = (lift @ direct.ravel()).reshape(len(v), 3)
        exact = direct + (W @ z.ravel()).reshape(len(e), 3)
        err = max(
            float(np.max(abs(az - exact))),
            float(np.max(abs(zz - z))),
            float(np.max(abs(d @ (az - exact)))),
        )
        assert err < 2e-7
        # Contract all color derivatives of their own moving frames.
        # Here the raw orthonormal basis is chosen at the current frame.
        slot = lift.reshape(len(v), 3, len(e), 3)[lo, :, np.arange(len(e)), :] @ left
        div = (2 / B) * np.cross(slot.transpose(0, 2, 1), E).sum(axis=1)
        flat = (2 / B) * np.cross(J[lo, np.arange(len(e))][:, None, None] * E, E).sum(axis=1)
        assert np.all(flat == 0)
        scale_div = float(np.max(abs(div)) * B**2)
        err_curl = float(np.max(abs(d @ (exact - u))) * B)
        assert scale_div < 10 and err_curl < 200
        # A right inverse of the derivative in the exact subspace.
        a1 = H @ rng.normal(size=(len(p), 3))
        F = np.linalg.solve(left, a1[..., None])[..., 0]
        z1 = lift @ np.einsum("eij,ej->ei", left, F).ravel()
        assert np.max(abs(z1)) < 1e-11
        results.append(
            dict(B=B, difference_error=err, scaled_divergence=scale_div, scaled_curl_error=err_curl)
        )
    return dict(m=m, tests=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    obj = dict(linear=[linear(m) for m in (1, 2, 3)], nonlinear=[nonlinear(m) for m in (1, 2)])
    text = json.dumps(obj, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
