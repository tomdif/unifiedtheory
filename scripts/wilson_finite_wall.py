#!/usr/bin/env python3
"""Checks of the discrete separator in WILSON_FINITE_WALL.md."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import exp, factorial, floor, log, sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def tree():
    rows = []
    for n in (4, 5, 6, 9, 12):
        sites = list(product(range(n), repeat=3))
        fixed, free, predictions = set(), set(), []
        for x in sites:
            for axis in range(3):
                if not any(x[:axis]):
                    (free if x[axis] == n-1 else fixed).add((x, axis))
                else:
                    step = next(i for i in range(axis) if x[i])
                    y = tuple(t-(step == i) for i, t in enumerate(x))
                    predictions.append((step, x, y, axis))
        # Use the spatial faces in the actual decoding order.
        known = fixed | free
        seen = set()
        for step, x, y, axis in sorted(predictions, key=lambda a: (-a[0], a[1])):
            z = tuple((t+(axis == i)) % n for i, t in enumerate(y))
            assert (y, step) in fixed and (z, step) in fixed and (y, axis) in known
            assert (x, axis) not in known
            face = (y, step, axis)
            assert face not in seen
            known.add((x, axis))
            seen.add(face)
        assert len(known) == 3*n**3 and len(fixed) == n**3-1 and len(free) == n*n+n+1
        rows.append(dict(n=n, tree=len(fixed), exceptions=len(free), predictors=len(seen)))
    return rows


def cells():
    count = 0
    powers = 0
    for x0, y0 in product(range(-13, 14), repeat=2):
        x, y = Q(x0, 5), Q(y0, 6)
        i, j = floor(x), floor(y)
        u, v = x-i, y-j
        assert x*y-u*v == i*j+j*u+i*v
        for r in range(7):
            assert (u*v)**r/factorial(r) == u**r*v**r/factorial(r)
            powers += 1
        count += 1
    # Integrate asymmetric features in a one-component kinetic kernel.
    grid = np.linspace(-2.4, 2.4, 15)
    keys = np.floor(grid)
    rem = grid-keys
    full = np.exp(np.outer(grid, grid))
    built = np.zeros_like(full)
    for i, j in product(np.unique(keys), repeat=2):
        for r in range(20):
            a = (keys == i)*np.exp(j*rem)*rem**r
            c = (keys == j)*np.exp(i*rem)*rem**r
            built += np.outer(a, c)*(exp(i*j)/factorial(r))
    assert np.max(np.abs(built/full-1)) < 1e-12
    return dict(cell_pairs=count, exact_powers=powers, rank_one_grid=grid.size)


def bridge():
    count = 0
    alpha = Q(1, 128)
    for k in range(-512, 513):
        t = Q(k, 512)
        d = 1-t*t
        hmin = 1-alpha*alpha*d
        assert hmin > 0 and hmin**2*(1+alpha*alpha*d) <= 1
        cost = (1+t)*(1-hmin)-alpha*hmin*d+16*alpha**2*d
        assert cost <= -d/512
        count += 1
    rng = np.random.default_rng(20485)
    rounded = 0
    for b in (1, 4, 100, 1e5):
        for _ in range(128):
            x, y = rng.normal(size=(2, 4))
            x /= np.linalg.norm(x)
            y /= np.linalg.norm(y)
            for v in (x, -x, y, -y):
                i, j = np.floor(sqrt(b)*x), np.floor(sqrt(b)*v)
                residual = min((i-j)@(i-j), (i+j)@(i+j))
                assert residual <= 4*b*(1-(x@v)**2)+32+1e-7
                rounded += 1
    assert 30+3*log(64) < 44 and 9+3*log(64) < 22
    for a in (Q(1, 100), 1, 3, 1000):
        high = 2*(2*a+100)
        extra = 96+2048*(2*high+2*a+32)
        assert 92-high/2 <= -2*a-8
        assert 22+2*high-Q(extra-96, 2048) <= -2*a-9
        assert 21-extra <= -2*a-9
    return dict(scalar_checks=count, rounded_quaternions=rounded, budget_cases=4)

def rings():
    rng = np.random.default_rng(1186)
    total = comparisons = 0
    for n in (3, 5, 7):
        # Different left and right label factors, exactly symmetric positive transfer.
        a = rng.random((n, n))+np.eye(n)
        b = rng.random((n, n))
        c = a @ (np.eye(n)+b.T @ b)
        k = a @ c.T
        c /= np.linalg.eigvalsh(k)[-1]
        k = a @ c.T
        lam, u = np.linalg.eigh(k)
        assert lam[0] > 0
        g = a.T @ a

        def power(h):
            return np.linalg.matrix_power(k, h)

        for t in (6, 8, 12, 16, 18):
            z = np.trace(power(t))
            prob = np.diag(power(t))/z
            arc = c.T @ power(t//2-2) @ c
            labels = np.einsum("ij,kl,jk,li->ijkl", g, g, arc, arc)/z
            assert abs(labels.sum()-1) < 1e-11
            # Given both labels the middle cut is independent of the exterior.
            decoder = a[:, :, None]*a[:, None, :]/g
            true = power(t//2)**2/z
            raw = np.einsum("xij,ykl,ijkl->xy", decoder, decoder, labels)
            assert np.max(np.abs(true-raw)) < 1e-11
            sv = np.linalg.svd(np.sqrt(labels.reshape(n*n, n*n)), compute_uv=False)
            for m in (2, 3, 5):
                recorded = -log(np.sum(sv**(2*m)))/m
                original = log(z)-log(np.sum(lam**(m*t)))/m
                assert recorded >= original-1e-12
                if t >= 16:
                    assert recorded <= original+64/t*log(sum(lam**(t//8)))+1e-12
                comparisons += 1
            for f in (rng.normal(size=n), np.arange(n) == 1, 1e3*(np.arange(n) == n-1)):
                f = f-f @ prob
                f /= sqrt((f*f) @ prob)
                phi = np.einsum("x,xij->ij", f, decoder)
                assert abs(np.sum(phi*labels.sum(axis=(2, 3)))) < 1e-11
                pred = np.sum(phi**2 * labels.sum(axis=(2, 3)))
                ins = c @ (phi*g) @ c.T
                assert np.max(np.abs(ins-k @ np.diag(f) @ k)) < 1e-11
                weights = (u.T @ np.diag(f) @ u)**2 * lam[None, :]**t/z
                energy = np.log(lam[None, :]/lam[:, None])
                cost = np.sum(weights*np.exp(-2*energy))
                assert abs(cost-np.trace(ins.T @ ins @ power(t-4))/z) < 1e-11
                assert cost <= pred+1e-11
                for theta in (-1, 0, 0.05, 0.5, 1):
                    assert weights[energy <= theta].sum() <= exp(2*theta)*pred+1e-11
                total += 1
    return dict(readings=total, signed_bands=5*total, pressure_comparisons=comparisons,
                tolerance="1e-11")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Scalar, geometric and finite transfer examples only.",
                  tree=tree(), cells=cells(), bridge=bridge(), rings=rings())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_finite_wall.json").write_text(result)
    print(result, end="")
