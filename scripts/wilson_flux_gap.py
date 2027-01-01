#!/usr/bin/env python3
"""Checks for WILSON_FLUX_GAP.md. Read-only unless --write is supplied.

The finite matrices sample raw Wilson kernels on two links with the
remaining links frozen. They test the algebra, not a physical spectrum.
"""
import argparse
import itertools
import json
import math
import os
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np

OUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_flux_gap.json'


def square_flips(n=6):
    """Count sign-reversed spatial plaquettes for two incident links."""
    origin = (0, 0, 0)
    selected = [(origin, k) for k in (0, 1)]
    counts = [0] * 4

    def step(x, i):
        return tuple((c + int(i == j)) % n for j, c in enumerate(x))

    for x in itertools.product(range(n), repeat=3):
        for i, j in itertools.combinations(range(3), 2):
            sides = [(x, i), (step(x, i), j), (step(x, j), i), (x, j)]
            for mask in range(4):
                counts[mask] += sum((mask >> k) & 1 for k, e in enumerate(selected)
                                    if e in sides) % 2
    assert counts == [0, 4, 4, 6]
    return counts


def eigenvalues(a):
    return np.linalg.eigvalsh(a)[::-1]


def norm(a):
    return float(np.linalg.norm(a, ord=2))


def check(b):
    # Sample eight pairs of SU(2) unit quaternions plus their independent signs.
    rand = np.random.default_rng(86401)
    y = rand.normal(size=(8, 2, 4))
    y[0] = 0
    y[:, :, 0] = 2
    y /= np.linalg.norm(y, axis=2)[:, :, None]
    signs = np.array([[(-1) ** ((k >> i) & 1) for i in range(2)] for k in range(4)])
    u = (y[None] * signs[:, None, :, None]).reshape(-1, 2, 4)
    # Three unshared faces per selected edge. On the common face the
    # real part of U_1 U_2^{-1} equals the quaternion inner product.
    energy = 3 * (2 - u[:, :, 0].sum(axis=1)) + 1 - (u[:, 0] * u[:, 1]).sum(axis=1)
    kinetic = 2 - np.einsum('iak,jak->ij', u, u)
    k = np.exp(-b * (kinetic + (energy[:, None] + energy[None, :]) / 2))
    vals, vecs = np.linalg.eigh(k)
    assert vals[0] > -1e-13
    p = k / vals[-1]
    root = (vecs * np.sqrt(np.maximum(0, vals) / vals[-1])) @ vecs.T
    ds = [np.eye(len(k))[np.arange(len(k)) ^ (8 * j)] for j in range(4)]
    q = sum(d @ p @ d for d in ds) / 4
    eps = sum(norm(root @ d @ root) for d in ds[1:])
    eta = sum(norm(p @ d @ p) for d in ds[1:])
    rho = eta + (2 + eps) * eps ** 2
    assert 1 - (1 + rho)/4 - 1e-12 <= norm(p - q) <= .75 + 1e-12
    for d in ds[1:3]:
        assert norm(p @ d - d @ p) >= 1 - eta - 1e-12
    projected = np.zeros_like(q)
    tops = []
    max_error = max_algebra = 0.
    for s in signs:
        pi = (ds[0] + s[0] * ds[1]) @ (ds[0] + s[1] * ds[2]) / 4
        projected += pi @ p @ pi
        block = 4 * pi @ p @ pi
        g = 4 * root @ pi @ root
        l, mu = eigenvalues(p), eigenvalues(g)
        tops.append(float(mu[0]))
        max_algebra = max(max_algebra, float(np.max(np.abs(eigenvalues(block) - mu))))
        delta = g - p
        assert norm(delta) <= eps + 1e-12
        assert norm(p @ delta @ p) <= eta + 1e-12
        assert norm(g @ delta @ g) <= rho + 1e-12
        errors = abs(mu - l) * np.maximum(mu, l) ** 2
        max_error = max(max_error, float(max(errors)))
        assert max(errors) <= rho + 1e-12
        for n in (0, 1, 5, 16):
            observed = norm(np.linalg.matrix_power(g, n + 2) - np.linalg.matrix_power(p, n + 2))
            bound = (1 + rho) ** (n+1) * eps + n * (1 + rho) ** n * (eta + eps ** 2) + eps
            assert observed <= bound + 1e-11
    max_algebra = max(max_algebra, norm(q - projected))
    assert max_algebra < 1e-12
    for d in ds[1:3]:
        assert np.min((q @ d) / q) >= math.exp(-6*b) * (1 - 1e-12)
    assert max(tops[1:]) <= tops[0] * math.tanh(3*b) + 1e-12
    # Check the nonuniform mixture and its direct-sum Gram representation.
    max_partial_gram = max_partial_error = 0.
    for h in ((0., 0.), (.01, .035), (.3, .9), (1., .5), (1., 1.)):
        w = np.prod((1 + signs * h) / 2, axis=1)
        assert abs(sum(w) - 1) < 1e-14
        alpha = w / w[0]
        actual = sum(c * d @ p @ d for c, d in zip(alpha, ds))
        x = np.hstack([math.sqrt(c) * d @ root for c, d in zip(alpha, ds)])
        gram = x.T @ x
        diag = np.kron(np.diag(alpha), p)
        diff = gram - diag
        assert norm(diff) <= eps + 1e-12
        assert norm(diag @ diff @ diag) <= eta + 1e-12
        partial = np.pad(eigenvalues(actual), (0, 3 * len(p)))
        max_partial_gram = max(max_partial_gram, float(max(abs(partial - eigenvalues(gram)))))
        target = eigenvalues(diag)
        err = abs(partial - target) * np.maximum(partial, target) ** 2
        max_partial_error = max(max_partial_error, float(max(err)))
    assert max_partial_gram < 1e-12
    assert max_partial_error <= rho + 1e-12
    return dict(b=b, epsilon=eps, eta=eta, rho=rho, tops=tops,
                max_partial_gram_error=max_partial_gram, max_partial_weighted_error=max_partial_error,
                max_weighted_eigenvalue_error=max_error, max_algebra_error=max_algebra)


def run():
    c = 11/(3*math.pi**2)
    assert math.pi/6 - 193/720 > .25
    assert 0 < 5*c - 1 < 4*c - .5
    return dict(
        note='Frozen exterior and temporal gauge. Finite kernel samples only.',
        faces_by_mask=square_flips(), slope=c, physical_upper_exponent=5*c-1,
        physical_lower_exponent=6*c-1, prism_margin=math.pi/6 - 193/720 - .25,
        samples=[check(b) for b in (.25, 1., 2., 3.)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    text = json.dumps(run(), sort_keys=True, indent=2, allow_nan=False) + '\n'
    if args.write:
        OUT.write_text(text)
    print(text, end='')
