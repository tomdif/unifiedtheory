"""Compare the Fourier formula in WILSON_SYM27_STIFFNESS.md with Route D.

This is a floating point convention check, separate from the exact certificate.
"""
from itertools import combinations, product
from pathlib import Path
import sys

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "mass_gap_swarm_20261221" / "route_d_rg_bridge"))
from verify_wave12_parametrix_rg import bloch_ops


def normalized_covariance(k):
    out = np.zeros((4, 4))
    for alias in product((0, 1), repeat=4):
        p = k/2 + np.pi*np.array(alias)
        x = np.sin(p/2)
        t = x**2
        mat = np.diag([np.prod(1-np.delete(t, i)) for i in range(4)])
        for i, j in combinations(range(4), 2):
            y, z = np.delete(t, [i, j])
            mat[i, j] = mat[j, i] = x[i]*x[j]*(1-(y+z)/2+y*z/3)
        symbol = (np.cos(p/2)*(-1)**np.array(alias))[:, None]*mat
        out += np.sum(np.sin(k/2)**2)/(4*sum(t)) * (symbol @ symbol.T)
    return out


def relative_error(k):
    curl, gauge, block = bloch_ops(k, False)
    h = curl.conj().T @ curl + gauge.conj().T @ gauge
    kkt = np.block([[h, block.conj().T], [block, np.zeros((4, 4))]])
    rhs = np.vstack([np.zeros((64, 4)), np.eye(4)])
    actual = -np.linalg.solve(kkt, rhs)[64:]
    midpoint = np.exp(.5j*k)
    actual = midpoint.conj()[:, None]*actual*midpoint[None, :]
    r = np.sin(k/2)
    proj = np.eye(4)-np.outer(r, r)/(r @ r)
    expected = 4*(r @ r)*np.linalg.pinv(
        proj @ normalized_covariance(k) @ proj, hermitian=True)
    return np.linalg.norm(expected-actual)/np.linalg.norm(actual)


if __name__ == "__main__":
    rng = np.random.default_rng(123)
    momenta = list(rng.uniform(-np.pi, np.pi, (100, 4)))
    momenta.extend(np.array(k)*np.pi for k in product((0, 1), repeat=4) if any(k))
    errors = [relative_error(k) for k in momenta]
    print(f"{len(errors)} momenta, largest relative error {max(errors):.8g}")
    if not all(e < 1e-11 for e in errors):
        raise ArithmeticError("path / symbol mismatch")
