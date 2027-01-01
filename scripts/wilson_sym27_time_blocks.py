#!/usr/bin/env python3
"""Check the time-gauge determinant cancellation and neutral kinetic cost.

These are floating point checks of finite identities.  They do not
evaluate a Wilson partition ratio or certify a mass gap.
"""
import os
for var in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
import json
import sys
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import numpy as np
from scipy.linalg import toeplitz, solve_toeplitz
from scipy.special import roots_legendre

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"mass_gap_swarm_20261221"/"route_d_rg_bridge"))
from verify_wave12_parametrix_rg import bloch_ops, LINKS, LIDX, VERTS

TREE = set()
for v in VERTS[1:]:
    mu = max(i for i in range(4) if v[i])
    w = list(v)
    w[mu] = 0
    TREE.add(LIDX[(tuple(w), mu)])
FREE = sorted(set(range(64)) - TREE)
SP = [i for i, (_, j) in enumerate(LINKS) if j != 3]
assert len(FREE) == 49 and len(SP) == 48


def logdet(a):
    return 2 * np.log(np.real(np.diag(np.linalg.cholesky(a)))).sum()


def fiber(k, a):
    curl, _, block = bloch_ops(k, False)
    C = curl[:, FREE]
    P = block[:, FREE]
    H = C.conj().T @ C + a * (P.conj().T @ P)
    Q = a * np.eye(4) - a*a*P @ np.linalg.solve(H, P.conj().T)
    # Compare to independently computed temporal gauge on the entire fine cell.
    M = curl[:, SP]
    fine = logdet(M.conj().T @ M)
    coarse = logdet(Q[:3, :3])
    high = logdet(H)
    return float(fine), float(coarse), float(high), Q


def cancellation():
    rng = np.random.default_rng(231226)
    rows = []
    for a, t in product((4., 18.), (.17, .57, np.pi/2, np.pi)):
        k0 = np.array([0., 0., 0., t])
        f0, c0, h0, _ = fiber(k0, a)
        er, raw = 0., 0.
        for p in rng.uniform(-np.pi, np.pi, (6, 3)):
            f, c, h, _ = fiber(np.r_[p, t], a)
            er = max(er, abs(h - h0 + c - c0 - f + f0))
            # One complex momentum fiber. The ratio of temporal gauge
            # determinants is |1-exp(it)|^(1-8) before squaring.
            raw = max(raw, abs(h + c - f - 4*np.log(a) + 7*np.log(4*np.sin(t/2)**2)))
        assert er < 5.e-10 and raw < 5.e-10
        rows.append(dict(pin=a, time=t, max_shifted_log_error=er, max_raw_log_error=raw))
    return rows


def kinetics(a, n=128):
    # Obtain the spatially constant mode from the original cell Hessian.
    # A finite section of the resulting increment form has two open ends.
    # At t=0 use its known continuous value 1.
    g = [1.]
    leakage = 0.
    for l in range(1, n//2+1):
        t = 2*np.pi*l/n
        _, _, _, Q = fiber(np.array([0., 0., 0., t]), a)
        W = Q[:3, :3]/(4*np.sin(t/2)**2)
        g.append(float(W[0, 0].real))
        leakage = max(leakage, np.linalg.norm(W - np.eye(3)*g[-1]))
    full = np.array(g + g[-2:0:-1])
    cov = np.fft.ifft(full)
    assert np.max(np.abs(cov.imag)) < 1.e-10
    assert leakage < 1.e-9 and np.min(full) > .01
    rows = []
    for r in (4, 8, 16, 32, 48):
        v = np.ones(r)
        z = solve_toeplitz(cov.real[:r], v)
        ratio = float(v @ z/r)
        diff = np.linalg.norm(toeplitz(cov.real[:r]) @ v - v)
        rows.append(dict(length=r, variance_over_length=ratio, boundary_norm=diff))
    assert abs(rows[-1]["variance_over_length"]-1.) < .01
    return dict(pin=a, leakage=leakage, rows=rows)


def axis_direct(n, x):
    z = 2*np.pi*np.arange(n)/n
    y = np.sin(z/2)**2
    p2 = y[:, None] + y[None, :]
    def total(offset):
        a = np.sin(z/2+offset/n)**2
        v = np.sqrt(a[:, None, None] + p2[None, :, :])
        return np.sum(2*np.arcsinh(v), dtype=np.longdouble)
    return float(2*n*(total(x)-total(0.)))


def axis_roots(n, x, order=144):
    # Log determinant product along the shifted spatial direction
    # followed by quadrature in time.  theta=pi*u^4 removes the
    # logarithmic endpoint singularity of the zero transverse mode.
    t, w = roots_legendre(order)
    u = (t+1)/2
    y = np.sin(np.pi*np.arange(n)/n)**2
    p2 = y[:, None] + y[None, :]
    z = n*np.arcsinh(np.sqrt(np.sin(np.pi/2*u**4)[:, None, None]**2 + p2))
    vals = np.log1p((np.sin(x)/np.sinh(z))**2)
    return float(2*n * np.dot(w*2*u**3, vals.sum(axis=(1, 2))))


def actions():
    out = []
    z, w = roots_legendre(96)
    # Symmetry x -> pi-x, followed by x = pi/2 u^2.
    u = (z+1)/2
    for n in (3, 4, 6, 8, 12, 16, 24, 32):
        er = max(abs(axis_direct(n, x) - axis_roots(n, x))
                 for x in (.002, .27, 1.3, np.pi/2))
        assert er < 5.e-9
        a = np.array([axis_direct(n, x) for x in np.pi/2*u**2])
        action = np.pi*np.dot(w*u, np.sqrt(2*np.maximum(a, 0.)))
        out.append(dict(n=n, S=float(action), mid_height=axis_direct(n, np.pi/2),
                        max_root_error=er))
    return out


def run():
    return dict(cancellation=cancellation(), kinetics=[kinetics(a) for a in (4., 18.)],
                axis=actions())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    report = json.dumps(run(), indent=2) + "\n"
    if args.save:
        (ROOT / "data" / "wilson_sym27_time_blocks.json").write_text(report)
    print(report, end="")

