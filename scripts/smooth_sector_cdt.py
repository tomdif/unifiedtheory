#!/usr/bin/env python3
"""Probe whole-graph diffusion on a saved 3+1 CDT dual graph.

Example
  python3 scripts/smooth_sector_cdt.py cdt_mc/runs/v4_big.cfg.6000
Requires NumPy and SciPy. Does not infer smooth structure.
"""
import argparse
from pathlib import Path
import hashlib
import json

import numpy as np
from scipy.sparse import csr_matrix
from scipy.special import ive

TIMES = 2.0 ** np.arange(5, 13)  # 32, ..., 4096
CHECK = np.array([512., 768., 1024., 1536., 2048.])
DEGREE = 448  # even
SEED = 20261218


def read_graph(path):
    d = np.fromstring(path.read_bytes(), dtype=np.int64, sep=' ')
    if d[0] != 4:
        raise ValueError("only 3+1 CDT is supported")
    first = int(d[2]) + 3
    n = int(d[first])
    neighbors = d[first+1:first+1+10*n].reshape(n, 10)[:, 5:]
    if neighbors.min() < 0 or neighbors.max() >= n:
        raise ValueError("neighbor outside the graph")
    p = csr_matrix((np.full(5*n, 0.2), neighbors.ravel(), np.arange(0, 5*n+1, 5)),
                   shape=(n, n))
    if (p-p.T).nnz or not np.allclose(p.sum(axis=1), 1):
        raise ValueError("expected a symmetric stochastic dual walk")
    # Reproduce dual_spectral.py's central starting region. Walks can
    # still visit the whole graph. The first vertex is the same proxy
    # as in that file, even in a simplex spanning two adjacent slices.
    period = int(d[1])
    time = d[3:first]
    sizes = np.bincount(time, minlength=period)
    angle = 2*np.pi*np.arange(period)/period
    center = round(np.arctan2(sizes @ np.sin(angle), sizes @ np.cos(angle))
                   * period/(2*np.pi)) % period
    rel = (np.arange(period)-center+period//2) % period - period//2
    vertices = d[first+1:first+1+n*10:10]
    mask = np.abs(rel[time[vertices]]) <= 2
    return p, mask


def expansion(times, degree=DEGREE):
    # exp[-s(I-P)/2] = sum a_k(s) T_k(P), with |T_k| <= 1 on [-1,1].
    # Bound the positive tail as P(|X-Y|>degree) for independent
    # Poisson(s/4) counts via exp[-u(d+1)+(s/2)(cosh(u)-1)] on each side.
    x = times[:, None]/2
    coefs = 2*ive(np.arange(degree+1)[None, :], x)
    coefs[:, 0] /= 2
    u = np.arcsinh((degree+1)/x)
    bound = 2*np.exp(-(degree+1)*u + x*(np.cosh(u)-1))
    return coefs, float(bound.max())


def moments(p, z, degree=DEGREE):
    # T_2k = 2T_k²-1 and T_(2k+1) = 2T_k T_(k+1)-T_1.
    dots = lambda x, y: np.einsum("ij,ij->j", x, y)
    out = np.empty((degree+1, z.shape[1]))
    prev, cur = z, p@z
    out[0], out[1] = dots(z, z), dots(z, cur)
    for k in range(1, degree//2+1):
        out[2*k] = 2*dots(cur, cur)-out[0]
        if 2*k == degree:
            break
        prev, cur = cur, 2*(p@cur)-prev
        out[2*k+1] = 2*dots(prev, cur)-out[1]
    return out


def cycle_test():
    # Every coordinate as a probe gives the exact trace by summing.
    p = csr_matrix((np.roll(np.eye(11), 1, axis=0)+np.roll(np.eye(11), -1, axis=0))/2)
    coefs, _ = expansion(TIMES)
    computed = (coefs@moments(p, np.eye(11))).sum(axis=1)
    target = np.exp(-TIMES[:, None] * np.sin(np.pi*np.arange(11)/11)**2).sum(axis=1)
    np.testing.assert_allclose(computed, target, atol=2e-10, rtol=0)


def summarize(y):
    return dict(estimate=float(y.mean()), probe_se=float(y.std(ddof=1)/np.sqrt(y.size)))


def report(traces):
    rows = []
    for i, s in enumerate(TIMES):
        row = dict(time=int(s), trace=summarize(traces[i]))
        if i+1 < len(TIMES):
            row["d_eff_to_2t"] = float(-2*np.log2(traces[i+1].mean()/traces[i].mean()))
            # Delta-method standard error, including covariance of common probes.
            diff = traces[i+1]/traces[i+1].mean() - traces[i]/traces[i].mean()
            row["d_eff_se"] = summarize(2*diff/np.log(2))["probe_se"]
        if i+2 < len(TIMES):
            raw = (traces[i]-6*traces[i+1]+8*traces[i+2])/3
            row["raw_C"] = summarize(raw)
            if i+3 < len(TIMES):
                later = (traces[i+1]-6*traces[i+2]+8*traces[i+3])/3
                row["C_if_inverse_time_bias"] = summarize((8*later-raw)/7)
        rows.append(row)
    return rows


def paired_slopes(global_tr, central_tr):
    result = []
    for i in range(len(CHECK)-1):
        factor = -2/np.log(CHECK[i+1]/CHECK[i])
        def slope(t):
            left, right = t[i], t[i+1]
            value = factor * np.log(right.mean()/left.mean())
            fluctuation = factor * (right/right.mean()-left/left.mean())
            return value + fluctuation
        all_starts = slope(global_tr)
        center = slope(central_tr)
        result.append(dict(interval=[int(CHECK[i]), int(CHECK[i+1])],
                           whole=summarize(all_starts), central=summarize(center),
                           central_minus_whole=summarize(center-all_starts)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("--probes", type=int, default=64)
    args = parser.parse_args()
    if args.probes < 2:
        parser.error("at least two probes needed to estimate uncertainty")
    cycle_test()
    p, mask = read_graph(args.config)
    rng = np.random.default_rng(SEED)
    coefs, tail = expansion(np.r_[TIMES, CHECK])
    n = p.shape[0]
    tests, central = [], []
    for start in range(0, args.probes, 8):
        width = min(8, args.probes-start)
        z = 2.0*rng.integers(0, 2, size=(n, width), dtype=np.int8)-1.0
        tests.append(coefs@moments(p, z))
        central.append(coefs[len(TIMES):]@moments(p, z*mask[:, None]))
    full = np.hstack(tests)
    print(json.dumps(dict(
        file=args.config.name, sha256=hashlib.sha256(args.config.read_bytes()).hexdigest(),
        simplices=n, seed=SEED, probes=args.probes, degree=DEGREE,
        trace_truncation_bound_excluding_roundoff=n*tail,
        method="Whole dual graph, continuous time, generator (I - adjacency/5)/2.",
        scope="Probe standard errors conditional on this single graph. No continuum inference.",
        central_start_count=int(mask.sum()),
        paired_effective_dimensions=paired_slopes(full[len(TIMES):], np.hstack(central)),
        rows=report(full[:len(TIMES)])), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
