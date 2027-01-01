#!/usr/bin/env python3
"""A massless Gaussian benchmark for the invariant block-gap criterion.

This is the noncompact quadratic curvature law on a gauge quotient,
NOT a computation of the nonlinear SU2 Wilson gap. See the analytic
argument in tmp/ym-next-invariant-gaussian-block-plan.txt.
"""
from itertools import product
from math import pi, sin
import json

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import cg

from probe_yang_mills_pair_obstruction import (
    D, incident, plaquette_edges, shift,
)
from probe_yang_mills_weighted_block import formula


def profile(size):
    return np.sin(pi*np.arange(1, size+1)/(size+1))**2


def profile_checks():
    for size in range(2, 100):
        f = np.pad(profile(size), (2, 2))
        a = f@f
        b = np.diff(f)@np.diff(f)
        lf = 2*f[1:-1]-f[:-2]-f[2:]
        c = lf@lf
        count = size+1
        assert abs(a-3*count/8) < 1e-12
        assert abs(b-count*sin(pi/count)**2/2) < 1e-12
        assert abs(c-2*(count-1)*sin(pi/count)**4) < 1e-12
    return 98


def rayleigh_upper(n):
    return ((16/3-4/n)*sin(pi/n)**2
            + (8/3)*sin(pi/(n+1))**2)/3


def block_check(n):
    edges = [(x, axis) for x in product(range(n), repeat=D)
             for axis in range(D)]
    edge_index = {e: i for i, e in enumerate(edges)}
    faces = sorted(set().union(*(incident(e) for e in edges)))
    rows, cols, values = [], [], []
    omega = np.zeros(len(faces))
    p, q = profile(n-1), profile(n)
    for i, face in enumerate(faces):
        x, a, b = face
        for y, axis, sign in plaquette_edges(face):
            j = edge_index.get((y, axis))
            if j is not None:
                rows.append(i)
                cols.append(j)
                values.append(sign)
        if (a, b) == (0, 1) and all(0 <= x[k] < n-(k < 2) for k in range(D)):
            omega[i] = p[x[0]]*p[x[1]]*q[x[2]]*q[x[3]]
    curl = coo_matrix((values, (rows, cols)),
                      shape=(len(faces), len(edges)), dtype=float).tocsr()
    precision = (curl.T@curl).tocsr()
    assert np.array_equal(precision.diagonal(), np.full(len(edges), 6.))
    v = np.asarray(curl.T@omega).reshape(-1)
    divergence = {}
    for (x, axis), value in zip(edges, v):
        divergence[x] = divergence.get(x, 0.)-value
        y = shift(x, axis)
        divergence[y] = divergence.get(y, 0.)+value
    assert max(abs(value) for value in divergence.values()) < 1e-12
    vv = v@v
    direct_upper = (v@(precision@v))/vv/3
    assert abs(direct_upper-rayleigh_upper(n)) < 1e-12

    # precision has gauge null directions; v is in range(curl.T), so
    # this consistent solve determines v.Q^+v without gauge pinning.
    solution, status = cg(precision, v, rtol=1e-11, atol=0., maxiter=4000)
    assert status == 0
    residual = np.linalg.norm(precision@solution-v)/np.linalg.norm(v)
    assert residual < 2e-11
    variance = v@solution  # beta=1; beta cancels from the Rayleigh ratio.
    exact_ratio = vv/(3*variance)-np.sum(v**4)/(36*variance**2)
    assert 0 < exact_ratio <= direct_upper+1e-10
    retained, deficit = formula(n)
    assert direct_upper < deficit <= deficit/retained
    return {"side": n, "links": len(edges),
            "quadratic_observable_rayleigh": float(exact_ratio),
            "analytic_rayleigh_upper": direct_upper,
            "certificate_threshold": deficit/retained,
            "linear_solve_relative_residual": float(residual)}


def main():
    profile_cases = profile_checks()
    blocks = [block_check(n) for n in (3, 4, 6, 8)]
    thresholds = []
    for n in (12, 18, 64, 256, 4096):
        retained, deficit = formula(n)
        r = rayleigh_upper(n)
        assert r < 8*pi*pi/(3*n*n)
        assert r < deficit <= deficit/retained
        thresholds.append({"side": n, "gaussian_rayleigh_upper": r,
                           "certificate_threshold": deficit/retained})
    print(json.dumps({
        "law": "noncompact quadratic curvature on the gauge quotient",
        "profile_identity_cases": profile_cases,
        "finite_blocks": blocks,
        "thresholds": thresholds,
        "asymptotic_n_squared_rayleigh_upper": 8*pi*pi/3,
        "asymptotic_n_squared_threshold": 9*pi**10/4096,
        "nonlinear_SU2_spectral_gap_computed": False,
        "uniform_nonlinear_gaussian_approximation_proved": False,
        "physical_mass_gap_proved": False,
        "lean_verified": False,
    }, indent=2))


if __name__ == "__main__":
    main()
