#!/usr/bin/env python3
"""Finite order witnesses for the analytic selection bound.

Usage: python3 scripts/causal_smooth_typicality.py
Requires Python, NumPy and a C++17 compiler. Geometric coordinates
are generated, tested and discarded. The output includes reproducible seeds.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from causal_smooth_selection import budget, cap

N, LAST, HIGH, BASE, LIMIT, BITS = 65536, 1966, 30802, 15360, 19006, 3600
SEEDS = [20261218, 20261219, 20261220]


def compile_counter(folder):
    dest = Path(folder)/"counter.so"
    src = Path(__file__).with_name("causal_typicality_counts.cpp")
    subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                    "-ffp-contract=off", "-fno-fast-math", "-pthread", "-shared",
                    "-fPIC", str(src), "-o", str(dest)], check=True)
    lib = ct.CDLL(str(dest))
    i32 = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
    lib.counts.argtypes = [np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS"),
                           ct.c_int, ct.c_int, ct.c_int, i32, i32, i32, i32, i32, ct.c_int, ct.c_int]
    lib.counts.restype = ct.c_double
    return lib


def coordinates(n, seed, duration):
    # Rational stereographic representation. The sampled coordinates are
    # rounded to dyadic chart values before the final sphere projection.
    rng = np.random.default_rng(seed)
    p = np.rint(np.tan(np.sort(rng.uniform(0., duration, n))/2)*2**43)/2**43
    assert np.all(np.diff(p) > 0) and 0 < p[0] and p[-1] < 2
    w = rng.normal(size=(n, 4))
    w /= np.linalg.norm(w, axis=1)[:, None]
    sign = np.where(w[:, 3] < 0, -1., 1.)
    q = np.rint(w[:, :3]/(1+np.abs(w[:, 3:4]))*2**24)/2**24
    q2 = np.sum(q*q, axis=1)
    assert q2.max() < 1.001
    xyz = np.column_stack((2*q/(1+q2[:, None]), sign*(1-q2)/(1+q2),
                           (1-p*p)/(1+p*p), 2*p/(1+p*p)))
    return np.ascontiguousarray(xyz), hashlib.sha256(
        np.column_stack((p,q,sign)).astype("<f8").tobytes()).hexdigest()


def counts(lib, x, base, high):
    a = [np.zeros(len(x), dtype=np.int32) for _ in range(4)]
    bins = np.zeros(((len(x)+511)//512, len(x)), dtype=np.int32)
    gap = lib.counts(x, len(x), base, high, *a, bins, 512, 8)
    np.cumsum(bins, axis=0, out=bins)
    assert np.array_equal(bins[-1], a[1])
    # Conservative guard against floating-point comparison ambiguity.
    if not gap > 1.e-12:
        raise ArithmeticError(f"unresolved pair margin {gap}")
    assert a[0].sum() == a[1].sum()
    return a, gap, bins


def selfcheck(lib):
    x, _ = coordinates(600, 1001, 2.1)
    (p, f, early, cut), _, bins = counts(lib, x, 101, 333)
    R = np.triu(x[:, :4]@x[:, :4].T > x[:, 4:]@x[:, 4:].T, 1)
    for computed, expected in zip([p, f, early, cut],
        [R.sum(axis=0), R.sum(axis=1), R[:, :333].sum(axis=1), R[101:].sum(axis=0)]):
        np.testing.assert_array_equal(computed, expected)
    assert not np.any((R@R) & ~R)
    np.testing.assert_array_equal(bins[0], R[:, :512].sum(axis=1))


def signatures(x, past, candidates):
    # For every candidate, all ancestors are in the base ideal.
    # We compute an exact histogram of their own strict-past counts.
    seen = {}
    ref = x[:BASE]
    for first in range(0, len(candidates), 128):
        inds = candidates[first:first+128]
        q = x[inds]
        rel = (np.einsum("ij,kj->ik", q[:, :4], ref[:, :4]) >
               np.einsum("ij,kj->ik", q[:, 4:], ref[:, 4:]))
        for i, row in zip(inds, rel):
            assert row.sum() == past[i]
            hist = np.bincount(past[:BASE][row]).astype("<i4").tobytes()
            seen.setdefault(hist, int(i))
    return list(seen.values())


def finite_constants():
    # Deduce H_n > 11 from log(n+1) > 11. A rational certificate
    # for e < 2.72 follows by summing through 1/6! and bounding the tail.
    assert (100*6*1957 + 100) < 272*6*720
    assert 272**11 < (N-LAST+1)*100**11
    # log 2 < 0.694 by the first six nonnegative exponential terms.
    from fractions import Fraction
    from math import factorial
    assert sum(Fraction(694,1000)**k/factorial(k) for k in range(6)) > 2
    delta = HIGH*(HIGH-1)-LIMIT*(LIMIT-1)
    # log(lambda_n) >= 11/(2*N+11). Every fiber has <= 2^N slots.
    slack = 1000*11*delta-694*(2*N+11)*(N+BITS+2)
    assert slack > 0
    assert 2*HIGH <= N-LAST and BASE+BITS <= LIMIT
    # Warren: 6N real variables, N(N-1)/2 strict signs, degree <= 2.
    assert N == 2**16 and N*(N-1)//2 >= 6*N
    saved = LAST*(BITS-4)-102*N
    assert saved > 0
    return dict(N=N, last=LAST, high=HIGH, base=BASE, weak_limit=LIMIT,
                independent_choices=BITS, log_gap_integer_slack=slack,
                intrinsic_event_upper_probability_exponent_base_2=-saved)


def sample(lib, seed):
    x, digest = coordinates(N, seed, 2.1)
    (p,f,e,internal), gap, bins = counts(lib, x, BASE, HIGH)
    cand = np.flatnonzero(internal[BASE:HIGH] == 0)+BASE
    chosen = signatures(x, p, cand)
    # A and B are bounded by the largest past and future in the
    # HIGH ideal. For all smaller tested ideals, D >= 0 suffices.
    maxp, maxf = int(p[:HIGH].max()), int(e[:HIGH].max())
    guard = 4*(BASE-2)*(budget(N-LAST)+1)
    gates = dict(forced=int(f[:HIGH].min()) >= LAST,
                 target=int(p.max()) <= LIMIT, signatures=len(chosen) >= BITS,
                 size=cap(N-LAST,HIGH), jump=maxp*maxf <= guard)
    # Verify support of the chronological path for the entire sample.
    # For every triple ending at position j, a*b is bounded both by
    # m^2/4 and by past[y]*future_up_to_end_of_bin[y].
    product = (bins.astype(np.int64)*p[None, :]).max(axis=1)
    risk = 0.
    for j in range(N):
        k = int(p[j])
        assert cap(j, k)
        m = k-2
        if m > 0:
            U = min(m*m//4, int(product[j//512]))
            rhs = 4*m*(budget(j)+1)
            risk = max(risk,U/rhs)
            assert U <= rhs, (j,k,U,rhs)
    return dict(chronological_support=True, worst_jump_ratio_upper=risk, seed=seed, duration=2.1, coordinate_digest=digest,
                min_absolute_pair_margin=gap, max_past=int(p.max()),
                min_future_in_high=int(f[:HIGH].min()), high_max_past=maxp,
                high_max_internal_future=maxf, worst_product=maxp*maxf,
                jump_guard=guard, minimal_choices=len(cand), distinct_signatures=len(chosen),
                tests=gates, certified=all(gates.values()),
                selected_indices_sha256=hashlib.sha256(
                    np.asarray(chosen[:BITS], dtype="<i4").tobytes()).hexdigest())


if __name__ == "__main__":
    report = dict(constants=finite_constants())
    with tempfile.TemporaryDirectory() as folder:
        dll = compile_counter(folder)
        selfcheck(dll)
        report["controls"] = [sample(dll,seed) for seed in SEEDS]
    print(json.dumps(report, indent=2, allow_nan=False))
