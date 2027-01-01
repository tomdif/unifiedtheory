#!/usr/bin/env python3
"""Optional numerical search, outside the replay. Use one BLAS thread."""
import argparse
from pathlib import Path
import gzip, json, time
import numpy as np
import scipy.sparse as sp
import clarabel as cl
import wilson_unequal_links as u

n = 20
eye = np.eye(n)
Y = np.zeros((4, 4, n))
for k, (i, j) in enumerate(zip(*np.tril_indices(4))):
    Y[i, j] = Y[j, i] = eye[9 + k]
diag = Y[range(4), range(4)]
a = diag.sum(axis=0)
dims = u.DIMS + [4]
cones = [cl.PSDTriangleConeT(k) for k in dims]
idx = [np.tril_indices(k) for k in dims]
w = np.array([1.0 if i == j else np.sqrt(2.0) for k in dims for i in range(k) for j in range(i + 1)])
q = -eye[-1]
P = sp.csc_matrix((n, n))
opt = cl.DefaultSettings()
opt.verbose = False
opt.tol_gap_abs = opt.tol_gap_rel = opt.tol_feas = 2e-10
opt.max_iter = 55
opt.max_threads = 1


def solve(pars):
    def real(x):
        return int(x.p) / int(x.q)

    C, T, R, g, tau, lam = map(real, pars[:6])
    D, Q, r, ell = [np.array(list(map(real, row))) for row in pars[6:]]
    Sa = 2 / 3 * (r @ Y[np.triu_indices(4, 1)])
    X = [a, *eye[:9], eye[-1], Sa, D @ diag, Q @ diag, ell @ diag]
    mats = u.arrays(X, C, T, R, g, tau, lam) + [Y]
    assert [len(m) for m in mats] == dims
    v = (
        np.array([m[i][j] for k, m in zip(dims, mats) for i in range(k) for j in range(i + 1)])
        * w[:, None]
    )
    b = v[:, -1].copy()
    v[:, -1] = np.where(w == 1.0, -1, 0)
    A = sp.csc_matrix(-v)
    r = cl.DefaultSolver(P, q, A, b, cones, opt).solve()
    if str(r.status) not in ("Solved", "AlmostSolved", "InsufficientProgress") or r.x[-1] >= 0:
        return r.x[-1], None
    d = np.asarray(r.z) / w
    i0 = 0
    vecs = []
    for k, (i, j) in zip(dims[:-1], idx):
        M = np.zeros((k, k))
        M[i, j] = d[i0 : i0 + len(i)]
        i0 += len(i)
        vals, x = np.linalg.eigh(M)
        vecs.append(
            [
                np.rint(1e10 * v * np.sqrt(a)).astype(np.int64).tolist()
                for v, a in zip(x.T, vals)
                if a > 1e-10
            ]
        )
    return r.x[-1], vecs


def propose(pars):
    z, rows = solve(pars)
    if rows is not None and u.check(pars, rows):
        return rows


def search(inputs, path):
    start = time.monotonic()
    B = u.Bounds(u.SOURCE, 192, inputs[0])
    print("inputs", inputs, "pair", max(B.table.values()), flush=True)

    def progress(k, l, box):
        print(k, l, box, round(time.monotonic() - start, 1), flush=True)

    with path.open("wb") as raw, gzip.GzipFile(
        filename="", mode="wb", compresslevel=5, fileobj=raw, mtime=0
    ) as out:

        def emit(record):
            out.write(json.dumps(record, separators=(",", ":")).encode() + b"\n")

        emit(inputs)
        report = u.cover(B, inputs, emit, propose, progress)
        emit(report)
    print(report, "elapsed", time.monotonic() - start, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--inputs", type=int, nargs=4, default=u.INPUTS)
    args = p.parse_args()
    search(args.inputs, args.output)
