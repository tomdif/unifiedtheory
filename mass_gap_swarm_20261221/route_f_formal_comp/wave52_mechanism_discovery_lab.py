#!/usr/bin/env python3
"""
wave52_mechanism_discovery_lab.py

Wave 52 Mechanism Discovery Lab (12-Core C-Accelerated, EMPIRICAL DIAGNOSTIC)
Four-Model Head-to-Head Comparison:
  SU(2)  vs  KT-1 U(1)  vs  KT-2 TRUE O(2)  vs  MH5B-2 (0.2 cos th + 10.0 cos 2th)

  Exp 1: Route C Thm M3P5-A1 3D Seam Off-Diagonal SO(4)/SO(2) Matrix Contraction,
         Exact Zero-Error Local Block Operator \tilde{M}_off(Q) (2^3 & 4^3 stride-2 cover),
         Principal 4^3 Block M_off|_{Q_4}, Single-Site Row Norms, Large-Deviation Tails,
         and 3D Spatial Torus Site-Percolation across b in {1.05, 1.20, 1.40, 1.50, 1.80, 2.00, 2.30}.
  Exp 2: (2A) Multi-Scale #174 WILSON_PIN_CASCADE RG Flow (8^4 -> 4^4 -> 2^4, j = 0 -> 1 -> 2)
              for str2, polar_ape2(1/4), polar_sym19(0.10,0.15,0) [det & noisy pin alpha=20],
              tracking <P_fund^(j)>, b_eff(j), <P_adj^(j)>, AND exact 4D & 3D adjoint covariant
              Laplacian gap lambda_0(-Delta_{U_j}^{adj})!
         (2B) 6^3 x 12 -> 3^3 x 6 Coarse-Slice Connected Correlator Decay g_1 (fund & neutral adj).
         (2C) 4^3 x 7 & 4^3 x 12 Direct Finite-Box #172 WILSON_MIRROR_LOOPS D_n (n = 1, 2).
  Exp 3: Exact 2-Tick Neutral 0++ (fund & adj) & Polyakov Effective Mass m_eff(t) on 6^3 x 12
         plus Exact 3D Middle-Slice Connected Plaquette-Plaquette Decay Length xi_3D(b) across
         b in {1.05, 1.25, 1.4445, 1.50, 2.00, 2.30} (Route A 3*u(b)=1 threshold!).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import multiprocessing as mp
import os
import time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
from scipy.special import iv as bessel_iv

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_M3P5 = os.path.join(BASE_DIR, "_wave52_m3p5_percolation_kernel.so")
SO_CASC = os.path.join(BASE_DIR, "_wave52_cascade_mirror_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave52_mechanism_discovery_results.json")

N_WORKERS = 12
c_dbl_p = ctypes.POINTER(ctypes.c_double)
c_i32_p = ctypes.POINTER(ctypes.c_int32)

_LIB_M3P5 = None
_LIB_CASC = None


def _get_lib_m3p5():
    global _LIB_M3P5
    if _LIB_M3P5 is None:
        lib = ctypes.CDLL(SO_M3P5)
        lib.wave52_m3p5_selftest.argtypes = [c_dbl_p]
        lib.wave52_m3p5_sample_one.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_M3P5 = lib
    return _LIB_M3P5


def _get_lib_casc():
    global _LIB_CASC
    if _LIB_CASC is None:
        lib = ctypes.CDLL(SO_CASC)
        lib.wave52_cascade_selftest.argtypes = [c_dbl_p]
        lib.wave52_cascade_8_4_2_sample.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
        ]
        lib.wave52_slice_and_3d_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        lib.wave52_mirror_loops_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
        ]
        _LIB_CASC = lib
    return _LIB_CASC


def mean_se(xs):
    arr = np.asarray(xs, dtype=np.float64)
    m = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(len(arr))) if len(arr) > 1 else 0.0
    return m, se


def su2_p_field(r: float) -> float:
    """Exact S^3 radial response p(r) = I_2(r) / (r * I_1(r)) (p(0) = 1/4)."""
    if r < 1e-8:
        return 0.25
    return float(bessel_iv(2.0, r) / (r * bessel_iv(1.0, r)))


def su2_phi2(r: float) -> float:
    """Exact S^3 radial second derivative phi''(r) = d/dr (I_2(r)/I_1(r))."""
    if r < 1e-6:
        return 0.25
    i1 = float(bessel_iv(1.0, r))
    i2 = float(bessel_iv(2.0, r))
    g = i2 / i1
    return 1.0 - (3.0 / r) * g - g * g


# ==============================================================================
# 3D PERIODIC TORUS SITE-PERCOLATION ANALYZER (EXACT WRAPPING + LARGEST CLUSTER)
# ==============================================================================
def analyze_3d_percolation(mask_3d: np.ndarray):
    """
    Given boolean 3D periodic grid mask_3d of shape (nb, nb, nb) marking 'bad' blocks:
      - p_bad: fraction of bad blocks
      - max_cluster_frac: size of largest 6-connected bad cluster / nb^3
      - wraps_any: 1 iff some 6-connected bad cluster wraps nontrivially around at least 1 torus axis!
    """
    nb = mask_3d.shape[0]
    p_bad = float(mask_3d.mean())
    if not np.any(mask_3d):
        return p_bad, 0.0, 0
    if np.all(mask_3d):
        return 1.0, 1.0, 1

    visited = np.zeros((nb, nb, nb), dtype=bool)
    disp = np.zeros((nb, nb, nb, 3), dtype=np.int32)
    max_sz = 0
    wraps = 0
    dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

    for x0 in range(nb):
        for y0 in range(nb):
            for z0 in range(nb):
                if not mask_3d[x0, y0, z0] or visited[x0, y0, z0]:
                    continue
                visited[x0, y0, z0] = True
                disp[x0, y0, z0] = (0, 0, 0)
                q = deque([(x0, y0, z0)])
                sz = 0
                while q:
                    x, y, z = q.popleft()
                    sz += 1
                    dx0, dy0, dz0 = disp[x, y, z]
                    for sx, sy, sz_d in dirs:
                        nx, ny, nz = (x + sx) % nb, (y + sy) % nb, (z + sz_d) % nb
                        if not mask_3d[nx, ny, nz]:
                            continue
                        ndx, ndy, ndz = dx0 + sx, dy0 + sy, dz0 + sz_d
                        if not visited[nx, ny, nz]:
                            visited[nx, ny, nz] = True
                            disp[nx, ny, nz] = (ndx, ndy, ndz)
                            q.append((nx, ny, nz))
                        else:
                            if (disp[nx, ny, nz, 0] != ndx or
                                disp[nx, ny, nz, 1] != ndy or
                                disp[nx, ny, nz, 2] != ndz):
                                wraps = 1
                if sz > max_sz:
                    max_sz = sz
    return p_bad, float(max_sz) / float(nb ** 3), wraps


# ==============================================================================
# PHASE 0: SELF-TESTS ST1 + ST2
# ==============================================================================
def run_selftests():
    print("=" * 104, flush=True)
    print("PHASE 0: RUNNING EXACT WAVE 52 SELF-TESTS ST1 + ST2", flush=True)
    print("=" * 104, flush=True)
    t0 = time.time()

    l1 = _get_lib_m3p5()
    out1 = np.zeros(9, dtype=np.float64)
    l1.wave52_m3p5_selftest(out1.ctypes.data_as(c_dbl_p))
    assert np.max(out1[:7]) < 1e-11, f"ST1 failed: {out1}"
    assert abs(out1[7] - 0.19) < 0.03 and abs(out1[8] - 0.975) < 0.01
    print(f"  [ST1 PASS] flat(b2/b4/raw2/full)={out1[:4].max():.2e}, GI(full/b4)={out1[4]:.2e}/{out1[5]:.2e}, "
          f"glob_bound_viol={out1[6]:.2e}, MH5B-2 <P1>={out1[7]:.4f} <P2>={out1[8]:.4f}", flush=True)

    l2 = _get_lib_casc()
    out2 = np.zeros(4, dtype=np.float64)
    l2.wave52_cascade_selftest(out2.ctypes.data_as(c_dbl_p))
    assert np.max(out2) < 1e-13, f"ST2 failed: {out2}"
    print(f"  [ST2 PASS] blocking GI(str2/ape2/sym19)={out2[:3].max():.2e}, flat #172 D_n==0 err={out2[3]:.2e}", flush=True)

    return {
        "all_pass": True,
        "elapsed_s": time.time() - t0,
        "ST1": [float(x) for x in out1],
        "ST2": [float(x) for x in out2],
    }


# ==============================================================================
# EXPERIMENT 1: ROUTE C Thm M3P5-A1 BLOCK-LAMBDA_MAX & 3D PERCOLATION
# ==============================================================================
def _worker_exp1_one(args):
    L, grp, charge2, b, n_therm, seed = args
    lib = _get_lib_m3p5()
    nb = L // 2
    nb3 = nb ** 3
    nA = (L ** 3) // 2
    b2 = np.empty(nb3, dtype=np.float64)
    b4 = np.empty(nb3, dtype=np.float64)
    r2 = np.empty(nb3, dtype=np.float64)
    r4 = np.empty(nb3, dtype=np.float64)
    rn = np.empty(nA, dtype=np.float64)
    meta = np.empty(8, dtype=np.float64)
    n_or = 2 if grp in (0, 1) else 0
    lib.wave52_m3p5_sample_one(
        L, grp, charge2, float(b), n_therm, n_or, int(seed),
        b2.ctypes.data_as(c_dbl_p), b4.ctypes.data_as(c_dbl_p),
        r2.ctypes.data_as(c_dbl_p), r4.ctypes.data_as(c_dbl_p),
        rn.ctypes.data_as(c_dbl_p), meta.ctypes.data_as(c_dbl_p),
    )
    return {
        "b2": b2, "b4": b4, "r2": r2, "r4": r4, "rn": rn, "meta": meta,
    }


def run_exp1(pool):
    print("\n" + "=" * 104, flush=True)
    print("EXP 1: ROUTE C Thm M3P5-A1 BLOCK-LAMBDA_MAX LARGE DEVIATIONS & 3D SITE-PERCOLATION (L = 6, 8)", flush=True)
    print("=" * 104, flush=True)
    t0 = time.time()

    b_grid = [1.05, 1.20, 1.40, 1.50, 1.80, 2.00, 2.30]
    thresholds = [16.0, 18.0, 20.0, 22.0, 24.0, 26.0]

    specs = []
    for L in [6, 8]:
        for b in b_grid:
            specs.append((L, 0, 0, "SU(2)", b))
            specs.append((L, 1, 0, "U(1)", b))
            specs.append((L, 2, 0, "TRUE_O(2)", b))
        # Single-field MH5B-2 adversary (fixed b1=0.2, b2=10.0) in BOTH fund (q=1) and neutral adj (q=2)!
        specs.append((L, 3, 0, "MH5B-2_fund", 1.0))
        specs.append((L, 3, 1, "MH5B-2_adj_q2", 1.0))

    n_cfg = 36
    rows = []
    for idx, (L, grp, q2, gname, b) in enumerate(specs):
        tp = time.time()
        nb = L // 2
        n_therm = 160 if L == 6 else 140
        tasks = [(L, grp, q2, b, n_therm, 52100000 + idx * 1000 + s * 31) for s in range(n_cfg)]
        res = list(pool.map(_worker_exp1_one, tasks))

        all_b4 = np.concatenate([r["b4"] for r in res])
        all_r4 = np.concatenate([r["r4"] for r in res])
        all_b2 = np.concatenate([r["b2"] for r in res])
        all_r2 = np.concatenate([r["r2"] for r in res]) * 5.0  # rescaled to /30 for comparison
        all_rn = np.concatenate([r["rn"] for r in res])

        full_m, full_se = mean_se([r["meta"][0] for r in res])
        cm_m = float(np.mean([r["meta"][1] for r in res]))
        cp_m = float(np.mean([r["meta"][2] for r in res]))
        pf_m = float(np.mean([r["meta"][3] for r in res]))
        pa_m = float(np.mean([r["meta"][4] for r in res]))
        fref_m = float(np.mean([r["meta"][7] for r in res]))

        # Exact Route C M3P5-A1 critical thresholds at coupling b (for SU(2))
        lam_crit_c0 = 16.0 / (b * b)
        p_typ = su2_p_field(2.6 * b)
        lam_crit_typ = 1.0 / (b * b * p_typ * p_typ)
        m_min = su2_phi2(6.0 * b)
        lam_crit_rig = 16.0 / (b * b) - 6.0 * (1.0 - 4.0 * m_min)

        # Compute exact tails & 3D wrapping percolation on BOTH:
        #   - b4_norm (exact zero-error global bound \tilde{M}_off(Q_{4^3}), flat = 30.0)
        #   - r4_raw  (exact principal 4^3 block M_off|_{Q_4}, zero boundary leaf inflation!)
        perc_b4 = {}
        perc_r4 = {}
        for lam_th in thresholds + [round(lam_crit_typ, 4)]:
            key = f"{lam_th:.2f}" if lam_th in thresholds else "crit_typ"
            pb4, s4, w4 = [], [], []
            pr4, sr4, wr4 = [], [], []
            for r in res:
                p, s, w = analyze_3d_percolation(r["b4"].reshape(nb, nb, nb) > lam_th)
                pb4.append(p); s4.append(s); w4.append(w)
                p2, s2, w2 = analyze_3d_percolation(r["r4"].reshape(nb, nb, nb) > lam_th)
                pr4.append(p2); sr4.append(s2); wr4.append(w2)
            perc_b4[key] = {
                "thr": float(lam_th),
                "p_bad": float(np.mean(pb4)), "p_bad_se": mean_se(pb4)[1],
                "max_cl_frac": float(np.mean(s4)), "P_wrap": float(np.mean(w4)),
            }
            perc_r4[key] = {
                "thr": float(lam_th),
                "p_bad": float(np.mean(pr4)), "p_bad_se": mean_se(pr4)[1],
                "max_cl_frac": float(np.mean(sr4)), "P_wrap": float(np.mean(wr4)),
            }

        row = {
            "L": L, "nb": nb, "group": gname, "grp": grp, "charge2": q2, "b": b, "n_cfg": n_cfg,
            "plaq_fund": pf_m, "plaq_adj": pa_m, "frac_ref": fref_m,
            "cos_minus_half": cm_m, "cos_plus_half": cp_m,
            "full_3d_lmax": full_m, "full_3d_lmax_se": full_se,
            "b4_norm": {
                "mean": float(all_b4.mean()), "std": float(all_b4.std()),
                "q90": float(np.quantile(all_b4, 0.90)), "q95": float(np.quantile(all_b4, 0.95)),
                "q99": float(np.quantile(all_b4, 0.99)), "max": float(all_b4.max()),
            },
            "r4_raw": {
                "mean": float(all_r4.mean()), "std": float(all_r4.std()),
                "q90": float(np.quantile(all_r4, 0.90)), "q95": float(np.quantile(all_r4, 0.95)),
                "q99": float(np.quantile(all_r4, 0.99)), "max": float(all_r4.max()),
            },
            "b2_norm_mean": float(all_b2.mean()), "b2_raw_x5_mean": float(all_r2.mean()),
            "row_norm_mean": float(all_rn.mean()), "row_norm_q95": float(np.quantile(all_rn, 0.95)),
            "lam_crit_rig": lam_crit_rig, "lam_crit_c0": lam_crit_c0, "lam_crit_typ": lam_crit_typ,
            "perc_b4_norm": perc_b4, "perc_r4_raw": perc_r4,
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        if L == 8 or gname.startswith("MH5B"):
            p24 = perc_b4["24.00"]; pr16 = perc_r4["16.00"]; pct = perc_r4["crit_typ"]
            print(
                f"  [EXP1 L={L}] {gname:13s} b={b:4.2f} ({row['elapsed_s']:4.1f}s) | "
                f"full={full_m:5.2f} | b4_norm={row['b4_norm']['mean']:5.2f}(p99={row['b4_norm']['q99']:5.2f}, >24:{p24['p_bad']:.3f}/W={p24['P_wrap']:.2f}) | "
                f"r4_raw={row['r4_raw']['mean']:5.2f}(p99={row['r4_raw']['q99']:5.2f}, >16:{pr16['p_bad']:.3f}/W={pr16['P_wrap']:.2f}, >crit({lam_crit_typ:.1f}):{pct['p_bad']:.3f}/W={pct['P_wrap']:.2f})",
                flush=True,
            )

    return {"elapsed_s": time.time() - t0, "rows": rows}


# ==============================================================================
# EXPERIMENT 2A: MULTI-SCALE #174 WILSON_PIN_CASCADE (8^4 -> 4^4 -> 2^4)
# ==============================================================================
def _alloc_csr(L, dim, dspace):
    N = dim * (L ** dspace)
    nnz = N * (1 + 2 * dspace * dim)
    return np.empty(nnz, dtype=np.float64), np.empty(nnz, dtype=np.int32), np.empty(N + 1, dtype=np.int32), ctypes.c_int32(), N


def _lmin_csr(a):
    A = csr_matrix((a[0][:a[3].value], a[1][:a[3].value], a[2]), shape=(a[4], a[4]))
    if a[4] <= 64:
        ev = np.linalg.eigvalsh(A.toarray())
        return float(ev[0]), float(ev[1])
    ev = np.sort(eigsh(A, k=3, which="SA", tol=1e-6, maxiter=5000, return_eigenvectors=False))
    return float(ev[0]), float(ev[1])


def _worker_exp2a_one(args):
    grp, map_kind, b, kappa_pin, n_therm, seed = args
    lib = _get_lib_casc()
    dim = 3 if grp == 0 else 1
    pl = np.empty(6, dtype=np.float64)
    a40 = _alloc_csr(8, dim, 4); a30 = _alloc_csr(8, dim, 3)
    a41 = _alloc_csr(4, dim, 4); a31 = _alloc_csr(4, dim, 3)
    a42 = _alloc_csr(2, dim, 4); a32 = _alloc_csr(2, dim, 3)
    n_or = 2 if grp in (0, 1) else 0
    lib.wave52_cascade_8_4_2_sample(
        grp, map_kind, float(b), float(kappa_pin), n_therm, n_or, int(seed),
        pl.ctypes.data_as(c_dbl_p),
        a40[0].ctypes.data_as(c_dbl_p), a40[1].ctypes.data_as(c_i32_p), a40[2].ctypes.data_as(c_i32_p), ctypes.byref(a40[3]),
        a30[0].ctypes.data_as(c_dbl_p), a30[1].ctypes.data_as(c_i32_p), a30[2].ctypes.data_as(c_i32_p), ctypes.byref(a30[3]),
        a41[0].ctypes.data_as(c_dbl_p), a41[1].ctypes.data_as(c_i32_p), a41[2].ctypes.data_as(c_i32_p), ctypes.byref(a41[3]),
        a31[0].ctypes.data_as(c_dbl_p), a31[1].ctypes.data_as(c_i32_p), a31[2].ctypes.data_as(c_i32_p), ctypes.byref(a31[3]),
        a42[0].ctypes.data_as(c_dbl_p), a42[1].ctypes.data_as(c_i32_p), a42[2].ctypes.data_as(c_i32_p), ctypes.byref(a42[3]),
        a32[0].ctypes.data_as(c_dbl_p), a32[1].ctypes.data_as(c_i32_p), a32[2].ctypes.data_as(c_i32_p), ctypes.byref(a32[3]),
    )
    l4_0, _ = _lmin_csr(a40); l3_0, _ = _lmin_csr(a30)
    l4_1, _ = _lmin_csr(a41); l3_1, _ = _lmin_csr(a31)
    l4_2, _ = _lmin_csr(a42); l3_2, _ = _lmin_csr(a32)
    return {
        "pf": [float(pl[0]), float(pl[2]), float(pl[4])],
        "pa": [float(pl[1]), float(pl[3]), float(pl[5])],
        "l4": [l4_0, l4_1, l4_2],
        "l3": [l3_0, l3_1, l3_2],
    }


def _worker_plaq_cal(args):
    grp, b, seed = args
    lib = _get_lib_m3p5()
    b2 = np.empty(8); b4 = np.empty(8); r2 = np.empty(8); r4 = np.empty(8); rn = np.empty(32); meta = np.empty(8)
    # Reuse 4^4 thermalizer in _wave52_m3p5_percolation_kernel.so!
    # Wait: compute_norm_block_lmax works for L=4 (nb=2 -> 8 blocks)!
    lib.wave52_m3p5_sample_one(
        4, grp, 0, float(b), 120, 2 if grp in (0, 1) else 0, int(seed),
        b2.ctypes.data_as(c_dbl_p), b4.ctypes.data_as(c_dbl_p),
        r2.ctypes.data_as(c_dbl_p), r4.ctypes.data_as(c_dbl_p),
        rn.ctypes.data_as(c_dbl_p), meta.ctypes.data_as(c_dbl_p),
    )
    return float(meta[3])


def build_plaq_to_beff_curves(pool):
    """Build smooth monotone 4D Wilson <P(b)> lookup tables for SU(2), U(1), TRUE O(2) on b in [0, 6.0]."""
    b_pts = [0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2, 2.3, 2.5, 2.8, 3.2, 4.0, 5.0, 6.0]
    curves = {}
    for grp, gname in [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]:
        ps = [0.0]
        tasks = [(grp, b, 52290000 + grp * 1000 + i * 17 + s) for i, b in enumerate(b_pts[1:]) for s in range(6)]
        res = list(pool.map(_worker_plaq_cal, tasks))
        for i in range(len(b_pts) - 1):
            ps.append(float(np.mean(res[6*i:6*(i+1)])))
        # Enforce monotonicity for clean interpolation
        for i in range(1, len(ps)):
            if ps[i] < ps[i - 1]:
                ps[i] = ps[i - 1] + 1e-6
        curves[gname] = (b_pts, ps)
    return curves


def invert_plaq_to_beff(curves, gname: str, p_val: float) -> float:
    if gname not in curves:
        gname = "U(1)"
    bs, ps = curves[gname]
    if p_val <= 0.0:
        return 0.0
    if p_val >= ps[-1]:
        # Weak-coupling extrapolation: 1 - P = c / b
        c = bs[-1] * (1.0 - ps[-1])
        return c / max(1.0 - p_val, 1e-4)
    return float(np.interp(p_val, ps, bs))


def run_exp2a(pool):
    print("\n" + "=" * 104, flush=True)
    print("EXP 2A: MULTI-SCALE #174 WILSON_PIN_CASCADE (8^4 -> 4^4 -> 2^4) & ADJOINT LAPLACIAN RG FLOW", flush=True)
    print("=" * 104, flush=True)
    t0 = time.time()
    curves = build_plaq_to_beff_curves(pool)

    b_grid = [1.50, 2.00, 2.30, 2.50, 3.00]
    models = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    maps = [(0, "str2"), (1, "ape2"), (2, "sym19")]

    specs = []
    for grp, gname in models:
        for b in b_grid:
            for mk, mname in maps:
                for mode_name, alpha in [("det", 0.0), ("pin20", 20.0)]:
                    specs.append((grp, gname, b, mk, mname, mode_name, alpha * b))
    # Plus MH5B-2 adversary (fixed b1=0.2, b2=10.0, pin kappa=40.0 = alpha=20*2.0)
    for mk, mname in maps:
        for mode_name, kap in [("det", 0.0), ("pin20", 40.0)]:
            specs.append((3, "MH5B-2", 2.00, mk, mname, mode_name, kap))

    n_cfg = 12
    rows = []
    for idx, (grp, gname, b, mk, mname, mode_name, kap) in enumerate(specs):
        tp = time.time()
        tasks = [(grp, mk, b, kap, 160, 52300000 + idx * 1000 + s * 23) for s in range(n_cfg)]
        res = list(pool.map(_worker_exp2a_one, tasks))

        pf_m = [mean_se([r["pf"][j] for r in res])[0] for j in range(3)]
        pf_se = [mean_se([r["pf"][j] for r in res])[1] for j in range(3)]
        pa_m = [mean_se([r["pa"][j] for r in res])[0] for j in range(3)]
        pa_se = [mean_se([r["pa"][j] for r in res])[1] for j in range(3)]
        l4_m = [mean_se([r["l4"][j] for r in res])[0] for j in range(3)]
        l4_se = [mean_se([r["l4"][j] for r in res])[1] for j in range(3)]
        l3_m = [mean_se([r["l3"][j] for r in res])[0] for j in range(3)]
        l3_se = [mean_se([r["l3"][j] for r in res])[1] for j in range(3)]
        beff = [invert_plaq_to_beff(curves, gname, pf_m[j]) for j in range(3)]

        row = {
            "group": gname, "grp": grp, "b": b, "map": mname, "map_kind": mk,
            "pin_mode": mode_name, "kappa_pin": kap, "n_cfg": n_cfg,
            "P_fund": pf_m, "P_fund_se": pf_se,
            "b_eff_fund": beff,
            "P_adj": pa_m, "P_adj_se": pa_se,
            "lam4_0": l4_m, "lam4_0_se": l4_se,
            "lam3_0": l3_m, "lam3_0_se": l3_se,
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        if mode_name == "pin20" or (grp == 0 and b in (2.30, 3.00)):
            print(
                f"  [EXP2A] {gname:9s} b={b:.2f} {mname:5s} {mode_name:5s} ({row['elapsed_s']:4.1f}s) | "
                f"Pf={pf_m[0]:.3f}->{pf_m[1]:.3f}->{pf_m[2]:.3f} (beff={beff[0]:.2f}->{beff[1]:.2f}->{beff[2]:.2f}) | "
                f"Pa={pa_m[0]:.3f}->{pa_m[1]:.3f}->{pa_m[2]:.3f} | "
                f"4D_l0={l4_m[0]:.3f}->{l4_m[1]:.3f}->{l4_m[2]:.3f} | 3D_l0={l3_m[0]:.3f}->{l3_m[1]:.3f}->{l3_m[2]:.3f}",
                flush=True,
            )

    return {"elapsed_s": time.time() - t0, "plaq_cal_curves": curves, "rows": rows}


# ==============================================================================
# EXPERIMENT 2B + EXPERIMENT 3: 6^3 x 12 COARSE g_1, 2-TICK m_eff, 3D xi_3D
# ==============================================================================
def _worker_exp2b3_chain(args):
    Lt, Ls, grp, b, kap, n_burn, spm, n_meas, seed = args
    lib = _get_lib_casc()
    Ltc = Lt // 2
    Rmax = Ls // 2
    fops = np.empty((n_meas, 3, Lt), dtype=np.float64)
    cops = np.empty((n_meas, 4, 3, Ltc), dtype=np.float64)
    g3d = np.empty(2 * (Rmax + 1), dtype=np.float64)
    meta = np.empty(4, dtype=np.float64)
    n_or = 2 if grp in (0, 1) else 0
    lib.wave52_slice_and_3d_chain(
        Lt, Ls, grp, float(b), float(kap), n_burn, spm, n_meas, n_or, int(seed),
        fops.ctypes.data_as(c_dbl_p), cops.ctypes.data_as(c_dbl_p),
        g3d.ctypes.data_as(c_dbl_p), meta.ctypes.data_as(c_dbl_p),
    )
    # Compute per-chain connected time correlators C(dt) for fine (3 ops) & coarse (4 ch x 3 ops)!
    def _corr_t(arr):
        # arr: (n_meas, T)
        T = arr.shape[1]
        mu = float(arr.mean())
        x = arr - mu
        C = np.zeros(T // 2 + 1, dtype=np.float64)
        for dt in range(T // 2 + 1):
            C[dt] = float(np.mean(x * np.roll(x, -dt, axis=1)))
        return C, mu

    fine_C = np.zeros((3, Lt // 2 + 1), dtype=np.float64)
    for k in range(3):
        fine_C[k], _ = _corr_t(fops[:, k, :])
    coarse_C = np.zeros((4, 3, Ltc // 2 + 1), dtype=np.float64)
    for ch in range(4):
        for k in range(3):
            coarse_C[ch, k], _ = _corr_t(cops[:, ch, k, :])

    # Connected 3D middle-slice correlator: G_3D(r) - <P_sp>^2
    g3_f = g3d[:Rmax + 1] - meta[0] ** 2
    g3_a = g3d[Rmax + 1:] - meta[1] ** 2
    return {
        "fine_C": fine_C, "coarse_C": coarse_C,
        "g3_f": g3_f, "g3_a": g3_a, "meta": meta,
    }


def _jackknife_meff(C_chains: np.ndarray, t1: int, t2: int, stride: int, T_per: int):
    """
    Jackknife effective mass from chain-level correlators C_chains[:, dt]:
      - Raw log-ratio: m_raw = -log(C(t2)/C(t1)) / stride
      - Periodic cosh-exact: solve cosh(m*(T/2 - t2))/cosh(m*(T/2 - t1)) = C(t2)/C(t1)
    Returns (m_raw, se_raw, m_cosh, se_cosh) or None if C(t2) <= 0!
    """
    n = C_chains.shape[0]
    C_mean = C_chains.mean(axis=0)
    c1, c2 = float(C_mean[t1]), float(C_mean[t2])
    if c1 <= 1e-14 or c2 <= 1e-14 or c2 >= c1:
        return None, None, None, None

    def _solve_cosh(ratio):
        # Solve cosh(m*(T/2 - t2)) / cosh(m*(T/2 - t1)) = ratio by bisection
        a1 = 0.5 * T_per - t1
        a2 = 0.5 * T_per - t2
        if a1 <= a2:
            return -math.log(ratio) / float(stride)
        lo, hi = 0.0, 15.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            val = math.cosh(mid * a2) / math.cosh(mid * a1)
            if val > ratio:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    m_raw = -math.log(c2 / c1) / float(stride)
    m_cosh = _solve_cosh(c2 / c1)
    j_raw, j_cosh = [], []
    for i in range(n):
        cm = (C_chains.sum(axis=0) - C_chains[i]) / (n - 1.0)
        if cm[t1] > 1e-14 and cm[t2] > 1e-14 and cm[t2] < cm[t1]:
            r = float(cm[t2] / cm[t1])
            j_raw.append(-math.log(r) / float(stride))
            j_cosh.append(_solve_cosh(r))
    if len(j_raw) == n:
        se_raw = float(math.sqrt((n - 1.0) / n * np.sum((np.array(j_raw) - np.mean(j_raw)) ** 2)))
        se_cosh = float(math.sqrt((n - 1.0) / n * np.sum((np.array(j_cosh) - np.mean(j_cosh)) ** 2)))
    else:
        se_raw, se_cosh = None, None
    return m_raw, se_raw, m_cosh, se_cosh


def run_exp2b_and_exp3(pool):
    print("\n" + "=" * 104, flush=True)
    print("EXP 2B + EXP 3: 6^3 x 12 COARSE-SLICE g_1, 2-TICK EFFECTIVE MASS, & 3D MIDDLE-SLICE xi_3D", flush=True)
    print("=" * 104, flush=True)
    t0 = time.time()

    b_grid = [1.05, 1.25, 1.4445, 1.50, 2.00, 2.30]
    specs = []
    for b in b_grid:
        specs.append((0, "SU(2)", b, 20.0 * b))
        specs.append((1, "U(1)", b, 20.0 * b))
        specs.append((2, "TRUE_O(2)", b, 20.0 * b))
    specs.append((3, "MH5B-2", 2.00, 40.0))

    Lt, Ls = 12, 6
    n_chains = 12
    n_burn = 150
    spm = 3
    n_meas = 550
    op_names = ["pl_fund", "pl_adj", "poly_fund"]
    ch_names = ["str2_pin20", "ape2_pin20", "sym19_pin20", "ape2_det"]

    rows = []
    for idx, (grp, gname, b, kap) in enumerate(specs):
        tp = time.time()
        tasks = [
            (Lt, Ls, grp, b, kap, n_burn, spm, n_meas, 52400000 + idx * 1000 + c * 29)
            for c in range(n_chains)
        ]
        res = list(pool.map(_worker_exp2b3_chain, tasks))

        # 1. Fine 2-tick effective masses (Exp 3!)
        fine_out = {}
        for k, oname in enumerate(op_names):
            Cc = np.array([r["fine_C"][k] for r in res])  # (12, 7)
            c_m = [float(Cc[:, dt].mean()) for dt in range(7)]
            c_se = [mean_se(Cc[:, dt])[1] for dt in range(7)]
            m02_r, m02_rse, m02_c, m02_cse = _jackknife_meff(Cc, 0, 2, 2, Lt)
            m24_r, m24_rse, m24_c, m24_cse = _jackknife_meff(Cc, 2, 4, 2, Lt)
            m01_r, m01_rse, m01_c, m01_cse = _jackknife_meff(Cc, 0, 1, 1, Lt)
            m12_r, m12_rse, m12_c, m12_cse = _jackknife_meff(Cc, 1, 2, 1, Lt)
            fine_out[oname] = {
                "C_mean": c_m, "C_se": c_se,
                "C2_over_C0": c_m[2] / max(c_m[0], 1e-18),
                "m2tick_02_raw": m02_r, "m2tick_02_raw_se": m02_rse,
                "m2tick_02_cosh": m02_c, "m2tick_02_cosh_se": m02_cse,
                "m2tick_24_raw": m24_r, "m2tick_24_raw_se": m24_rse,
                "m2tick_24_cosh": m24_c, "m2tick_24_cosh_se": m24_cse,
                "m1tick_01_cosh": m01_c, "m1tick_12_cosh": m12_c,
            }

        # 2. 3D middle-slice connected plaquette-plaquette decay length xi_3D(b) (Exp 3!)
        g3f_c = np.array([r["g3_f"] for r in res])  # (12, 4)
        g3a_c = np.array([r["g3_a"] for r in res])
        g3f_m = [float(g3f_c[:, r].mean()) for r in range(4)]
        g3f_se = [mean_se(g3f_c[:, r])[1] for r in range(4)]
        g3a_m = [float(g3a_c[:, r].mean()) for r in range(4)]
        g3a_se = [mean_se(g3a_c[:, r])[1] for r in range(4)]
        m3f_01, m3f_01_se, m3f_01_c, _ = _jackknife_meff(g3f_c, 0, 1, 1, Ls)
        m3f_12, m3f_12_se, m3f_12_c, _ = _jackknife_meff(g3f_c, 1, 2, 1, Ls)
        m3a_01, m3a_01_se, m3a_01_c, _ = _jackknife_meff(g3a_c, 0, 1, 1, Ls)
        m3a_12, m3a_12_se, m3a_12_c, _ = _jackknife_meff(g3a_c, 1, 2, 1, Ls)
        xi3d_f = (1.0 / m3f_12_c) if (m3f_12_c and m3f_12_c > 1e-6) else None
        xi3d_a = (1.0 / m3a_12_c) if (m3a_12_c and m3a_12_c > 1e-6) else None

        # 3. Coarse-slice (3^3 x 6) decay rate g_1 (Exp 2B!)
        coarse_out = {}
        for ch, cname in enumerate(ch_names):
            coarse_out[cname] = {}
            for k, oname in enumerate(op_names):
                Cc = np.array([r["coarse_C"][ch, k] for r in res])  # (12, 4)
                c_m = [float(Cc[:, dt].mean()) for dt in range(4)]
                c_se = [mean_se(Cc[:, dt])[1] for dt in range(4)]
                g01_r, g01_rse, g01_c, g01_cse = _jackknife_meff(Cc, 0, 1, 1, Lt // 2)
                g12_r, g12_rse, g12_c, g12_cse = _jackknife_meff(Cc, 1, 2, 1, Lt // 2)
                coarse_out[cname][oname] = {
                    "C_mean": c_m, "C_se": c_se,
                    "C1_over_C0": c_m[1] / max(c_m[0], 1e-18),
                    "C2_over_C0": c_m[2] / max(c_m[0], 1e-18),
                    "g1_01_cosh": g01_c, "g1_01_cosh_se": g01_cse,
                    "g1_12_cosh": g12_c, "g1_12_cosh_se": g12_cse,
                }

        row = {
            "group": gname, "grp": grp, "b": b, "Lt": Lt, "Ls": Ls,
            "P_4d_fund": float(np.mean([r["meta"][2] for r in res])),
            "P_4d_adj": float(np.mean([r["meta"][3] for r in res])),
            "fine": fine_out,
            "g3d": {
                "fund": g3f_m, "fund_se": g3f_se, "m3d_f_01": m3f_01_c, "m3d_f_12": m3f_12_c, "xi3d_fund": xi3d_f,
                "adj": g3a_m, "adj_se": g3a_se, "m3d_a_01": m3a_01_c, "m3d_a_12": m3a_12_c, "xi3d_adj": xi3d_a,
            },
            "coarse": coarse_out,
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)

        def _fmt(v): return f"{v:.3f}" if v is not None else "N/A  "
        g_ap_f = coarse_out["ape2_pin20"]["pl_fund"]["g1_01_cosh"]
        g_ap_a = coarse_out["ape2_pin20"]["pl_adj"]["g1_01_cosh"]
        g_s19_a = coarse_out["sym19_pin20"]["pl_adj"]["g1_01_cosh"]
        print(
            f"  [EXP2B+3] {gname:9s} b={b:6.4f} ({row['elapsed_s']:4.1f}s) | "
            f"2t-m(pl_f/pl_a/po)={_fmt(fine_out['pl_fund']['m2tick_02_cosh'])}/{_fmt(fine_out['pl_adj']['m2tick_02_cosh'])}/{_fmt(fine_out['poly_fund']['m2tick_02_cosh'])} | "
            f"xi3D(f/a)={_fmt(xi3d_f)}/{_fmt(xi3d_a)} | "
            f"coarse g1(ape_f/ape_a/s19_a)={_fmt(g_ap_f)}/{_fmt(g_ap_a)}/{_fmt(g_s19_a)}",
            flush=True,
        )

    return {"elapsed_s": time.time() - t0, "rows": rows}


# ==============================================================================
# EXPERIMENT 2C: DIRECT FINITE-BOX #172 WILSON_MIRROR_LOOPS D_n (4^3 x 7 & 4^3 x 12)
# ==============================================================================
def _worker_exp2c_chain(args):
    Lt, Ls, n_sep, grp, b, n_burn, spm, n_meas, seed = args
    lib = _get_lib_casc()
    dn = np.empty(6, dtype=np.float64)
    n_or = 2 if grp in (0, 1) else 0
    lib.wave52_mirror_loops_chain(
        Lt, Ls, n_sep, grp, float(b), n_burn, spm, n_meas, n_or, int(seed),
        dn.ctypes.data_as(c_dbl_p),
    )
    return dn


def run_exp2c(pool):
    print("\n" + "=" * 104, flush=True)
    print("EXP 2C: DIRECT FINITE-BOX #172 WILSON_MIRROR_LOOPS D_n (4^3 x 7 n=1 & 4^3 x 12 n=1,2)", flush=True)
    print("=" * 104, flush=True)
    t0 = time.time()

    b_grid = [1.50, 2.00, 2.30]
    models = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    box_modes = [(7, 1, "T7_n1_m5"), (12, 1, "T12_n1_m10"), (12, 2, "T12_n2_m5")]
    labels = ["std_loc_fund", "std_loc_adj", "std_all_poly", "hi_loc_fund", "hi_loc_adj", "hi_all_poly"]

    specs = []
    for grp, gname in models:
        for b in b_grid:
            for Lt, n_sep, btag in box_modes:
                specs.append((grp, gname, b, Lt, n_sep, btag))
    for Lt, n_sep, btag in box_modes:
        specs.append((3, "MH5B-2", 2.00, Lt, n_sep, btag))

    rows = []
    for idx, (grp, gname, b, Lt, n_sep, btag) in enumerate(specs):
        tp = time.time()
        tasks = [
            (Lt, 4, n_sep, grp, b, 150, 2, 800, 52500000 + idx * 1000 + c * 37)
            for c in range(12)
        ]
        res = np.array(list(pool.map(_worker_exp2c_chain, tasks)))  # (12, 6)
        stats = {}
        for k, lb in enumerate(labels):
            m, se = mean_se(res[:, k])
            stats[lb] = {"mean": m, "se": se, "z_pos": m / max(se, 1e-18)}
        row = {
            "group": gname, "grp": grp, "b": b, "Lt": Lt, "Ls": 4, "n_sep": n_sep, "box_tag": btag,
            "Dn": stats, "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        print(
            f"  [EXP2C] {gname:9s} b={b:.2f} {btag:10s} ({row['elapsed_s']:4.1f}s) | "
            f"hi_loc_f={stats['hi_loc_fund']['mean']:+.5f}±{stats['hi_loc_fund']['se']:.5f} | "
            f"hi_loc_adj={stats['hi_loc_adj']['mean']:+.5f}±{stats['hi_loc_adj']['se']:.5f} | "
            f"hi_all={stats['hi_all_poly']['mean']:+.5f}±{stats['hi_all_poly']['se']:.5f}",
            flush=True,
        )

    # Compute effective mirror-loop decay rate -log(D_2 / D_1) on T=12 (n=1 -> n=2)!
    rates = []
    for gname, b in [(gn, bb) for _, gn in models for bb in b_grid] + [("MH5B-2", 2.00)]:
        r1 = next(r for r in rows if r["group"] == gname and abs(r["b"] - b) < 1e-9 and r["box_tag"] == "T12_n1_m10")
        r2 = next(r for r in rows if r["group"] == gname and abs(r["b"] - b) < 1e-9 and r["box_tag"] == "T12_n2_m5")
        rt = {"group": gname, "b": b}
        for lb in ["hi_loc_fund", "hi_loc_adj", "hi_all_poly"]:
            d1, s1 = r1["Dn"][lb]["mean"], r1["Dn"][lb]["se"]
            d2, s2 = r2["Dn"][lb]["mean"], r2["Dn"][lb]["se"]
            if d1 > 0 and d2 > 0:
                val = -math.log(d2 / d1)
                se = math.hypot(s1 / d1, s2 / d2)
            else:
                val, se = None, None
            rt[lb] = {"D1": d1, "D2": d2, "gamma_mirror": val, "se": se}
        rates.append(rt)

    return {"elapsed_s": time.time() - t0, "rows": rows, "mirror_rates_T12": rates}


def main():
    t0 = time.time()
    st = run_selftests()

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e1 = run_exp1(pool)
        e2a = run_exp2a(pool)
        e2b3 = run_exp2b_and_exp3(pool)
        e2c = run_exp2c(pool)

    out = {
        "wave": 52,
        "label": "WAVE52_MECHANISM_CASCADE_AND_M3P5_LAB",
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": time.time() - t0,
        "selftests": st,
        "exp1_m3p5_percolation": e1,
        "exp2a_pin_cascade_8_4_2": e2a,
        "exp2b3_slice_g1_2tick_xi3d": e2b3,
        "exp2c_mirror_loops_172": e2c,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print("\n" + "=" * 104, flush=True)
    print(f"WAVE 52 MECHANISM DISCOVERY LAB COMPLETED IN {out['total_elapsed_s']:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 104, flush=True)


if __name__ == "__main__":
    main()
