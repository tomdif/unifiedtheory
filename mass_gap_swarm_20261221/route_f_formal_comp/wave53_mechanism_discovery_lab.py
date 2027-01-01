#!/usr/bin/env python3
"""
wave53_mechanism_discovery_lab.py

Wave 53 Mechanism Discovery Lab (12-Core C-Accelerated, EMPIRICAL DIAGNOSTIC):
  Exp 1: Direct Exact 2-Slice Open 5^3 Finite-Seed Benchmark of OpenAI #176 §4 Eq. (7)
         (||C_2||_{HS}^2 / t_2^2 <= 0.00267929) across b in {0.842, 1.05, 1.15, 1.25,
         1.40, 1.50, 1.80, 2.00} on SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2) vs MH5B-2,
         with exact zero-bias U-statistic covariance products, shell-by-shell breakdown
         (1-plaq fund, 1-plaq adj/q=2, 1x2 rect & cross, P_5 winding, and stratified
         2-plaquette edge-disjoint vacuum-cloud & 2-particle convergence checks!).
  Exp 2A: Weak-Coupling Asymptotic-Freedom Running in #174 polar_ape2(1/4) (det, pin20, pin5b)
          on 8^4 -> 4^4 -> 2^4 at b in {3.00, 4.00, 6.00} on SU(2) vs U(1) vs TRUE O(2),
          with exact high-precision 4D 8^4 plaquette calibration curve & exact 4D/3D
          adjoint covariant Laplacian gap lambda_0(-Delta_{U_j}^{adj}) at j = 0, 1, 2.
  Exp 2B: Clean Neutral-Photon Control Test on 6^3 x 12 (b = 1.50, 2.00, 2.30 + MH5B-2):
          p_min = (2pi/6, 0, 0) transverse C-odd q=1 & q=2 magnetic plaquettes
          (verifying E_phot(L=6) = 2 asinh(sin(pi/6)) = 0.9624 on U(1), TRUE O(2), & MH5B-2!),
          plus strictly gauge-invariant neutral charge-2/adjoint Polyakov loops & SU(2) glueballs.
  Exp 3: Non-Perturbative Map of #180-#181 Short-Circle Transition (m = 2, 3, 4, 5 on m x 6^3
         across b = 1.50, 1.80, 2.00, 2.20, 2.30, 2.50, 3.00): <|W|>, chi_W, Binder U_4(W),
         and exact #180 Eq. (2) Weiss potential <V_m(theta_x)> on SU(2) vs U(1) vs TRUE O(2).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy.sparse import csr_matrix, eye as sp_eye
from scipy.sparse.linalg import eigsh
from scipy.special import iv

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_5CUBE = os.path.join(BASE_DIR, "_wave53_5cube_seed_kernel.so")
SO_AFPC  = os.path.join(BASE_DIR, "_wave53_af_photon_circle_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave53_mechanism_discovery_results.json")

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)", 3: "MH5B-2"}
NCH_TOT = 30
NP5_CH = 5
NS = 125

# ---------- Exact Peter-Weyl Eigenvalues c_i(b) ----------
def compute_mh5b2_coeffs():
    n = 512
    th = np.linspace(0.0, 2.0 * math.pi, n, endpoint=False)
    w = np.exp(0.2 * np.cos(th) + 10.0 * np.cos(2.0 * th))
    w /= np.sum(w)
    c1 = float(np.sum(w * np.cos(th)))
    c2 = float(np.sum(w * np.cos(2.0 * th)))
    return c1, c2

MH5B2_C1, MH5B2_C2 = compute_mh5b2_coeffs()

def get_pw_coeffs(grp, b):
    if grp == 0:
        c1 = float(iv(2, b) / iv(1, b))
        c2 = float(iv(3, b) / iv(1, b))
        return {"c1": c1, "c2": c2, "cdet": 0.0}
    elif grp == 1:
        c1 = float(iv(1, b) / iv(0, b))
        c2 = float(iv(2, b) / iv(0, b))
        return {"c1": c1, "c2": c2, "cdet": 0.0}
    elif grp == 2:
        i0 = float(iv(0, b))
        c1 = float(iv(1, b) / (i0 + 1.0))
        c2 = float(iv(2, b) / (i0 + 1.0))
        cdet = float((i0 - 1.0) / (i0 + 1.0))
        return {"c1": c1, "c2": c2, "cdet": cdet}
    else:
        return {"c1": MH5B2_C1, "c2": MH5B2_C2, "cdet": 0.0}

# ---------- Exact Edge-Disjoint 2-Plaquette Stratification on 5^3 ----------
def build_edge_disjoint_pairs():
    """Enumerate all 362 plaquettes on 5^3 edge-disjoint from p0 = ((0,0,0), xy),
    group into symmetry/distance strata, and return a 48-element representative list
    with exact stratum multiplicities summing to 362 (so unordered pairs = 375*362/2 = 67875).
    """
    def plaq_edges(x, y, z, pl):
        # pl=0: (0,1), pl=1: (0,2), pl=2: (1,2)
        dirs = [(0, 1), (0, 2), (1, 2)]
        a, b = dirs[pl]
        c = [x, y, z]
        ca = c.copy(); ca[a] = (ca[a] + 1) % 5
        cb = c.copy(); cb[b] = (cb[b] + 1) % 5
        return {
            (tuple(c), a), (tuple(ca), b), (tuple(cb), a), (tuple(c), b)
        }
    e0 = plaq_edges(0, 0, 0, 0)
    strata = {}
    for dx in range(5):
        for dy in range(5):
            for dz in range(5):
                for pl in range(3):
                    ep = plaq_edges(dx, dy, dz, pl)
                    if e0.isdisjoint(ep):
                        sx = min(dx, 5 - dx)
                        sy = min(dy, 5 - dy)
                        sz = min(dz, 5 - dz)
                        # symmetry key preserving plaquette orientation relative to xy
                        if pl == 0:
                            key = (0, min(sx, sy), max(sx, sy), sz)
                        else:
                            # pl=1 (xz) or pl=2 (yz): identical by x<->y symmetry of p0=xy
                            key = (1, sx if pl == 1 else sy, sy if pl == 1 else sx, sz)
                        strata.setdefault(key, []).append((dx, dy, dz, pl))
    # Sort keys and pick 1 representative per stratum (there are ~42 strata -> <= 48!)
    keys = sorted(strata.keys())
    reps = []
    mults = []
    for k in keys:
        reps.append(strata[k][0])
        mults.append(len(strata[k]))
    assert sum(mults) == 362, f"Expected 362 edge-disjoint plaquettes, got {sum(mults)}"
    return reps, mults

PAIR2_REPS, PAIR2_MULTS = build_edge_disjoint_pairs()

# ---------- Exact #180 Eq. (2) Weiss Potential V_m(t), A_m, tau_m ----------
def compute_weiss_table(m, n_k=40, n_tab=4097):
    """Exact 3D midpoint quadrature of #180 Eq. (2):
       omega(k) = 2 asinh(sqrt(sum_{i=1}^3 sin^2(k_i/2)))
       V_m(t) = 2 * int_{[0,pi]^3} log(1 + sin^2(t) / sinh^2(m*omega(k)/2)) d^3k / pi^3
    """
    ks = (np.arange(n_k) + 0.5) * (math.pi / n_k)
    s2 = np.sin(0.5 * ks) ** 2
    grid = s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
    omega = 2.0 * np.arcsinh(np.sqrt(grid))
    sh2 = np.sinh(0.5 * m * omega) ** 2
    inv_sh2 = (1.0 / sh2).ravel()
    w = 2.0 / float(n_k ** 3)

    ts = np.linspace(0.0, math.pi, n_tab)
    st2 = np.sin(ts) ** 2
    # Evaluate in chunks to stay memory-light
    Vm = np.empty(n_tab, dtype=np.float64)
    chunk = 256
    for i0 in range(0, n_tab, chunk):
        i1 = min(n_tab, i0 + chunk)
        # shape (chunk, n_k^3)
        Vm[i0:i1] = w * np.sum(np.log1p(st2[i0:i1, None] * inv_sh2[None, :]), axis=1)

    dt = math.pi / (n_tab - 1)
    # Trapezoidal A_m = int_0^pi sqrt(V_m(t)) dt
    sqV = np.sqrt(np.maximum(0.0, Vm))
    A_m = float(np.trapz(sqV, ts))
    # Haar expectations: SU(2) (2/pi) sin^2 t, U(1) (1/pi)
    Vm_haar_su2 = float((2.0 / math.pi) * np.trapz(Vm * (np.sin(ts) ** 2), ts))
    Vm_haar_u1  = float((1.0 / math.pi) * np.trapz(Vm, ts))
    Vm_half = float(Vm[n_tab // 2])
    return Vm, {
        "m": m, "Vm_pi_over_2": Vm_half, "A_m": A_m,
        "asymp_coef": math.sqrt(2.0) * (m ** 1.5) * A_m, # -> (pi^2/3)*sqrt(2/3) = 2.68615
        "Vm_haar_su2": Vm_haar_su2, "Vm_haar_u1": Vm_haar_u1,
    }

# ---------- Ctypes Loaders ----------
def load_5cube_lib():
    lib = ctypes.CDLL(SO_5CUBE)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.selftest_5cube_dft_and_gauge.argtypes = [dp]
    lib.selftest_5cube_dft_and_gauge.restype = None
    lib.run_5cube_2slice_chain.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        ctypes.c_int, ip, dp, dp, dp, dp,
    ]
    lib.run_5cube_2slice_chain.restype = None
    return lib

def load_afpc_lib():
    lib = ctypes.CDLL(SO_AFPC)
    dp = ctypes.POINTER(ctypes.c_double)
    i32p = ctypes.POINTER(ctypes.c_int32)
    vp = ctypes.c_void_p

    lib.measure_4d_plaq_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp,
    ]
    lib.measure_4d_plaq_chain.restype = None

    lib.cascade8_alloc.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ]
    lib.cascade8_alloc.restype = vp

    lib.cascade8_free.argtypes = [vp]
    lib.cascade8_free.restype = None

    lib.cascade8_step_and_measure.argtypes = [
        vp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, dp,
        dp, i32p, i32p, i32p, dp, i32p, i32p, i32p,
        dp, i32p, i32p, i32p, dp, i32p, i32p, i32p,
        dp, i32p, i32p, i32p, dp, i32p, i32p, i32p,
    ]
    lib.cascade8_step_and_measure.restype = None

    lib.run_photon_control_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp,
    ]
    lib.run_photon_control_chain.restype = None

    lib.run_short_circle_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        dp, ctypes.c_int, dp,
    ]
    lib.run_short_circle_chain.restype = None
    return lib

# ---------- Exact Unbiased U-Statistic + Leave-One-Out Jackknife ----------
def ustat_sq_sum(arr_chains, weights):
    """arr_chains: shape (M, ...) independent chains; weights: shape (...) broadcastable.
    Computes unbiased U-stat estimate of sum(weights * E[X]^2) and exact jackknife SE.
    """
    M = arr_chains.shape[0]
    S1 = np.sum(arr_chains, axis=0)
    S2 = np.sum(arr_chains * arr_chains, axis=0)
    u_full = (S1 * S1 - S2) / (M * (M - 1))
    val = float(np.sum(weights * u_full))
    # Leave-one-out jackknife
    jvals = np.empty(M, dtype=np.float64)
    denom = (M - 1) * (M - 2)
    for j in range(M):
        s1_j = S1 - arr_chains[j]
        s2_j = S2 - arr_chains[j] * arr_chains[j]
        u_j = (s1_j * s1_j - s2_j) / denom
        jvals[j] = float(np.sum(weights * u_j))
    jmean = float(np.mean(jvals))
    se = math.sqrt(((M - 1.0) / M) * float(np.sum((jvals - jmean) ** 2)))
    return val, se, jvals

# ---------- Worker for Experiment 1 (One (grp, b) Point = M=16 Chains) ----------
def worker_exp1_point(args):
    grp, b, b_mag, b_elec, n_chains, n_therm, n_meas, n_skip, base_seed = args
    t0 = time.time()
    lib = load_5cube_lib()
    n_pairs = len(PAIR2_REPS)
    pair_arr = np.array(PAIR2_REPS, dtype=np.int32).ravel()
    pair_ptr = pair_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

    means_c = np.zeros((n_chains, NCH_TOT), dtype=np.float64)
    cov_loc_c = np.zeros((n_chains, NCH_TOT, NCH_TOT, NS), dtype=np.float64)
    cov_p5_c = np.zeros((n_chains, 3, NP5_CH, NP5_CH, 25), dtype=np.float64)
    pair2_c = np.zeros((n_chains, n_pairs, 4), dtype=np.float64)

    for m in range(n_chains):
        seed = base_seed + 1000003 * m
        lib.run_5cube_2slice_chain(
            grp, b_mag, b_elec, n_therm, n_meas, n_skip, seed,
            n_pairs, pair_ptr,
            means_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cov_loc_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cov_p5_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pair2_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )

    pw = get_pw_coeffs(grp, b)
    c1, c2, cdet = pw["c1"], pw["c2"], pw["cdet"]

    # Channel d_k weights for each of the 30 local channels
    d_loc = np.zeros(NCH_TOT, dtype=np.float64)
    d_loc[0:3] = c1 ** 4
    d_loc[3:6] = c2 ** 4
    if grp == 1 or grp == 3:
        d_loc[6:9] = c1 ** 4
        d_loc[9:12] = c2 ** 4
    elif grp == 2:
        d_loc[6:9] = cdet ** 4
    d_loc[12:18] = c1 ** 6
    if grp == 1:
        d_loc[18:24] = c1 ** 6
    elif grp == 2:
        d_loc[18:24] = cdet ** 6
    elif grp == 3:
        d_loc[18:24] = c2 ** 6
        d_loc[24:30] = c2 ** 6

    d_p5 = np.zeros(NP5_CH, dtype=np.float64)
    d_p5[0] = c1 ** 5
    d_p5[1] = c2 ** 5
    if grp == 1 or grp == 3:
        d_p5[2] = c1 ** 5
        d_p5[3] = c2 ** 5
    elif grp == 2:
        d_p5[2] = cdet ** 5

    # Displacement masks on 5^3: d0 (Delta=0), adj (sup-dist <= 1, not same), dist (sup-dist == 2)
    dx = np.arange(5)[:, None, None]
    dy = np.arange(5)[None, :, None]
    dz = np.arange(5)[None, None, :]
    sup_d = np.maximum(np.maximum(np.minimum(dx, 5 - dx), np.minimum(dy, 5 - dy)), np.minimum(dz, 5 - dz)).ravel()
    mask_d0 = (sup_d == 0).astype(np.float64)
    mask_adj = (sup_d <= 1).astype(np.float64)
    mask_dist = (sup_d == 2).astype(np.float64)

    # Single-channel vacuum expectation values & t_2 components (unbiased U-stat for E[Psi]^2!)
    mean_avg = np.mean(means_c, axis=0)
    mean_se = np.std(means_c, axis=0, ddof=1) / math.sqrt(n_chains)
    x_ch = np.zeros(NCH_TOT, dtype=np.float64)
    for c in range(NCH_TOT):
        if d_loc[c] > 0.0:
            v, _, _ = ustat_sq_sum(means_c[:, c], 1.0)
            x_ch[c] = d_loc[c] * max(0.0, v)

    t2_pl_fund = float(NS * np.sum(x_ch[0:3]))
    t2_pl_adj  = float(NS * np.sum(x_ch[3:6]))
    t2_pl_det  = float(NS * np.sum(x_ch[6:9])) if grp == 2 else 0.0
    t2_rect    = float(NS * np.sum(x_ch[12:30]))
    t2_lower_1body = 1.0 + t2_pl_fund + t2_pl_adj + t2_pl_det + t2_rect
    # Product-factorized (independent-site) estimate of full t_2 (includes disjoint vacuum clouds)
    log_t2_prod = float(NS * np.sum(np.log1p(x_ch)))
    t2_prod_est = math.exp(min(log_t2_prod, 700.0))

    # Exact weight matrices for shells (factor NS = 125 for translation summation!)
    # Shell 1: 1-plaq fund-fund (channels 0..2, plus 6..8 sin1 for U(1)/MH5B2)
    idx_s1 = [0, 1, 2] + ([6, 7, 8] if grp in (1, 3) else [])
    idx_s2 = [3, 4, 5] + ([9, 10, 11] if grp in (1, 3) else [])
    idx_det = [6, 7, 8] if grp == 2 else []
    idx_s3 = list(range(12, 18)) + (list(range(18, 24)) if grp in (1, 2) else (list(range(18, 30)) if grp == 3 else []))

    def shell_sum(rows, cols, d_mask=None, dress=False):
        sub = cov_loc_c[:, rows, :, :][:, :, cols, :] # (M, nr, nc, 125)
        wr = d_loc[rows] / (1.0 + x_ch[rows]) if dress else d_loc[rows]
        wc = d_loc[cols] / (1.0 + x_ch[cols]) if dress else d_loc[cols]
        W = (NS * wr[:, None] * wc[None, :])[:, :, None] * (np.ones(NS) if d_mask is None else d_mask)[None, None, :]
        return ustat_sq_sum(sub, W)

    # Shell 1 breakdown: total, same-plaq (a==b, d=0), adjacent (not same, sup<=1), distant (sup==2)
    s1_tot, s1_se, s1_j = shell_sum(idx_s1, idx_s1, None, False)
    s1_dr,  s1_dr_se, _ = shell_sum(idx_s1, idx_s1, None, True)
    # Same plaquette only
    eye_s1 = np.eye(len(idx_s1))
    sub_s1 = cov_loc_c[:, idx_s1, :, :][:, :, idx_s1, :]
    w_s1_base = NS * (d_loc[idx_s1][:, None] * d_loc[idx_s1][None, :])
    s1_same, s1_same_se, _ = ustat_sq_sum(sub_s1, (w_s1_base * eye_s1)[:, :, None] * mask_d0[None, None, :])
    w_adj_only = w_s1_base[:, :, None] * mask_adj[None, None, :] - (w_s1_base * eye_s1)[:, :, None] * mask_d0[None, None, :]
    s1_adj, s1_adj_se, _ = ustat_sq_sum(sub_s1, w_adj_only)
    s1_dist, s1_dist_se, _ = ustat_sq_sum(sub_s1, w_s1_base[:, :, None] * mask_dist[None, None, :])

    # Shell 2: 1-plaq adj-adj (plus det-det for O(2)) & Shell 1-2 cross
    s2_tot, s2_se, s2_j = shell_sum(idx_s2, idx_s2, None, False)
    s2_dr,  s2_dr_se, _ = shell_sum(idx_s2, idx_s2, None, True)
    s12_cross, s12_se, s12_j = shell_sum(idx_s1, idx_s2, None, False)
    s12_cross *= 2.0; s12_se *= 2.0; s12_j *= 2.0
    s12_dr, _, _ = shell_sum(idx_s1, idx_s2, None, True); s12_dr *= 2.0

    s_det, s_det_se, s_det_j = (0.0, 0.0, np.zeros(n_chains))
    s_det_dr = 0.0
    if idx_det:
        s_det, s_det_se, s_det_j = shell_sum(idx_det, idx_det, None, False)
        s_det_dr, _, _ = shell_sum(idx_det, idx_det, None, True)

    # Shell 3: 1x2 rect-rect & 1x1-1x2 cross
    s3_rr, s3_rr_se, s3_rr_j = shell_sum(idx_s3, idx_s3, None, False)
    s3_rr_dr, _, _ = shell_sum(idx_s3, idx_s3, None, True)
    idx_1pl_all = idx_s1 + idx_s2 + idx_det
    s3_pr, s3_pr_se, s3_pr_j = shell_sum(idx_1pl_all, idx_s3, None, False)
    s3_pr *= 2.0; s3_pr_se *= 2.0; s3_pr_j *= 2.0
    s3_pr_dr, _, _ = shell_sum(idx_1pl_all, idx_s3, None, True); s3_pr_dr *= 2.0

    # Shell 4: Length-5 spatial winding loops P_5 (3 axes x 25 transverse sites -> mult 25 per axis!)
    W_p5 = 25.0 * (d_p5[:, None] * d_p5[None, :])[None, :, :, None] * np.ones((3, 1, 1, 25))
    s4_tot, s4_se, s4_j = ustat_sq_sum(cov_p5_c, W_p5)
    # Break down P5 into fund (0,2) vs adj (1,3)
    W_p5_f = np.zeros_like(W_p5)
    for ch in ([0] if grp == 0 else ([0, 2] if grp in (1, 3) else [0])):
        W_p5_f[:, ch, ch, :] = W_p5[:, ch, ch, :]
    s4_fund, s4_fund_se, _ = ustat_sq_sum(cov_p5_c, W_p5_f)
    W_p5_a = np.zeros_like(W_p5)
    for ch in ([1] if grp in (0, 2) else [1, 3]):
        W_p5_a[:, ch, ch, :] = W_p5[:, ch, ch, :]
    s4_adj, s4_adj_se, _ = ustat_sq_sum(cov_p5_c, W_p5_a)
    s4_det = 0.0
    if grp == 2:
        W_p5_d = np.zeros_like(W_p5); W_p5_d[:, 2, 2, :] = W_p5[:, 2, 2, :]
        s4_det, _, _ = ustat_sq_sum(cov_p5_c, W_p5_d)

    # Shell 5: Stratified 2-plaquette edge-disjoint pairs (vacuum-cloud check + connected 2-particle)
    # Unordered pairs total = 375 * 362 / 2 = 67875; stratum j has weight 375 * PAIR2_MULTS[j] / 2
    mult_arr = np.array(PAIR2_MULTS, dtype=np.float64) * (375.0 / 2.0)
    # Chain-by-chain raw 2-plaq Cov2 and connected 2-particle residual:
    # Cov2_raw = pair2_c[:,:,1]; dressing = E2[chi]^2 * (2*Cov2(0) + 2*Cov2(delta))
    m_pl0 = means_c[:, 0][:, None] # (M, 1)
    cov2_raw = pair2_c[:, :, 1]
    cov2_dress = (m_pl0 * m_pl0) * (2.0 * pair2_c[:, :, 2] + 2.0 * pair2_c[:, :, 3])
    cov2_conn = cov2_raw - cov2_dress
    # Dressing ratio averaged over distant pairs (last 10 strata)
    mean_raw_tot = float(np.mean(cov2_raw[:, -10:]))
    mean_dr_tot  = float(np.mean(cov2_dress[:, -10:]))
    dress_ratio = (mean_raw_tot / mean_dr_tot) if abs(mean_dr_tot) > 1e-12 else None
    # Unbiased U-stat for Shell 5 diagonal connected 2-particle contribution: d_{p1,p2}^2 = c1^16
    s5_conn_diag, s5_conn_se, s5_j = ustat_sq_sum(cov2_conn, mult_arr * (c1 ** 16))
    s5_raw_diag, _, _ = ustat_sq_sum(cov2_raw, mult_arr * (c1 ** 16))

    # Grand totals across shells 1..4 (+ connected shell 5!)
    tot_j = s1_j + s2_j + s12_j + s_det_j + s3_rr_j + s3_pr_j + s4_j + s5_j
    tot_t2_1 = float(s1_tot + s2_tot + s12_cross + s_det + s3_rr + s3_pr + s4_tot + s5_conn_diag)
    tot_t2_1_se = math.sqrt(((n_chains - 1.0) / n_chains) * float(np.sum((tot_j - np.mean(tot_j)) ** 2)))
    tot_dressed = float(s1_dr + s2_dr + s12_dr + s_det_dr + s3_rr_dr + s3_pr_dr + s4_tot + s5_conn_diag)
    tot_raw_1body = tot_t2_1 / (t2_lower_1body ** 2)

    # Same-plaquette single covariance diagnostic (for ST1 b_mag=0 analytic comparison!)
    diag_cov_f = float(np.mean(cov_loc_c[:, 0, 0, 0]))
    diag_cov_f_se = float(np.std(cov_loc_c[:, 0, 0, 0], ddof=1) / math.sqrt(n_chains))
    diag_cov_a = float(np.mean(cov_loc_c[:, 3, 3, 0]))
    diag_cov_r = float(np.mean(cov_loc_c[:, 12, 12, 0]))
    diag_cov_p5 = float(np.mean(cov_p5_c[:, :, 0, 0, 0]))

    return {
        "group": GRP_NAMES[grp], "grp": grp, "b": b, "b_mag": b_mag, "b_elec": b_elec,
        "n_chains": n_chains, "n_meas_total": n_chains * n_meas,
        "c1": c1, "c2": c2, "cdet": cdet,
        "E2_chi_fund": float(np.mean(mean_avg[0:3])),
        "E2_chi_fund_se": float(np.mean(mean_se[0:3])),
        "E2_chi_adj": float(np.mean(mean_avg[3:6])),
        "E2_chi_rect": float(np.mean(mean_avg[12:18])),
        "diag_cov_f": diag_cov_f, "diag_cov_f_se": diag_cov_f_se,
        "diag_cov_a": diag_cov_a, "diag_cov_r": diag_cov_r, "diag_cov_p5": diag_cov_p5,
        "t2_lower_1body": t2_lower_1body, "t2_pl_fund": t2_pl_fund,
        "t2_pl_adj": t2_pl_adj, "t2_rect": t2_rect, "log_t2_prod": log_t2_prod,
        "t2_prod_est": t2_prod_est,
        "shells": {
            "s1_fund_tot": s1_tot, "s1_fund_se": s1_se,
            "s1_same": s1_same, "s1_same_se": s1_same_se,
            "s1_adj": s1_adj, "s1_adj_se": s1_adj_se,
            "s1_dist": s1_dist, "s1_dist_se": s1_dist_se,
            "s1_dressed": s1_dr,
            "s2_adj_tot": s2_tot, "s2_adj_se": s2_se,
            "s12_cross": s12_cross, "s12_se": s12_se,
            "s_det": s_det, "s_det_se": s_det_se,
            "s3_rect_rect": s3_rr, "s3_rect_rect_se": s3_rr_se,
            "s3_plaq_rect": s3_pr, "s3_plaq_rect_se": s3_pr_se,
            "s4_p5_tot": s4_tot, "s4_p5_se": s4_se,
            "s4_p5_fund": s4_fund, "s4_p5_adj": s4_adj, "s4_p5_det": s4_det,
            "s5_2pl_conn_diag": s5_conn_diag, "s5_2pl_conn_se": s5_conn_se,
            "s5_2pl_raw_diag": s5_raw_diag, "s5_dress_ratio": dress_ratio,
        },
        "ratio_dressed": tot_dressed,
        "ratio_t2_1": tot_t2_1, "ratio_t2_1_se": tot_t2_1_se,
        "ratio_raw_1body": tot_raw_1body,
        "headroom_vs_00267929_dressed": (0.00267929 / tot_dressed) if tot_dressed > 0 else None,
        "headroom_vs_00267929_raw": (0.00267929 / tot_raw_1body) if tot_raw_1body > 0 else None,
        "elapsed_s": time.time() - t0,
    }

# ---------- Workers for Experiment 2A (Calib Curve + 8^4->4^4->2^4 AF Cascade) ----------
def worker_calib_point(args):
    grp, L, b, n_therm, n_meas, n_skip, n_or, seed = args
    lib = load_afpc_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.measure_4d_plaq_chain(grp, L, b, n_therm, n_meas, n_skip, n_or, seed,
                              out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    return {"grp": grp, "group": GRP_NAMES[grp], "L": L, "b": b,
            "pf": float(out[0]), "pf_se": float(out[1]),
            "pa": float(out[2]), "pa_se": float(out[3])}

def smallest_eig_csr(n_dim, data, indices, indptr, nnz):
    M = csr_matrix((data[:nnz], indices[:nnz], indptr[:n_dim + 1]), shape=(n_dim, n_dim))
    if n_dim <= 64:
        ev = np.linalg.eigvalsh(M.toarray())
        return float(max(0.0, ev[0]))
    try:
        vals = eigsh(M, k=3, which="SA", tol=1e-5, maxiter=3000, return_eigenvectors=False)
        return float(max(0.0, np.min(vals)))
    except Exception:
        # Pure matvec shift-reflection (ZERO sparse LU fill-in!): lambda_min(M) = 16 - lambda_max(16*I - M)
        M_ref = 16.0 * sp_eye(n_dim, format="csr") - M
        vals = eigsh(M_ref, k=3, which="LA", tol=1e-5, maxiter=3000, return_eigenvectors=False)
        return float(max(0.0, 16.0 - np.max(vals)))

def worker_exp2a_point(args):
    grp, b, pin_mode, kappa_pin, n_cfg, n_csr_cfg, n_therm, n_skip, n_or, seed = args
    t0 = time.time()
    lib = load_afpc_lib()
    st = lib.cascade8_alloc(grp, b, n_therm, n_or, seed)

    dof = 3 if grp == 0 else 1
    dims4 = [4096 * dof, 256 * dof, 16 * dof]
    dims3 = [512 * dof, 64 * dof, 8 * dof]
    nnz4 = [d * (1 + 8 * dof) for d in dims4]
    nnz3 = [d * (1 + 6 * dof) for d in dims3]

    d4 = [np.empty(n, dtype=np.float64) for n in nnz4]
    i4 = [np.empty(n, dtype=np.int32) for n in nnz4]
    p4 = [np.empty(d + 1, dtype=np.int32) for d in dims4]
    n4 = [ctypes.c_int32(0) for _ in range(3)]
    d3 = [np.empty(n, dtype=np.float64) for n in nnz3]
    i3 = [np.empty(n, dtype=np.int32) for n in nnz3]
    p3 = [np.empty(d + 1, dtype=np.int32) for d in dims3]
    n3 = [ctypes.c_int32(0) for _ in range(3)]

    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int32)

    pf_all = np.zeros((n_cfg, 3), dtype=np.float64)
    pa_all = np.zeros((n_cfg, 3), dtype=np.float64)
    l4_all = []
    l3_all = []
    plaq_buf = np.zeros(6, dtype=np.float64)

    for c in range(n_cfg):
        do_csr = 1 if (c < n_csr_cfg) else 0
        lib.cascade8_step_and_measure(
            st, n_skip, n_or, kappa_pin, do_csr,
            plaq_buf.ctypes.data_as(dp),
            d4[0].ctypes.data_as(dp), i4[0].ctypes.data_as(ip), p4[0].ctypes.data_as(ip), ctypes.byref(n4[0]),
            d3[0].ctypes.data_as(dp), i3[0].ctypes.data_as(ip), p3[0].ctypes.data_as(ip), ctypes.byref(n3[0]),
            d4[1].ctypes.data_as(dp), i4[1].ctypes.data_as(ip), p4[1].ctypes.data_as(ip), ctypes.byref(n4[1]),
            d3[1].ctypes.data_as(dp), i3[1].ctypes.data_as(ip), p3[1].ctypes.data_as(ip), ctypes.byref(n3[1]),
            d4[2].ctypes.data_as(dp), i4[2].ctypes.data_as(ip), p4[2].ctypes.data_as(ip), ctypes.byref(n4[2]),
            d3[2].ctypes.data_as(dp), i3[2].ctypes.data_as(ip), p3[2].ctypes.data_as(ip), ctypes.byref(n3[2]),
        )
        pf_all[c] = [plaq_buf[0], plaq_buf[2], plaq_buf[4]]
        pa_all[c] = [plaq_buf[1], plaq_buf[3], plaq_buf[5]]
        if do_csr:
            l4_all.append([smallest_eig_csr(dims4[j], d4[j], i4[j], p4[j], n4[j].value) for j in range(3)])
            l3_all.append([smallest_eig_csr(dims3[j], d3[j], i3[j], p3[j], n3[j].value) for j in range(3)])

    lib.cascade8_free(st)
    l4_arr = np.array(l4_all, dtype=np.float64)
    l3_arr = np.array(l3_all, dtype=np.float64)

    return {
        "group": GRP_NAMES[grp], "grp": grp, "b": b, "pin_mode": pin_mode, "kappa_pin": kappa_pin,
        "n_cfg": n_cfg, "n_csr_cfg": n_csr_cfg,
        "P_fund": np.mean(pf_all, axis=0).tolist(),
        "P_fund_se": (np.std(pf_all, axis=0, ddof=1) / math.sqrt(n_cfg)).tolist(),
        "P_adj": np.mean(pa_all, axis=0).tolist(),
        "P_adj_se": (np.std(pa_all, axis=0, ddof=1) / math.sqrt(n_cfg)).tolist(),
        "lam4_0": np.mean(l4_arr, axis=0).tolist(),
        "lam4_0_se": (np.std(l4_arr, axis=0, ddof=1) / math.sqrt(n_csr_cfg)).tolist(),
        "lam3_0": np.mean(l3_arr, axis=0).tolist(),
        "lam3_0_se": (np.std(l3_arr, axis=0, ddof=1) / math.sqrt(n_csr_cfg)).tolist(),
        "elapsed_s": time.time() - t0,
    }

# ---------- Worker for Experiment 2B (6^3 x 12 Neutral Photon Control) ----------
def solve_cosh_mass(r, t1, t2, Lt):
    if r <= 0.0 or r >= 1.0:
        return None
    # Solve cosh(m*(Lt/2 - t2)) / cosh(m*(Lt/2 - t1)) = r on m in [0, 12]
    lo, hi = 0.0, 12.0
    h = 0.5 * Lt
    def f(m):
        return math.cosh(m * (h - t2)) / math.cosh(m * (h - t1)) - r
    if f(lo) <= 0.0:
        return 0.0
    if f(hi) >= 0.0:
        return None
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)

def worker_exp2b_point(args):
    grp, b, Lt, Ls, n_chains, n_therm, n_meas, n_skip, n_or, base_seed = args
    t0 = time.time()
    lib = load_afpc_lib()
    half_t = Lt // 2 + 1
    corrs = np.zeros((n_chains, 8, half_t), dtype=np.float64)
    plaqs = np.zeros((n_chains, 2), dtype=np.float64)
    dp = ctypes.POINTER(ctypes.c_double)

    for m in range(n_chains):
        seed = base_seed + 7919 * m
        lib.run_photon_control_chain(
            grp, Lt, Ls, b, n_therm, n_meas, n_skip, n_or, seed,
            corrs[m].ctypes.data_as(dp), plaqs[m].ctypes.data_as(dp),
        )

    ch_names = [
        "pmin_codd_q1_or_0mp", "pmin_codd_q2_or_2pp",
        "pmin_ceven_fund", "pmin_ceven_adj",
        "p0_2pp", "p0_poly_fund", "p0_poly_adj_q2", "p0_0pp_fund",
    ]
    ch_res = {}
    for ch, name in enumerate(ch_names):
        c_mean = np.mean(corrs[:, ch, :], axis=0)
        c_se = np.std(corrs[:, ch, :], axis=0, ddof=1) / math.sqrt(n_chains)
        # Jackknife effective mass at dt = 0->1, 1->2, 2->3, and 2-tick 0->2
        entry = {"C_mean": c_mean.tolist(), "C_se": c_se.tolist()}
        for lbl, t1, t2 in [("m01", 0, 1), ("m12", 1, 2), ("m23", 2, 3), ("m02", 0, 2)]:
            r_full = (c_mean[t2] / c_mean[t1]) if c_mean[t1] > 0 else -1.0
            m_full = solve_cosh_mass(r_full, t1, t2, Lt)
            j_ms = []
            for j in range(n_chains):
                cm_j = (np.sum(corrs[:, ch, :], axis=0) - corrs[j, ch, :]) / (n_chains - 1)
                rj = (cm_j[t2] / cm_j[t1]) if cm_j[t1] > 0 else -1.0
                mj = solve_cosh_mass(rj, t1, t2, Lt)
                if mj is not None:
                    j_ms.append(mj)
            se_m = None
            if m_full is not None and len(j_ms) == n_chains:
                jm = float(np.mean(j_ms))
                se_m = math.sqrt(((n_chains - 1.0) / n_chains) * float(np.sum((np.array(j_ms) - jm) ** 2)))
            entry[lbl] = m_full
            entry[lbl + "_se"] = se_m
        ch_res[name] = entry

    return {
        "group": GRP_NAMES[grp], "grp": grp, "b": b, "Lt": Lt, "Ls": Ls,
        "n_chains": n_chains, "n_meas_total": n_chains * n_meas,
        "P_fund": float(np.mean(plaqs[:, 0])), "P_adj": float(np.mean(plaqs[:, 1])),
        "channels": ch_res, "elapsed_s": time.time() - t0,
    }

# ---------- Worker for Experiment 3 (Short-Circle Transition m x 6^3) ----------
def worker_exp3_point(args):
    grp, m_t, Ls, b, n_chains, n_therm, n_meas, n_skip, n_or, base_seed, Vm_tab = args
    t0 = time.time()
    lib = load_afpc_lib()
    res = np.zeros((n_chains, 12), dtype=np.float64)
    dp = ctypes.POINTER(ctypes.c_double)
    vm_ptr = Vm_tab.ctypes.data_as(dp)
    n_tab = len(Vm_tab)

    for c in range(n_chains):
        cold = 1 if (c < n_chains // 2) else 0
        seed = base_seed + 104729 * c
        lib.run_short_circle_chain(
            grp, m_t, Ls, b, cold, n_therm, n_meas, n_skip, n_or, seed,
            vm_ptr, n_tab, res[c].ctypes.data_as(dp),
        )

    V3 = float(Ls ** 3)
    # Use complex modulus for U(1) Binder/chi, real Wbar for SU(2) & O(2)
    i_w1, i_w2, i_w4 = (3, 4, 5) if grp == 1 else (0, 1, 2)
    w1_m = float(np.mean(res[:, i_w1]))
    w1_se = float(np.std(res[:, i_w1], ddof=1) / math.sqrt(n_chains))
    w2_m = float(np.mean(res[:, i_w2]))
    w4_m = float(np.mean(res[:, i_w4]))
    chi_w = V3 * (w2_m - w1_m * w1_m)
    # Binder cumulant: 1 - <W^4> / (3 <W^2>^2) for real Z2 (SU(2)/O(2)); for U(1) 2D XY 1 - <W^4>/(2 <W^2>^2)
    # Report standard U4_real = 1 - <W^4>/(3 <W^2>^2) for ALL + U4_xy for U(1)!
    u4 = 1.0 - (w4_m / (3.0 * w2_m * w2_m)) if w2_m > 1e-14 else 0.0
    j_u4 = []
    j_chi = []
    for j in range(n_chains):
        idx = [k for k in range(n_chains) if k != j]
        m1 = float(np.mean(res[idx, i_w1]))
        m2 = float(np.mean(res[idx, i_w2]))
        m4 = float(np.mean(res[idx, i_w4]))
        j_chi.append(V3 * (m2 - m1 * m1))
        j_u4.append(1.0 - (m4 / (3.0 * m2 * m2)) if m2 > 1e-14 else 0.0)
    u4_se = math.sqrt(((n_chains - 1.0) / n_chains) * float(np.sum((np.array(j_u4) - np.mean(j_u4)) ** 2)))
    chi_se = math.sqrt(((n_chains - 1.0) / n_chains) * float(np.sum((np.array(j_chi) - np.mean(j_chi)) ** 2)))

    # Cold vs hot split check
    w1_cold = float(np.mean(res[:n_chains // 2, i_w1]))
    w1_hot  = float(np.mean(res[n_chains // 2:, i_w1]))

    vm_m = float(np.mean(res[:, 6]))
    vm_se = float(np.std(res[:, 6], ddof=1) / math.sqrt(n_chains))
    s2_m = float(np.mean(res[:, 7]))
    ps_m = float(np.mean(res[:, 8]))
    pt_m = float(np.mean(res[:, 9]))
    ref_m = float(np.mean(res[:, 10]))

    return {
        "group": GRP_NAMES[grp], "grp": grp, "m": m_t, "Ls": Ls, "b": b,
        "abs_W": w1_m, "abs_W_se": w1_se,
        "abs_W_cold": w1_cold, "abs_W_hot": w1_hot,
        "chi_W": chi_w, "chi_W_se": chi_se,
        "U4_W": u4, "U4_W_se": u4_se,
        "Vm_mean": vm_m, "Vm_se": vm_se,
        "sin2_th": s2_m, "P_spat": ps_m, "P_temp": pt_m, "frac_ref": ref_m,
        "elapsed_s": time.time() - t0,
    }

# ---------- Plaquette -> b_eff Exact 4D Interpolation ----------
def invert_plaq_to_beff(grp, pf, calib_curves):
    """Interpolate b_eff from exact 4D 8^4 reference curve P_fund(b) (with analytic 1/b weak-coupling tail)."""
    pts = sorted(calib_curves[grp], key=lambda x: x["b"])
    bs = np.array([p["b"] for p in pts], dtype=np.float64)
    pfs = np.array([p["pf"] for p in pts], dtype=np.float64)
    if pf <= 0.0:
        return 0.0
    if pf < pfs[0]:
        # Smooth strong-coupling fallback below b=1.0
        return float(bs[0] * (pf / pfs[0]))
    if pf >= pfs[-1]:
        # Weak-coupling 1 - P ~ c / b extrapolation
        c_tail = (1.0 - pfs[-1]) * bs[-1]
        return float(c_tail / max(1e-6, 1.0 - pf))
    return float(np.interp(pf, pfs, bs))


def main():
    t_start = time.time()
    ctx = mp.get_context("spawn")
    n_workers = min(12, os.cpu_count() or 8)
    print(f"=== WAVE 53 MECHANISM DISCOVERY LAB (12-Core spawn={n_workers}, EMPIRICAL DIAGNOSTIC) ===", flush=True)

    # ==================== PHASE 0: PRE-PRODUCTION SELF-TESTS ====================
    t_st = time.time()
    lib5 = load_5cube_lib()
    st1_raw = np.zeros(5, dtype=np.float64)
    lib5.selftest_5cube_dft_and_gauge(st1_raw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    dft_err = float(st1_raw[0])
    qfix_e2_diff = abs(float(st1_raw[1]) - float(st1_raw[2]))
    qfix_cov_diff = abs(float(st1_raw[3]) - float(st1_raw[4]))
    assert dft_err < 1e-13, f"ST1 DFT err too large: {dft_err}"
    assert qfix_e2_diff < 0.02 and qfix_cov_diff < 0.01, f"ST1 Q-fix mismatch: {qfix_e2_diff}, {qfix_cov_diff}"

    # ST1b: Exact b_mag = 0 Peter-Weyl check on ALL 4 groups (Cov_2(Psi_p, Psi_p) == c(b)^4!)
    st1b_jobs = [
        (0, 1.50, 0.0, 1.50, 8, 50, 600, 1, 531001),
        (1, 1.50, 0.0, 1.50, 8, 50, 600, 1, 531002),
        (2, 1.50, 0.0, 1.50, 8, 50, 600, 1, 531003),
        (3, 1.00, 0.0, 1.00, 8, 50, 600, 1, 531004),
    ]
    with ProcessPoolExecutor(max_workers=4, mp_context=ctx) as ex:
        st1b_res = list(ex.map(worker_exp1_point, st1b_jobs))
    st1b_summary = {}
    for r in st1b_res:
        ex_f = r["c1"] ** 4
        ex_a = r["c2"] ** 4
        ex_r = r["c1"] ** 6
        ex_p5 = r["c1"] ** 5
        err_f = abs(r["diag_cov_f"] - ex_f)
        err_a = abs(r["diag_cov_a"] - ex_a)
        err_r = abs(r["diag_cov_r"] - ex_r)
        st1b_summary[r["group"]] = {
            "cov_f_meas": r["diag_cov_f"], "cov_f_exact": ex_f, "err_f": err_f,
            "cov_a_meas": r["diag_cov_a"], "cov_a_exact": ex_a, "err_a": err_a,
            "cov_r_meas": r["diag_cov_r"], "cov_r_exact": ex_r, "err_r": err_r,
            "cov_p5_meas": r["diag_cov_p5"], "cov_p5_exact": ex_p5,
        }
        assert err_f < 0.015 and err_a < 0.015 and err_r < 0.015, f"ST1b b_mag=0 failed on {r['group']}: {st1b_summary[r['group']]}"

    # ST2: Exact free-photon dispersion check on U(1) b=10.0, 6^3 x 12 -> E_phot = 2 asinh(sin(pi/6)) = 0.962424
    st2_res = worker_exp2b_point((1, 10.0, 12, 6, 8, 80, 200, 2, 3, 532001))
    e_phot_exact = 2.0 * math.asinh(math.sin(math.pi / 6.0))
    e_phot_meas = st2_res["channels"]["pmin_codd_q1_or_0mp"]["m01"]
    e_phot_se = st2_res["channels"]["pmin_codd_q1_or_0mp"]["m01_se"]
    e_phot_rel = abs(e_phot_meas - e_phot_exact) / e_phot_exact
    assert e_phot_rel < 0.03, f"ST2 photon dispersion mismatch: {e_phot_meas} vs {e_phot_exact}"

    # ST3: Exact #180 Eq. (2) Weiss Potential V_m(t) tables & asymptotic check against #181 Eq. (2)
    Vm_tabs = {}
    Vm_meta = {}
    for m_t in [2, 3, 4, 5, 10]:
        tab, meta = compute_weiss_table(m_t, n_k=44, n_tab=4097)
        Vm_tabs[m_t] = tab
        Vm_meta[str(m_t)] = meta
    asymp_exact = (math.pi ** 2 / 3.0) * math.sqrt(2.0 / 3.0) # 2.686153
    asymp_m10_rel = abs(Vm_meta["10"]["asymp_coef"] - asymp_exact) / asymp_exact
    assert asymp_m10_rel < 0.02, f"ST3 Weiss asymptotic mismatch at m=10: {Vm_meta['10']['asymp_coef']} vs {asymp_exact}"

    selftests = {
        "all_pass": True, "elapsed_s": time.time() - t_st,
        "ST1_dft_err": dft_err,
        "ST1_qfix_E2_diff": qfix_e2_diff, "ST1_qfix_cov_diff": qfix_cov_diff,
        "ST1b_bmag0_exact_pw": st1b_summary,
        "ST2_u1_b10_Ephot_meas": e_phot_meas, "ST2_u1_b10_Ephot_se": e_phot_se,
        "ST2_Ephot_exact": e_phot_exact, "ST2_rel_err": e_phot_rel,
        "ST3_weiss_meta": Vm_meta, "ST3_asymp_exact": asymp_exact, "ST3_m10_rel_err": asymp_m10_rel,
    }
    print(f"[ST PASS in {selftests['elapsed_s']:.2f}s] DFT={dft_err:.2e}, Qfix=({qfix_e2_diff:.4f},{qfix_cov_diff:.4f}), "
          f"U1(b=10) E_phot={e_phot_meas:.4f}±{e_phot_se:.4f} (exact {e_phot_exact:.4f}, rel={e_phot_rel:.2%}), "
          f"Weiss m=10 asymp={Vm_meta['10']['asymp_coef']:.4f} (exact {asymp_exact:.4f})", flush=True)

    # ==================== EXPERIMENT 1: 5^3 SEED BENCHMARK (#176 §4 Eq. 7) ====================
    print("\n--- EXP 1: Exact 2-Slice Open 5^3 Seed Benchmark (#176 §4 Eq. 7) ---", flush=True)
    t_e1 = time.time()
    b_list_e1 = [0.842, 1.05, 1.15, 1.25, 1.40, 1.50, 1.80, 2.00]
    e1_jobs = []
    seed_ctr = 5301000
    for b in b_list_e1:
        for grp in [0, 1, 2]:
            seed_ctr += 100
            e1_jobs.append((grp, b, b, b, 16, 250, 2000, 2, seed_ctr))
    # MH5B-2 acid test (b_mag=1.0, b_elec=1.0 activates exact 0.2 cos th + 10.0 cos 2th)
    e1_jobs.append((3, 1.0, 1.0, 1.0, 16, 300, 2000, 2, 5309900))

    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e1_rows = list(ex.map(worker_exp1_point, e1_jobs))

    for r in e1_rows:
        sh = r["shells"]
        print(f"  {r['group']:9s} b={r['b']:5.3f} | E2_f={r['E2_chi_fund']:.4f} t2_1b={r['t2_lower_1body']:7.2f} "
              f"log(t2_pr)={r['log_t2_prod']:5.2f} | S1={sh['s1_fund_tot']:.3e} S2={sh['s2_adj_tot']:.2e} "
              f"S3={sh['s3_rect_rect']+sh['s3_plaq_rect']:.2e} S4(P5)={sh['s4_p5_tot']:.2e} "
              f"S5c={sh['s5_2pl_conn_diag']:.2e} | dressed={r['ratio_dressed']:.3e} raw1b={r['ratio_raw_1body']:.3e}",
              flush=True)
    e1_elapsed = time.time() - t_e1
    print(f"[Exp 1 DONE in {e1_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 2A: WEAK-COUPLING AF IN #174 ape2(1/4) ====================
    print("\n--- EXP 2A: Exact 4D 8^4 Plaquette Calibration + #174 ape2(1/4) AF Flow (b=3,4,6) ---", flush=True)
    t_e2a = time.time()
    calib_bs = [1.0, 1.5, 2.0, 2.3, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 7.0, 8.5, 11.0]
    calib_jobs = []
    for grp in [0, 1, 2]:
        for idx_b, b in enumerate(calib_bs):
            calib_jobs.append((grp, 8, b, 100, 80, 4, 3, 5320000 + 1000 * grp + idx_b))
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        calib_rows = list(ex.map(worker_calib_point, calib_jobs))
    calib_curves = {0: [], 1: [], 2: []}
    for cr in calib_rows:
        calib_curves[cr["grp"]].append(cr)
    print(f"  [Calib 45 pts DONE in {time.time() - t_e2a:.1f}s] launching 27 cascade jobs...", flush=True)

    e2a_jobs = []
    idx_j = 0
    for b in [3.00, 4.00, 6.00]:
        for grp in [0, 1, 2]:
            for pin_mode, kp in [("det", 0.0), ("pin20", 20.0), ("pin5b", 5.0 * b)]:
                idx_j += 1
                # 48 configs (every 6 sweeps, 1 HB + 3 OR) for sharp P_fund; 12 configs for 4D/3D eigsh (2 for U(1) exact-0 check)
                n_csr = 2 if grp == 1 else 12
                e2a_jobs.append((grp, b, pin_mode, kp, 48, n_csr, 120, 6, 3, 5330000 + 100 * idx_j))
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e2a_rows = list(ex.map(worker_exp2a_point, e2a_jobs))

    for r in e2a_rows:
        grp = r["grp"]
        be = [invert_plaq_to_beff(grp, pf, calib_curves) for pf in r["P_fund"]]
        # Propagate SE from P_fund_se via local finite difference
        be_se = []
        for j in range(3):
            p = r["P_fund"][j]; s = r["P_fund_se"][j]
            b_hi = invert_plaq_to_beff(grp, min(0.99999, p + s), calib_curves)
            b_lo = invert_plaq_to_beff(grp, max(0.0, p - s), calib_curves)
            be_se.append(0.5 * abs(b_hi - b_lo))
        r["b_eff"] = be
        r["b_eff_se"] = be_se
        r["db_01"] = be[0] - be[1]
        r["db_12"] = be[1] - be[2]
        r["b_times_l4"] = [be[j] * r["lam4_0"][j] for j in range(3)]
        r["b_times_l3"] = [be[j] * r["lam3_0"][j] for j in range(3)]
        print(f"  {r['group']:9s} b={r['b']:4.2f} {r['pin_mode']:5s} | "
              f"beff: {be[0]:5.2f}->{be[1]:5.2f}->{be[2]:5.2f} (db01={r['db_01']:+.3f}, db12={r['db_12']:+.3f}) | "
              f"l4: {r['lam4_0'][0]:.3f}->{r['lam4_0'][1]:.3f}->{r['lam4_0'][2]:.3f} "
              f"(b*l4: {r['b_times_l4'][0]:.2f}->{r['b_times_l4'][1]:.2f}->{r['b_times_l4'][2]:.2f}) | "
              f"l3: {r['lam3_0'][0]:.3f}->{r['lam3_0'][1]:.3f}->{r['lam3_0'][2]:.3f}", flush=True)
    e2a_elapsed = time.time() - t_e2a
    print(f"[Exp 2A DONE in {e2a_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 2B: CLEAN NEUTRAL-PHOTON CONTROL (6^3 x 12) ====================
    print("\n--- EXP 2B: Clean Neutral-Photon Control Test (6^3 x 12, p_min C-odd + Charge-2 Polyakov) ---", flush=True)
    t_e2b = time.time()
    e2b_jobs = []
    idx_2b = 0
    for b in [1.50, 2.00, 2.30]:
        for grp in [0, 1, 2]:
            idx_2b += 1
            e2b_jobs.append((grp, b, 12, 6, 12, 120, 300, 3, 3, 5340000 + 1000 * idx_2b))
    e2b_jobs.append((3, 2.00, 12, 6, 12, 150, 300, 3, 3, 5349900))
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e2b_rows = list(ex.map(worker_exp2b_point, e2b_jobs))

    def fmt_m(chd, k="m01"):
        v = chd[k]; s = chd[k + "_se"]
        if v is None: return "noise"
        return f"{v:.3f}±{s:.3f}" if s is not None else f"{v:.3f}"

    for r in e2b_rows:
        ch = r["channels"]
        print(f"  {r['group']:9s} b={r['b']:4.2f} | "
              f"q1_pmin={fmt_m(ch['pmin_codd_q1_or_0mp'],'m01'):12s} (m12={fmt_m(ch['pmin_codd_q1_or_0mp'],'m12'):11s}) | "
              f"q2_pmin={fmt_m(ch['pmin_codd_q2_or_2pp'],'m01'):12s} | "
              f"poly_f={fmt_m(ch['p0_poly_fund'],'m02'):12s} | "
              f"poly_q2={fmt_m(ch['p0_poly_adj_q2'],'m02'):12s} | "
              f"0++={fmt_m(ch['p0_0pp_fund'],'m02'):12s}", flush=True)
    e2b_elapsed = time.time() - t_e2b
    print(f"[Exp 2B DONE in {e2b_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 3: #180-#181 SHORT-CIRCLE TRANSITION (m x 6^3) ====================
    print("\n--- EXP 3: Non-Perturbative Map of #180-#181 Short-Circle Transition (m=2,3,4,5 on m x 6^3) ---", flush=True)
    t_e3 = time.time()
    e3_jobs = []
    idx_3 = 0
    for m_t in [2, 3, 4, 5]:
        for grp in [0, 1, 2]:
            for b in [1.50, 1.80, 2.00, 2.20, 2.30, 2.50, 3.00]:
                idx_3 += 1
                e3_jobs.append((grp, m_t, 6, b, 8, 180, 400, 3, 4, 5350000 + 100 * idx_3, Vm_tabs[m_t]))
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e3_rows = list(ex.map(worker_exp3_point, e3_jobs))

    for r in e3_rows:
        vm_haar = Vm_meta[str(r["m"])]["Vm_haar_su2"] if r["grp"] == 0 else Vm_meta[str(r["m"])]["Vm_haar_u1"]
        r["Vm_over_Haar"] = r["Vm_mean"] / vm_haar
        if r["grp"] == 0 or (r["b"] in (1.50, 2.00, 2.30, 3.00)):
            print(f"  m={r['m']} {r['group']:9s} b={r['b']:4.2f} | <|W|>={r['abs_W']:.4f}±{r['abs_W_se']:.4f} "
                  f"(C/H={r['abs_W_cold']:.3f}/{r['abs_W_hot']:.3f}) | chi={r['chi_W']:6.2f}±{r['chi_W_se']:5.2f} | "
                  f"U4={r['U4_W']:+.3f}±{r['U4_W_se']:.3f} | Vm/Haar={r['Vm_over_Haar']:.3f}", flush=True)
    e3_elapsed = time.time() - t_e3
    print(f"[Exp 3 DONE in {e3_elapsed:.1f}s]", flush=True)

    total_elapsed = time.time() - t_start
    payload = {
        "wave": 53,
        "label": "WAVE53_MIDDLE_SLICE_5CUBE_AND_AF_CASCADE_LAB",
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": total_elapsed,
        "selftests": selftests,
        "exp1_5cube_seed_176": {"elapsed_s": e1_elapsed, "threshold_176": 0.00267929, "rows": e1_rows},
        "exp2a_af_ape2_cascade": {"elapsed_s": e2a_elapsed, "delta_b_af_1loop": 11.0 * math.log(2.0) / (3.0 * math.pi ** 2),
                                  "calib_curves": calib_rows, "rows": e2a_rows},
        "exp2b_neutral_photon_6x12": {"elapsed_s": e2b_elapsed, "E_phot_exact_L6": e_phot_exact, "rows": e2b_rows},
        "exp3_short_circle_180_181": {"elapsed_s": e3_elapsed, "weiss_meta": Vm_meta, "rows": e3_rows},
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\n=== ALL WAVE 53 EXPERIMENTS COMPLETE in {total_elapsed:.1f}s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
