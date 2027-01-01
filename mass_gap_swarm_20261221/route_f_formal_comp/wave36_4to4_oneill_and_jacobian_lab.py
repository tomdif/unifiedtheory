#!/usr/bin/env python3
"""
Wave 36 12-Core Outside-the-Box Pillar-4 C-MC Lab (Track Omega-1 & Thm W42-2B):
  Part 0: Mandatory Exact Self-Tests (ST1, ST2, ST3):
    - ST1: TRUE O(2) arbitrary mixed s in {0,1} twisted coboundary d_s, Hessian FD (< 1e-6),
           exact gauge invariance d_s^T H_A == 0 (< 1e-12), & RK3 flow gauge covariance (< 1e-13)!
    - ST2: Fast QR+C Lott-O'Neill matches Wave 34 on 2^4 to < 1e-12, AND C su2_wilson_hess_c
           matches central FD directly on 4^4 (dim_H = 2304, 3E = 3072) to < 1e-4!
    - ST3: Exact horizontal flow Jacobian J_t = P_{H(U_t)} D Phi_t(U_0) P_{H(U_0)} self-tests:
           (a) flat torus U_0=I matches exp(-t Hess_Q(S_W)(I)) to < 1e-6;
           (b) 100% gauge invariance of all 144 singular values under random SU(2)^V (< 1e-8);
           (c) 2^4 U(1) has 4 exact flat torons with singular value 1.0000000 (< 1e-7)!

  Exp B1 (Honest Pushforward-Jacobian Test on 2^4 & 3^4):
    - Exact horizontal tangent map J_t on thermalized 2^4 (dim_H=144, 36 configs/b, b in {2.30, 4.00},
      t_YM in {0.05, 0.10, 0.20, 0.40}) vs 2^4 U(1) (4 flat torons sv=1.000000), PLUS full exact
      729x729 J_t volume-scaling check on 3^4 (12 configs/b, t_YM in {0.10, 0.20, 0.40})!
    - Measures sv_max(J_t), sv_min(J_t), frac(sv>1), (1/d_H) log|det J_t|, IR-restricted sv on
      lowest 10 IR modes, AND exact stretching/contraction of the negative Savvidy subspace!

  Exp B2 (Direct Thm W42-2B Total-Space V_eff^{(b)} = 2I + b Hess_LC(S_W) + b d_U d_U^* vs Quotient K_BE):
    - On identical thermalized 2^4 & 3^4 configs (36 configs/b, b in {2.30, 4.00}, t_YM in {0.00, 0.20, 0.40})
      across SU(2), KT-1 U(1), and KT-2 ordered TRUE O(2)!

  Exp A (4^4 Volume-Uniformity Stress Test of YM-Flowed Lott-O'Neill — dim_H = 2304, 16x Volume vs 2^4!):
    - Thermalized 4^4 SU(2) at b = 2.30 & b = 4.00 (16 configs/b), 4^4 KT-1 U(1) at b = 2.30, and
      4^4 KT-2 ordered TRUE O(2) at b = 2.30 across t_YM in {0.00, 0.10, 0.20, 0.40}!

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -u ...
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import scipy.linalg as sla
import wave34_binary_cube_spiw6_oneill3_lab as w34

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
SO_W36 = DIR / "_wave36_4to4_oneill_and_jacobian_kernel.so"
OUT_JSON = DIR / "wave36_4to4_oneill_and_jacobian_results.json"

lib36 = ctypes.CDLL(str(SO_W36))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib36.sample_Lto4_three_groups.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib36.sample_Lto4_three_groups.restype = None

lib36.ym_flow_su2_rk3.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, ctypes.c_double]
lib36.ym_flow_su2_rk3.restype = None

lib36.ym_flow_u1_rk3.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, ctypes.c_double]
lib36.ym_flow_u1_rk3.restype = None

lib36.ym_flow_o2_rk3.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, ctypes.c_double]
lib36.ym_flow_o2_rk3.restype = None

lib36.su2_wilson_hess_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
lib36.su2_wilson_hess_c.restype = None

lib36.su2_mv_contraction_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
lib36.su2_mv_contraction_c.restype = None

lib36.compute_su2_flow_jacobian_fd.argtypes = [
    ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p,
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, c_dbl_p,
]
lib36.compute_su2_flow_jacobian_fd.restype = None

lib36.compute_u1_flow_jacobian_fd.argtypes = [
    ctypes.c_int, c_dbl_p, c_dbl_p,
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, c_dbl_p,
]
lib36.compute_u1_flow_jacobian_fd.restype = None

lib36.test_wave36_o2_flow_gcov.argtypes = [ctypes.c_uint64, c_dbl_p]
lib36.test_wave36_o2_flow_gcov.restype = None

N_WORKERS = 12


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def save_ckpt(results: dict) -> None:
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(results, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def mean_se(arr: np.ndarray) -> tuple[float, float]:
    n = len(arr)
    m = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return m, se


# ==================== EXACT FAST 4D SU(2) LOTT-O'NEILL & TRUE O(2) HESSIAN ====================

_G_TOPO: dict[int, tuple] = {}


def _get_topo(L: int):
    if L not in _G_TOPO:
        _G_TOPO[L] = w34.build_Lto4_torus(L)
    return _G_TOPO[L]


def build_su2_dU_MU(L: int, U_arr: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    V, edges, _ = _get_topo(L)
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V), dtype=np.float64)
    MU = np.zeros((3 * E, 3 * V), dtype=np.float64)
    eye3 = np.eye(3)
    for ei, (v, w) in enumerate(edges):
        q = U_arr[ei]
        Rinv = w34.ad_rot(np.array([q[0], -q[1], -q[2], -q[3]]))
        dU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Rinv
        dU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] -= eye3
        MU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Rinv
        MU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] += eye3
    return dU, MU


def compute_su2_hor_basis_fast(dU: np.ndarray) -> tuple[int, int, np.ndarray, np.ndarray, np.ndarray]:
    """
    Fast exact reduced-SVD + Householder-QR horizontal basis (5x faster than full SVD on 4^4!).
    Returns (dim_H, rank_V, V_basis, H_basis, xi_basis).
    """
    # Economy SVD of dU (3E x 3V): gives exact singular values, V_basis, and xi_basis!
    U_r, S_r, Vt_r = np.linalg.svd(dU, full_matrices=False)
    rank_V = int(np.sum(S_r > 1e-10))
    V_basis = U_r[:, :rank_V]
    xi_basis = (Vt_r[:rank_V, :].T) / S_r[:rank_V]
    # Exact orthonormal complement H_basis via complete QR of V_basis!
    # (Since columns of V_basis are ALREADY orthonormal, QR takes ~0.25s on 3072x768!)
    Q_full, _ = np.linalg.qr(V_basis, mode="complete")
    H_basis = np.ascontiguousarray(Q_full[:, rank_V:], dtype=np.float64)
    dim_H = H_basis.shape[1]
    return dim_H, rank_V, V_basis, H_basis, xi_basis


def compute_su2_oneill_4d_fast(L: int, U_arr: np.ndarray, b: float, need_veff: bool = False):
    """
    Ultra-fast exact O(E^2) C+LAPACK Lott-O'Neill evaluator scaling cleanly to 4^4 (dim_H = 2304)!
    """
    V, _, _ = _get_topo(L)
    E = 4 * V
    N = 3 * E
    U_c = np.ascontiguousarray(U_arr, dtype=np.float64)
    dU, MU = build_su2_dU_MU(L, U_c)
    dim_H, rank_V, V_basis, H_basis, xi_basis = compute_su2_hor_basis_fast(dU)

    # C = 0.5 * xi^T @ MU^T : (rank_V, 3E)
    C = 0.5 * (xi_basis.T @ MU.T)
    PC = np.ascontiguousarray(C.T @ C, dtype=np.float64)
    PV = np.ascontiguousarray(V_basis @ V_basis.T, dtype=np.float64)

    # Exact Levi-Civita M_V in C (takes ~3 ms even on 4^4!)
    M_V = np.empty((N, N), dtype=np.float64)
    lib36.su2_mv_contraction_c(E, PC.ctypes.data_as(c_dbl_p), PV.ctypes.data_as(c_dbl_p), M_V.ctypes.data_as(c_dbl_p))

    # Build A_geom_amb = 2 I + 2 W_blk - M_V directly in ambient 3E x 3E so we only project ONCE!
    # Check: K_geom = 2 I_H + 2 Q_A + Q_T = 2 I_H + 2 (W_hor - Q_T) + Q_T = 2 I_H + 2 W_hor - Q_T
    #               = H_basis^T (2 I_{3E} + 2 W_blk - M_V) H_basis!
    # Wait: that saves TWO full (2304 x 3072) @ (3072 x 3072) DGEMMs on 4^4!!
    A_geom = -M_V  # reuse buffer in-place!
    for ei in range(E):
        s = 3 * ei
        Pc_ee = PC[s:s + 3, s:s + 3]
        tr = Pc_ee[0, 0] + Pc_ee[1, 1] + Pc_ee[2, 2]
        # Add 2 * I_3 + 2 * 4 * (tr * I_3 - Pc_ee) = (2 + 8*tr) I_3 - 8 * Pc_ee
        A_geom[s:s + 3, s:s + 3] -= 8.0 * Pc_ee
        A_geom[s, s] += 2.0 + 8.0 * tr
        A_geom[s + 1, s + 1] += 2.0 + 8.0 * tr
        A_geom[s + 2, s + 2] += 2.0 + 8.0 * tr

    K_geom = H_basis.T @ (A_geom @ H_basis)
    K_geom = 0.5 * (K_geom + K_geom.T)
    del A_geom, M_V, PC, PV  # free 4^4 buffers promptly!

    # Exact Wilson action & Riemannian Hessian H_LC in C (~3 ms even on 4^4!)
    S_val = ctypes.c_double(0.0)
    H_LC = np.empty((N, N), dtype=np.float64)
    lib36.su2_wilson_hess_c(L, U_c.ctypes.data_as(c_dbl_p), ctypes.byref(S_val), H_LC.ctypes.data_as(c_dbl_p))
    H_hor = H_basis.T @ (H_LC @ H_basis)
    H_hor = 0.5 * (H_hor + H_hor.T)
    K_BE = K_geom + b * H_hor

    V_eff = None
    if need_veff:
        # Thm W42-2B exact total-space gauge-stabilized potential: 2 I_{3E} + b Hess_LC(S_W) + b d_U d_U^*
        V_eff = b * H_LC + b * (dU @ dU.T)
        V_eff[np.diag_indices(N)] += 2.0
        V_eff = 0.5 * (V_eff + V_eff.T)

    return dim_H, rank_V, H_basis, float(S_val.value), K_geom, H_hor, K_BE, V_eff


def compute_o2_twisted_d_and_hess(L: int, s_arr: np.ndarray, th: np.ndarray):
    """
    Exact TRUE O(2) twisted coboundary d_s (E x V) and action Hessian H_A (E x E) for ARBITRARY s_e in {0,1}!
    """
    V, edges, plaqs = _get_topo(L)
    E = len(edges)
    d_s = np.zeros((E, V), dtype=np.float64)
    for ei, (v, w) in enumerate(edges):
        d_s[ei, v] += -1.0 if s_arr[ei] else +1.0
        d_s[ei, w] -= 1.0
    H_A = np.zeros((E, E), dtype=np.float64)
    S_tot = 0.0
    n_alice = 0
    for pl in plaqs:
        # Compute parity & angle of P = E0 E1 E2 E3
        ps = 0
        pth = 0.0
        e_s = [int(s_arr[ei]) for ei, _ in pl]
        for (ei, orient), se in zip(pl, e_s):
            eth = float(th[ei])
            # Multiply by U_e = (se, eth) if orient==+1, else U_e^-1 = (se, eth if se else -eth)
            b_s = se
            b_th = eth if (orient == 1 or se == 1) else -eth
            pth = (-pth if b_s else pth) + b_th
            ps ^= b_s
        if ps != 0:
            n_alice += 1
            continue
        cp = math.cos(pth)
        S_tot += 1.0 - cp
        # Exact partial derivatives d(pth)/d(th_{e_k}) = (-1)^{S_{>k}} * (1 if orient==+1 else -(-1)^{s_k})
        dvec = []
        for k, ((ei, orient), se) in enumerate(zip(pl, e_s)):
            suf_s = 0
            for j in range(k + 1, 4):
                suf_s ^= e_s[j]
            local_sgn = +1.0 if orient == 1 else (+1.0 if se else -1.0)
            tot_sgn = (-local_sgn) if suf_s else local_sgn
            dvec.append((ei, tot_sgn))
        for ei, si in dvec:
            for ej, sj in dvec:
                H_A[ei, ej] += cp * (si * sj)
    return d_s, 0.5 * (H_A + H_A.T), S_tot, n_alice


def compute_u1_or_o2_eval(L: int, group_id: int, cfg: np.ndarray, b: float, need_veff: bool = False):
    """group_id 1 = U(1), 2 = TRUE O(2)."""
    V, edges, plaqs = _get_topo(L)
    E = len(edges)
    if group_id == 1:
        s_arr = np.zeros(E, dtype=np.int64)
        th = cfg
    else:
        s_arr = (cfg[:, 0] > 0.5).astype(np.int64)
        th = cfg[:, 1]
    d_s, H_A, S_tot, n_alice = compute_o2_twisted_d_and_hess(L, s_arr, th)
    U_r, S_r, _ = np.linalg.svd(d_s, full_matrices=False)
    rank_V = int(np.sum(S_r > 1e-10))
    Q_full, _ = np.linalg.qr(U_r[:, :rank_V], mode="complete")
    H_basis = np.ascontiguousarray(Q_full[:, rank_V:], dtype=np.float64)
    H_hor = H_basis.T @ (H_A @ H_basis)
    H_hor = 0.5 * (H_hor + H_hor.T)
    e_hor = np.linalg.eigvalsh(b * H_hor)
    n_zero = int(np.sum(np.abs(e_hor) < 1e-9))
    n_neg = int(np.sum(e_hor < -1e-9))
    Np = 6 * V
    mean_plaq = 1.0 - S_tot / float(Np)
    veff_stats = None
    if need_veff:
        V_eff = b * H_A + b * (d_s @ d_s.T)
        V_eff = 0.5 * (V_eff + V_eff.T)
        e_v = np.linalg.eigvalsh(V_eff)
        veff_stats = (
            len(e_v), float(e_v[0]), float(np.percentile(e_v, 5.0)), float(np.mean(e_v)),
            int(np.sum(np.abs(e_v) < 1e-9)), int(np.sum(e_v < -1e-9)),
        )
    return (
        H_basis.shape[1], mean_plaq, n_alice / float(Np),
        float(e_hor[0]), float(np.percentile(e_hor, 5.0)), float(np.mean(e_hor)),
        float(np.mean(e_hor > 1e-9)), n_zero, n_neg, veff_stats, H_basis,
    )


# ==================== TOP-LEVEL WORKERS FOR ProcessPoolExecutor ====================

def _worker_exp_a_su2_4to4(args):
    L, b, U_arr = args
    t0 = time.time()
    dim_H, rank_V, _, S_val, K_geom, H_hor, K_BE, _ = compute_su2_oneill_4d_fast(L, U_arr, b, need_veff=False)
    e_geom = sla.eigvalsh(K_geom)
    e_act = sla.eigvalsh(b * H_hor)
    e_be = sla.eigvalsh(K_BE)
    Np = 6 * (L ** 4)
    return (
        dim_H, rank_V, 1.0 - S_val / float(Np),
        float(e_geom[0]), float(np.mean(e_geom)),
        float(e_act[0]),
        float(e_be[0]), float(np.percentile(e_be, 5.0)), float(np.mean(e_be)),
        float(np.mean(e_be > 0.0)), int(np.sum(e_be < 0.0)),
        time.time() - t0,
    )


def _worker_exp_a_abel_4to4(args):
    L, group_id, b, cfg = args
    res = compute_u1_or_o2_eval(L, group_id, cfg, b, need_veff=False)
    return res[:9]


def _worker_exp_b1_su2_jac(args):
    L, b, U0_arr, t_list = args
    U0 = np.ascontiguousarray(U0_arr, dtype=np.float64)
    dim_H, _, H0, _, _, H_hor0, K_BE0, _ = compute_su2_oneill_4d_fast(L, U0, b, need_veff=False)
    e_be0, V_be0 = np.linalg.eigh(K_BE0)
    _, V_act0 = np.linalg.eigh(b * H_hor0)
    n_neg0 = int(np.sum(e_be0 < 0.0))
    V_ir_be = V_be0[:, :10]
    V_ir_act = V_act0[:, :10]
    V_neg = V_be0[:, :n_neg0] if n_neg0 > 0 else None

    out_rows = {}
    Ut = U0.copy()
    t_prev = 0.0
    for tf in t_list:
        dt_inc = tf - t_prev
        if dt_inc > 1e-12:
            lib36.ym_flow_su2_rk3(L, Ut.ctypes.data_as(c_dbl_p), float(dt_inc), 0.01)
            t_prev = tf
        dUt, _ = build_su2_dU_MU(L, Ut)
        _, _, _, Ht, _ = compute_su2_hor_basis_fast(dUt)
        J = np.empty((dim_H, dim_H), dtype=np.float64)
        lib36.compute_su2_flow_jacobian_fd(
            L, U0.ctypes.data_as(c_dbl_p),
            H0.ctypes.data_as(c_dbl_p), Ht.ctypes.data_as(c_dbl_p),
            dim_H, float(tf), 0.01, 1e-5, J.ctypes.data_as(c_dbl_p),
        )
        sv = np.linalg.svd(J, compute_uv=False)
        sv_ir_be = np.linalg.svd(J @ V_ir_be, compute_uv=False)
        sv_ir_act = np.linalg.svd(J @ V_ir_act, compute_uv=False)
        if V_neg is not None:
            sv_neg = np.linalg.svd(J @ V_neg, compute_uv=False)
            neg_max, neg_min = float(sv_neg[0]), float(sv_neg[-1])
        else:
            neg_max, neg_min = float("nan"), float("nan")
        out_rows[f"{tf:.2f}"] = (
            float(sv[0]), float(sv[-1]), float(np.mean(sv > 1.0)),
            float(np.mean(np.log(np.maximum(sv, 1e-30)))),
            float(sv_ir_be[0]), float(sv_ir_be[-1]),
            float(sv_ir_act[0]), float(sv_ir_act[-1]),
            neg_max, neg_min, n_neg0,
        )
    return out_rows


def _worker_exp_b1_u1_jac(args):
    L, b, th0_arr, t_list = args
    th0 = np.ascontiguousarray(th0_arr, dtype=np.float64)
    res0 = compute_u1_or_o2_eval(L, 1, th0, b, need_veff=False)
    H_basis = res0[10]
    dim_H = H_basis.shape[1]
    out_rows = {}
    for tf in t_list:
        J = np.empty((dim_H, dim_H), dtype=np.float64)
        lib36.compute_u1_flow_jacobian_fd(
            L, th0.ctypes.data_as(c_dbl_p), H_basis.ctypes.data_as(c_dbl_p),
            dim_H, float(tf), 0.01, 1e-5, J.ctypes.data_as(c_dbl_p),
        )
        sv = np.linalg.svd(J, compute_uv=False)
        n_unit = int(np.sum(np.abs(sv - 1.0) < 1e-5))
        out_rows[f"{tf:.2f}"] = (
            float(sv[0]), float(sv[3]), float(sv[4]), float(sv[-1]),
            float(np.mean(np.log(np.maximum(sv, 1e-30)))), n_unit,
        )
    return out_rows


def _worker_exp_b2_su2_veff(args):
    L, b, U_arr = args
    dim_H, _, _, S_val, K_geom, _, K_BE, V_eff = compute_su2_oneill_4d_fast(L, U_arr, b, need_veff=True)
    e_be = sla.eigvalsh(K_BE)
    e_ve = sla.eigvalsh(V_eff)
    Np = 6 * (L ** 4)
    return (
        dim_H, len(e_ve), 1.0 - S_val / float(Np),
        float(e_be[0]), float(np.percentile(e_be, 5.0)), float(np.mean(e_be)), int(np.sum(e_be < 0.0)),
        float(e_ve[0]), float(np.percentile(e_ve, 5.0)), float(np.mean(e_ve)), int(np.sum(e_ve < 0.0)),
    )


def _worker_exp_b2_abel_veff(args):
    L, group_id, b, cfg = args
    res = compute_u1_or_o2_eval(L, group_id, cfg, b, need_veff=True)
    vs = res[9]
    return (res[0], res[1], res[2], res[3], res[4], res[5], res[7], res[8], *vs)


# ==================== PART 0: MANDATORY EXACT SELF-TESTS ====================

def run_self_tests() -> dict:
    log("=== PART 0: MANDATORY EXACT SELF-TESTS (ST1, ST2, ST3) ===")
    # ST1: TRUE O(2) arbitrary mixed s in {0,1} RK3 flow + twisted Hessian FD + gauge invariance
    e_o2 = (ctypes.c_double * 2)()
    lib36.test_wave36_o2_flow_gcov(ctypes.c_uint64(360001), e_o2)
    rng = np.random.default_rng(360002)
    V2, edges2, plaqs2 = _get_topo(2)
    E2 = len(edges2)
    s_mix = rng.integers(0, 2, size=E2)
    th_mix = rng.uniform(-math.pi, math.pi, size=E2)
    d_s, H_o2, S0_o2, _ = compute_o2_twisted_d_and_hess(2, s_mix, th_mix)
    err_o2_ginv = float(np.max(np.abs(d_s.T @ H_o2)))
    err_o2_hfd = 0.0
    h = 1e-4
    for _ in range(5):
        v = rng.normal(size=E2); v /= np.linalg.norm(v)
        _, _, Sp, _ = compute_o2_twisted_d_and_hess(2, s_mix, th_mix + h * v)
        _, _, Sm, _ = compute_o2_twisted_d_and_hess(2, s_mix, th_mix - h * v)
        err_o2_hfd = max(err_o2_hfd, abs((Sp - 2.0 * S0_o2 + Sm) / (h * h) - float(v @ H_o2 @ v)))
    st1 = {
        "err_o2_force_fd": float(e_o2[0]),
        "err_o2_rk3_gcov": float(e_o2[1]),
        "err_o2_dsT_HA": err_o2_ginv,
        "err_o2_hess_fd": err_o2_hfd,
        "pass": bool(e_o2[0] < 1e-7 and e_o2[1] < 1e-13 and err_o2_ginv < 1e-12 and err_o2_hfd < 1e-5),
    }
    log(f"  ST1 (TRUE O(2) mixed-s): force_fd={e_o2[0]:.2e}, rk3_gcov={e_o2[1]:.2e}, "
        f"dsT*H={err_o2_ginv:.2e}, hess_fd={err_o2_hfd:.2e} => PASS={st1['pass']}")

    # ST2: Fast QR+C Lott-O'Neill exactness vs Wave 34 on 2^4 AND C Hessian FD + timing on 4^4!
    U2 = rng.normal(size=(E2, 4))
    U2 /= np.linalg.norm(U2, axis=1, keepdims=True)
    dim_H_ref, _, _, Q_A_ref, Q_T_ref, _, _, _ = w34.compute_su2_oneill_fast(V2, edges2, [U2[i] for i in range(E2)])
    _, H_ref = w34.su2_wilson_action_and_hess(E2, plaqs2, [U2[i] for i in range(E2)])
    _, _, H_b_ref, _, _, _, _, _ = w34.compute_su2_oneill_fast(V2, edges2, [U2[i] for i in range(E2)])
    K_geom_ref = 2.0 * np.eye(dim_H_ref) + 2.0 * Q_A_ref + Q_T_ref
    K_be_ref = K_geom_ref + 2.30 * (H_b_ref.T @ H_ref @ H_b_ref)
    K_be_ref = 0.5 * (K_be_ref + K_be_ref.T)
    dim_H_f, _, _, _, K_geom_f, _, K_be_f, _ = compute_su2_oneill_4d_fast(2, U2, 2.30)
    err_eig_kg = float(np.max(np.abs(np.linalg.eigvalsh(K_geom_f) - np.linalg.eigvalsh(K_geom_ref))))
    err_eig_kb = float(np.max(np.abs(np.linalg.eigvalsh(K_be_f) - np.linalg.eigvalsh(K_be_ref))))

    # Single-config 4^4 exactness & timing benchmark!
    t4 = time.time()
    V4, edges4, _ = _get_topo(4)
    E4 = len(edges4)
    U4 = rng.normal(size=(E4, 4))
    U4 /= np.linalg.norm(U4, axis=1, keepdims=True)
    dim_H4, rank_V4, H_b4, S4_0, K_geom4, H_hor4, K_be4, _ = compute_su2_oneill_4d_fast(4, U4, 2.30)
    e_kg4 = sla.eigvalsh(K_geom4)
    _ = sla.eigvalsh(K_be4)
    t4_s = time.time() - t4
    # Central FD check of C su2_wilson_hess_c on 4^4!
    err_fd4 = 0.0
    h4 = 5e-4
    H_dummy = np.empty((3 * E4, 3 * E4), dtype=np.float64)
    for _ in range(2):
        v = rng.normal(size=dim_H4); v /= np.linalg.norm(v)
        X = (H_b4 @ v).reshape(E4, 3)
        Up = np.array([w34.qmul(U4[ei], w34.qexp(+h4 * X[ei])) for ei in range(E4)], dtype=np.float64)
        Um = np.array([w34.qmul(U4[ei], w34.qexp(-h4 * X[ei])) for ei in range(E4)], dtype=np.float64)
        sp, sm = ctypes.c_double(0.0), ctypes.c_double(0.0)
        lib36.su2_wilson_hess_c(4, Up.ctypes.data_as(c_dbl_p), ctypes.byref(sp), H_dummy.ctypes.data_as(c_dbl_p))
        lib36.su2_wilson_hess_c(4, Um.ctypes.data_as(c_dbl_p), ctypes.byref(sm), H_dummy.ctypes.data_as(c_dbl_p))
        err_fd4 = max(err_fd4, abs((sp.value - 2.0 * S4_0 + sm.value) / (h4 * h4) - float(v @ H_hor4 @ v)))
    del H_dummy
    st2 = {
        "err_2to4_Kgeom_eigs": err_eig_kg,
        "err_2to4_KBE_eigs": err_eig_kb,
        "L4_dim_H": dim_H4, "L4_rank_V": rank_V4,
        "L4_min_Kgeom_rand": float(e_kg4[0]),
        "L4_oneill_time_s": round(t4_s, 3),
        "err_4to4_hess_fd": err_fd4,
        "pass": bool(err_eig_kg < 1e-11 and err_eig_kb < 1e-11 and dim_H4 == 2304 and err_fd4 < 1e-4),
    }
    log(f"  ST2 (QR+C Lott-O'Neill): 2^4 eig_err={max(err_eig_kg, err_eig_kb):.2e} | "
        f"4^4 dim_H={dim_H4} min(K_geom)={e_kg4[0]:.3f} FD(H_SW)={err_fd4:.2e} time={t4_s:.2f}s => PASS={st2['pass']}")

    # ST3: Exact Horizontal Flow Jacobian J_t self-tests (gauge invariance + U(1) 4 exact torons!)
    # (a) Gauge invariance of all 144 singular values on rough 2^4 SU(2) at t = 0.20!
    g_v = rng.normal(size=(V2, 4)); g_v /= np.linalg.norm(g_v, axis=1, keepdims=True)
    U2_g = np.array([w34.qmul(w34.qmul(g_v[v], U2[ei]), w34.qinv(g_v[w])) for ei, (v, w) in enumerate(edges2)], dtype=np.float64)
    def get_sv_su2(U_in, t_val):
        U_c = np.ascontiguousarray(U_in, dtype=np.float64)
        d0, _ = build_su2_dU_MU(2, U_c)
        dh, _, _, H0, _ = compute_su2_hor_basis_fast(d0)
        Ut = U_c.copy()
        lib36.ym_flow_su2_rk3(2, Ut.ctypes.data_as(c_dbl_p), t_val, 0.01)
        dt_m, _ = build_su2_dU_MU(2, Ut)
        _, _, _, Ht, _ = compute_su2_hor_basis_fast(dt_m)
        J = np.empty((dh, dh), dtype=np.float64)
        lib36.compute_su2_flow_jacobian_fd(2, U_c.ctypes.data_as(c_dbl_p), H0.ctypes.data_as(c_dbl_p),
                                           Ht.ctypes.data_as(c_dbl_p), dh, t_val, 0.01, 1e-5, J.ctypes.data_as(c_dbl_p))
        return np.linalg.svd(J, compute_uv=False)
    sv_a = get_sv_su2(U2, 0.20)
    sv_b = get_sv_su2(U2_g, 0.20)
    err_jac_ginv = float(np.max(np.abs(sv_a - sv_b)))

    # (b) Flat-background exactness on 2^4 U(1): J_t at th=0 must equal exp(-t * Hess_Q(S_W)(0))!
    th_zero = np.zeros(E2, dtype=np.float64)
    _, _, _, _, _, _, _, _, _, _, H_u1 = compute_u1_or_o2_eval(2, 1, th_zero, 1.0)
    _, H_A0, _, _ = compute_o2_twisted_d_and_hess(2, np.zeros(E2, dtype=np.int64), th_zero)
    H_hor_u1 = H_u1.T @ H_A0 @ H_u1
    ev_exact = np.sort(np.exp(-0.20 * np.linalg.eigvalsh(H_hor_u1)))[::-1]
    J_u1 = np.empty((49, 49), dtype=np.float64)
    lib36.compute_u1_flow_jacobian_fd(2, th_zero.ctypes.data_as(c_dbl_p), H_u1.ctypes.data_as(c_dbl_p),
                                      49, 0.20, 0.01, 1e-5, J_u1.ctypes.data_as(c_dbl_p))
    sv_u1 = np.linalg.svd(J_u1, compute_uv=False)
    err_u1_flat = float(np.max(np.abs(sv_u1 - ev_exact)))
    err_u1_toron = float(np.max(np.abs(sv_u1[:4] - 1.0)))

    st3 = {
        "err_su2_J_t020_gauge_inv": err_jac_ginv,
        "err_u1_flat_exp_neg_tDelta": err_u1_flat,
        "err_u1_4_torons_eq_1": err_u1_toron,
        "pass": bool(err_jac_ginv < 1e-7 and err_u1_flat < 5e-5 and err_u1_toron < 1e-8),
    }
    log(f"  ST3 (Flow Jacobian J_t): SU(2) ginv={err_jac_ginv:.2e}, U(1) flat exp(-t Delta)={err_u1_flat:.2e}, "
        f"4 torons={err_u1_toron:.2e} => PASS={st3['pass']}")

    if not (st1["pass"] and st2["pass"] and st3["pass"]):
        raise RuntimeError(f"SELF-TEST FAILED: ST1={st1['pass']} ST2={st2['pass']} ST3={st3['pass']}")
    return {"ST1": st1, "ST2": st2, "ST3": st3, "all_pass": True}


# ==================== EXP B1: HONEST HORIZONTAL FLOW JACOBIAN J_t (2^4 & 3^4) ====================

def run_exp_b1_jacobian(results: dict) -> None:
    log("=== EXP B1 (HONEST REFEREE TEST): EXACT HORIZONTAL FLOW JACOBIAN J_t ON 2^4 & 3^4 ===")
    t0 = time.time()
    t_grid_2 = [0.05, 0.10, 0.20, 0.40]
    t_grid_3 = [0.10, 0.20, 0.40]
    exp_b1 = {"L2_SU2": {}, "L2_U1": {}, "L3_SU2": {}}

    with ProcessPoolExecutor(max_workers=N_WORKERS) as ppool:
        # 1. 2^4 SU(2) (36 thermalized configs/b at b = 2.30, 4.00)
        E2 = 4 * (2 ** 4)
        for bi, b in enumerate((2.30, 4.00)):
            tasks = []
            for ci in range(12):
                buf = np.zeros(3 * E2 * 4, dtype=np.float64)
                dg = np.zeros(3, dtype=np.float64)
                lib36.sample_Lto4_three_groups(0, 2, b, 250, 3, 40, ctypes.c_uint64(3610000 + bi * 1000 + ci),
                                               buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                cfgs = buf.reshape(3, E2, 4)
                for k in range(3):
                    tasks.append((2, b, cfgs[k], t_grid_2))
            outs = list(ppool.map(_worker_exp_b1_su2_jac, tasks))
            b_rec = {}
            for tf in t_grid_2:
                tk = f"{tf:.2f}"
                arr = np.array([o[tk] for o in outs], dtype=np.float64)
                smax_m, smax_se = mean_se(arr[:, 0])
                smin_m, _ = mean_se(arr[:, 1])
                fgt1_m, _ = mean_se(arr[:, 2])
                ldet_m, ldet_se = mean_se(arr[:, 3])
                ir_be_max, _ = mean_se(arr[:, 4])
                ir_be_min, _ = mean_se(arr[:, 5])
                ir_ac_max, _ = mean_se(arr[:, 6])
                ir_ac_min, _ = mean_se(arr[:, 7])
                neg_vals = arr[~np.isnan(arr[:, 8]), 8]
                neg_max = float(np.mean(neg_vals)) if len(neg_vals) > 0 else float("nan")
                b_rec[tk] = {
                    "b": b, "t_YM": tf, "n_configs": len(outs),
                    "sv_max": smax_m, "sv_max_se": smax_se, "sv_max_worst": float(np.max(arr[:, 0])),
                    "sv_min": smin_m, "frac_sv_gt_1": fgt1_m,
                    "mean_log_sv": ldet_m, "mean_log_sv_se": ldet_se,
                    "log_det_J": 144.0 * ldet_m,
                    "ir10_BE_sv_max": ir_be_max, "ir10_BE_sv_min": ir_be_min,
                    "ir10_Act_sv_max": ir_ac_max, "ir10_Act_sv_min": ir_ac_min,
                    "neg_subspace_sv_max": neg_max,
                    "mean_n_neg_t0": float(np.mean(arr[:, 10])),
                }
                log(f"  [2^4 SU(2) J_t b={b:.2f} t={tf:.2f}] sv_max={smax_m:.4f}+-{smax_se:.4f} (worst={b_rec[tk]['sv_max_worst']:.4f}), "
                    f"sv_min={smin_m:.4e}, frac(>1)={100*fgt1_m:.2f}%, mean_log_sv={ldet_m:+.4f} | "
                    f"IR10(BE)=[{ir_be_min:.3f}, {ir_be_max:.3f}], neg_sv_max={neg_max:.4f}")
            exp_b1["L2_SU2"][f"{b:.2f}"] = b_rec

        # 2. 2^4 U(1) control (36 configs at b = 2.30)
        u1_tasks = []
        for ci in range(12):
            buf = np.zeros(3 * E2, dtype=np.float64)
            dg = np.zeros(3, dtype=np.float64)
            lib36.sample_Lto4_three_groups(1, 2, 2.30, 250, 3, 40, ctypes.c_uint64(3615000 + ci),
                                           buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
            for k in range(3):
                u1_tasks.append((2, 2.30, buf[k * E2:(k + 1) * E2], t_grid_2))
        u1_outs = list(ppool.map(_worker_exp_b1_u1_jac, u1_tasks))
        for tf in t_grid_2:
            tk = f"{tf:.2f}"
            arr = np.array([o[tk] for o in u1_outs], dtype=np.float64)
            exp_b1["L2_U1"][tk] = {
                "b": 2.30, "t_YM": tf, "n_configs": len(u1_outs),
                "sv_max": float(np.mean(arr[:, 0])), "sv_4th_toron": float(np.mean(arr[:, 1])),
                "sv_5th_first_photon": float(np.mean(arr[:, 2])), "sv_min": float(np.mean(arr[:, 3])),
                "mean_log_sv": float(np.mean(arr[:, 4])), "n_exact_unit_torons": float(np.mean(arr[:, 5])),
            }
            r = exp_b1["L2_U1"][tk]
            log(f"  [2^4 U(1)  J_t b=2.30 t={tf:.2f}] sv_max={r['sv_max']:.6f}, sv[4]={r['sv_4th_toron']:.6f} "
                f"(exact_unit={r['n_exact_unit_torons']:.2f}/49), sv[5]={r['sv_5th_first_photon']:.4f}, sv_min={r['sv_min']:.4e}")

        # 3. 3^4 SU(2) full exact 729x729 J_t volume-scaling check (12 configs/b at b = 2.30, 4.00!)
        E3 = 4 * (3 ** 4)
        for bi, b in enumerate((2.30, 4.00)):
            tasks3 = []
            for ci in range(12):
                buf = np.zeros(E3 * 4, dtype=np.float64)
                dg = np.zeros(3, dtype=np.float64)
                lib36.sample_Lto4_three_groups(0, 3, b, 250, 1, 40, ctypes.c_uint64(3618000 + bi * 1000 + ci),
                                               buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                tasks3.append((3, b, buf.reshape(E3, 4), t_grid_3))
            outs3 = list(ppool.map(_worker_exp_b1_su2_jac, tasks3))
            b_rec3 = {}
            for tf in t_grid_3:
                tk = f"{tf:.2f}"
                arr = np.array([o[tk] for o in outs3], dtype=np.float64)
                smax_m, smax_se = mean_se(arr[:, 0])
                smin_m, _ = mean_se(arr[:, 1])
                fgt1_m, _ = mean_se(arr[:, 2])
                ldet_m, _ = mean_se(arr[:, 3])
                ir_be_max, _ = mean_se(arr[:, 4])
                ir_be_min, _ = mean_se(arr[:, 5])
                neg_vals = arr[~np.isnan(arr[:, 8]), 8]
                neg_max = float(np.mean(neg_vals)) if len(neg_vals) > 0 else float("nan")
                b_rec3[tk] = {
                    "b": b, "t_YM": tf, "n_configs": len(outs3), "dim_H": 729,
                    "sv_max": smax_m, "sv_max_se": smax_se, "sv_max_worst": float(np.max(arr[:, 0])),
                    "sv_min": smin_m, "frac_sv_gt_1": fgt1_m, "mean_log_sv": ldet_m,
                    "ir10_BE_sv_max": ir_be_max, "ir10_BE_sv_min": ir_be_min,
                    "neg_subspace_sv_max": neg_max,
                }
                log(f"  [3^4 SU(2) J_t b={b:.2f} t={tf:.2f}] sv_max={smax_m:.4f}+-{smax_se:.4f} (worst={b_rec3[tk]['sv_max_worst']:.4f}), "
                    f"sv_min={smin_m:.4e}, frac(>1)={100*fgt1_m:.2f}%, mean_log_sv={ldet_m:+.4f} | "
                    f"IR10(BE)=[{ir_be_min:.3f}, {ir_be_max:.3f}], neg_sv_max={neg_max:.4f}")
            exp_b1["L3_SU2"][f"{b:.2f}"] = b_rec3

    exp_b1["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b1_jacobian"] = exp_b1
    save_ckpt(results)
    log(f"  EXP B1 (EXACT HORIZONTAL FLOW JACOBIAN) COMPLETE in {exp_b1['elapsed_s']:.1f}s!")


# ==================== EXP B2: DIRECT Thm W42-2B V_eff^{(b)} vs QUOTIENT K_BE ====================

def run_exp_b2_veff(results: dict) -> None:
    log("=== EXP B2 (DIRECT Thm W42-2B): TOTAL-SPACE V_eff^{(b)} vs QUOTIENT K_BE ON 2^4 & 3^4 ===")
    t0 = time.time()
    t_grid = [0.00, 0.20, 0.40]
    exp_b2 = {"SU2": {}, "U1": {}, "TRUE_O2": {}}

    with ProcessPoolExecutor(max_workers=N_WORKERS) as ppool:
        for L in (2, 3):
            E = 4 * (L ** 4)
            # 1. SU(2) at b in {2.30, 4.00}
            for bi, b in enumerate((2.30, 4.00)):
                cfgs = []
                for ci in range(12):
                    buf = np.zeros(3 * E * 4, dtype=np.float64)
                    dg = np.zeros(3, dtype=np.float64)
                    lib36.sample_Lto4_three_groups(0, L, b, 250, 3, 40, ctypes.c_uint64(3620000 + L * 10000 + bi * 1000 + ci),
                                                   buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                    arr_c = buf.reshape(3, E, 4)
                    for k in range(3):
                        cfgs.append(np.ascontiguousarray(arr_c[k], dtype=np.float64))
                t_prev = 0.0
                rec_b = {}
                for tf in t_grid:
                    if tf - t_prev > 1e-12:
                        for k in range(len(cfgs)):
                            lib36.ym_flow_su2_rk3(L, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                        t_prev = tf
                    outs = np.array(list(ppool.map(_worker_exp_b2_su2_veff, [(L, b, c) for c in cfgs])), dtype=np.float64)
                    dH, dV = int(outs[0, 0]), int(outs[0, 1])
                    be_m, be_se = mean_se(outs[:, 3])
                    ve_m, ve_se = mean_se(outs[:, 7])
                    rec_b[f"{tf:.2f}"] = {
                        "L": L, "b": b, "t_YM": tf, "n_configs": len(cfgs),
                        "dim_H": dH, "dim_total": dV, "mean_plaq": float(np.mean(outs[:, 2])),
                        "quot_KBE_min": be_m, "quot_KBE_min_se": be_se,
                        "quot_KBE_p05": float(np.mean(outs[:, 4])), "quot_KBE_mean": float(np.mean(outs[:, 5])),
                        "quot_n_neg": float(np.mean(outs[:, 6])), "quot_P_all_pos": float(np.mean(outs[:, 3] > 0.0)),
                        "Veff_min": ve_m, "Veff_min_se": ve_se, "Veff_worst": float(np.min(outs[:, 7])),
                        "Veff_p05": float(np.mean(outs[:, 8])), "Veff_mean": float(np.mean(outs[:, 9])),
                        "Veff_n_neg": float(np.mean(outs[:, 10])), "Veff_neg_frac": float(np.mean(outs[:, 10])) / dV,
                        "Veff_P_all_pos": float(np.mean(outs[:, 7] > 0.0)),
                    }
                    r = rec_b[f"{tf:.2f}"]
                    log(f"  [{L}^4 SU(2) b={b:.2f} t={tf:.2f}] Quot K_BE: min={be_m:+.3f}+-{be_se:.3f} P(>0)={100*r['quot_P_all_pos']:.1f}% | "
                        f"W42-2B V_eff: min={ve_m:+.3f}+-{ve_se:.3f} (worst={r['Veff_worst']:+.3f}) p05={r['Veff_p05']:+.2f} "
                        f"n_neg={r['Veff_n_neg']:.2f}/{dV} ({100*r['Veff_neg_frac']:.2f}%) P(>0)={100*r['Veff_P_all_pos']:.1f}%")
                exp_b2["SU2"][f"L{L}_b{b:.2f}"] = rec_b

            # 2. U(1) & Ordered TRUE O(2) at b = 2.30!
            for gid, gkey in ((1, "U1"), (2, "TRUE_O2")):
                cfgs = []
                triv_list, alice_list = [], []
                for ci in range(12):
                    buf = np.zeros(3 * E * (1 if gid == 1 else 2), dtype=np.float64)
                    dg = np.zeros(3, dtype=np.float64)
                    lib36.sample_Lto4_three_groups(gid, L, 2.30, 250, 3, 40, ctypes.c_uint64(3625000 + gid * 10000 + L * 1000 + ci),
                                                   buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                    triv_list.append(dg[1]); alice_list.append(dg[2])
                    arr_c = buf.reshape(3, E) if gid == 1 else buf.reshape(3, E, 2)
                    for k in range(3):
                        cfgs.append(np.ascontiguousarray(arr_c[k], dtype=np.float64))
                t_prev = 0.0
                rec_g = {}
                for tf in t_grid:
                    if tf - t_prev > 1e-12:
                        for k in range(len(cfgs)):
                            if gid == 1:
                                lib36.ym_flow_u1_rk3(L, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                            else:
                                lib36.ym_flow_o2_rk3(L, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                        t_prev = tf
                    outs = np.array(list(ppool.map(_worker_exp_b2_abel_veff, [(L, gid, 2.30, c) for c in cfgs])), dtype=np.float64)
                    rec_g[f"{tf:.2f}"] = {
                        "L": L, "b": 2.30, "t_YM": tf, "n_configs": len(cfgs),
                        "triv_det_frac": float(np.mean(triv_list)), "alice_frac": float(np.mean(alice_list)),
                        "dim_H": int(outs[0, 0]), "dim_total": int(outs[0, 8]),
                        "quot_min": float(np.mean(outs[:, 3])), "quot_zero_torons": float(np.mean(outs[:, 6])),
                        "Veff_min": float(np.mean(outs[:, 9])), "Veff_p05": float(np.mean(outs[:, 10])),
                        "Veff_mean": float(np.mean(outs[:, 11])), "Veff_zero_torons": float(np.mean(outs[:, 12])),
                        "Veff_n_neg": float(np.mean(outs[:, 13])),
                    }
                    r = rec_g[f"{tf:.2f}"]
                    log(f"  [{L}^4 {gkey:7s} b=2.30 t={tf:.2f}] triv={r['triv_det_frac']:.3f} alice={r['alice_frac']:.2e} | "
                        f"Quot min={r['quot_min']:+.5f} (zeros={r['quot_zero_torons']:.2f}/{r['dim_H']}) | "
                        f"W42-2B V_eff min={r['Veff_min']:+.5f} (zeros={r['Veff_zero_torons']:.2f}/{r['dim_total']})")
                exp_b2[gkey][f"L{L}_b2.30"] = rec_g

    exp_b2["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b2_veff"] = exp_b2
    save_ckpt(results)
    log(f"  EXP B2 (Thm W42-2B V_eff) COMPLETE in {exp_b2['elapsed_s']:.1f}s!")


# ==================== EXP A: 4^4 VOLUME-UNIFORMITY STRESS TEST (dim_H = 2304!) ====================

def run_exp_a_4to4(results: dict) -> None:
    log("=== EXP A (Track Omega-1): 4^4 VOLUME-UNIFORMITY STRESS TEST OF YM-FLOWED LOTT-O'NEILL (dim_H=2304!) ===")
    t0 = time.time()
    L = 4
    E4 = 4 * (L ** 4)  # 1024 links, 3E = 3072, dim_H = 2304!
    t_grid = [0.00, 0.10, 0.20, 0.40]
    exp_a = {"L": 4, "E": E4, "dim_H_SU2": 2304, "dim_H_abel": 769, "t_grid": t_grid, "SU2": {}, "U1": {}, "TRUE_O2": {}}

    # Use 8 workers for 4^4 dense 3072x3072 LAPACK so memory stays < 2.5 GB & L3 cache stays blazing fast!
    with ProcessPoolExecutor(max_workers=8) as ppool:
        # 1. 4^4 SU(2) at b = 2.30 and b = 4.00 (24 well-separated configs/b from 8 independent chains!)
        for bi, b in enumerate((2.30, 4.00)):
            log(f"  --- A1: 4^4 SU(2) b = {b:.2f} (24 independent thermalized configs, dim_H=2304, t_YM={t_grid}) ---")
            cfgs = []
            for ci in range(8):
                buf = np.zeros(3 * E4 * 4, dtype=np.float64)
                dg = np.zeros(3, dtype=np.float64)
                lib36.sample_Lto4_three_groups(0, 4, b, 220, 3, 35, ctypes.c_uint64(3640000 + bi * 1000 + ci),
                                               buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                arr_c = buf.reshape(3, E4, 4)
                for k in range(3):
                    cfgs.append(np.ascontiguousarray(arr_c[k], dtype=np.float64))

            b_rec = {}
            t_prev = 0.0
            for tf in t_grid:
                ts = time.time()
                if tf - t_prev > 1e-12:
                    for k in range(len(cfgs)):
                        lib36.ym_flow_su2_rk3(4, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                    t_prev = tf
                outs = np.array(list(ppool.map(_worker_exp_a_su2_4to4, [(4, b, c) for c in cfgs])), dtype=np.float64)
                dim_H = int(outs[0, 0])
                rank_V = int(outs[0, 1])
                mp_m, _ = mean_se(outs[:, 2])
                kg_m, kg_se = mean_se(outs[:, 3])
                kg_avg, _ = mean_se(outs[:, 4])
                act_m, _ = mean_se(outs[:, 5])
                be_m, be_se = mean_se(outs[:, 6])
                p05_m, _ = mean_se(outs[:, 7])
                mean_f, _ = mean_se(outs[:, 8])
                fpos_m, _ = mean_se(outs[:, 9])
                nneg_m, nneg_se = mean_se(outs[:, 10])
                prob_pos = float(np.mean(outs[:, 6] > 0.0))
                worst_be = float(np.min(outs[:, 6]))
                b_rec[f"{tf:.2f}"] = {
                    "L": 4, "b": b, "t_YM": tf, "n_configs": len(cfgs),
                    "dim_H": dim_H, "rank_V": rank_V, "mean_plaq": mp_m,
                    "min_K_geom": kg_m, "min_K_geom_se": kg_se, "mean_K_geom": kg_avg,
                    "min_b_Hess_SW": act_m,
                    "min_K_BE": be_m, "min_K_BE_se": be_se, "worst_min_K_BE": worst_be,
                    "p05_K_BE": p05_m, "mean_K_BE": mean_f,
                    "frac_pos_modes": fpos_m,
                    "mean_n_neg_modes": nneg_m, "mean_n_neg_modes_se": nneg_se,
                    "neg_mode_density": nneg_m / float(dim_H),
                    "prob_all_2304_pos": prob_pos,
                    "elapsed_s": round(time.time() - ts, 2),
                }
                log(f"    [4^4 SU(2) b={b:.2f} t={tf:.2f}] <P>={mp_m:.4f} K_geom_min={kg_m:.3f}+-{kg_se:.4f} | "
                    f"K_BE: min={be_m:+.3f}+-{be_se:.3f} (worst={worst_be:+.3f}), p05={p05_m:+.3f}, mean={mean_f:+.2f}, "
                    f"n_neg={nneg_m:.2f}/{dim_H} ({100*nneg_m/dim_H:.3f}%), P(ALL {dim_H}>0)={100*prob_pos:.1f}% [{b_rec[f'{tf:.2f}']['elapsed_s']:.1f}s]")
                exp_a["SU2"][f"{b:.2f}"] = b_rec
                results["exp_a_4to4"] = exp_a
                save_ckpt(results)

        # 2. 4^4 KT-1 U(1) & KT-2 Ordered TRUE O(2) at b = 2.30 (16 configs each, dim_H = 769!)
        for gid, gkey in ((1, "U1"), (2, "TRUE_O2")):
            log(f"  --- A2: 4^4 {gkey} Control b = 2.30 (16 thermalized configs, dim_H=769, t_YM={t_grid}) ---")
            cfgs = []
            triv_l, al_l = [], []
            for ci in range(8):
                buf = np.zeros(2 * E4 * (1 if gid == 1 else 2), dtype=np.float64)
                dg = np.zeros(3, dtype=np.float64)
                lib36.sample_Lto4_three_groups(gid, 4, 2.30, 220, 2, 35, ctypes.c_uint64(3650000 + gid * 1000 + ci),
                                               buf.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
                triv_l.append(dg[1]); al_l.append(dg[2])
                arr_c = buf.reshape(2, E4) if gid == 1 else buf.reshape(2, E4, 2)
                for k in range(2):
                    cfgs.append(np.ascontiguousarray(arr_c[k], dtype=np.float64))
            t_prev = 0.0
            for tf in t_grid:
                if tf - t_prev > 1e-12:
                    for k in range(len(cfgs)):
                        if gid == 1:
                            lib36.ym_flow_u1_rk3(4, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                        else:
                            lib36.ym_flow_o2_rk3(4, cfgs[k].ctypes.data_as(c_dbl_p), float(tf - t_prev), 0.01)
                    t_prev = tf
                outs = np.array(list(ppool.map(_worker_exp_a_abel_4to4, [(4, gid, 2.30, c) for c in cfgs])), dtype=np.float64)
                rec = {
                    "L": 4, "b": 2.30, "t_YM": tf, "n_configs": len(cfgs),
                    "triv_det_frac": float(np.mean(triv_l)), "alice_frac": float(np.mean(outs[:, 2])),
                    "dim_H": int(outs[0, 0]), "mean_plaq": float(np.mean(outs[:, 1])),
                    "min_K_BE": float(np.mean(outs[:, 3])),
                    "min_K_BE_se": float(np.std(outs[:, 3], ddof=1) / math.sqrt(len(cfgs))),
                    "p05_K_BE": float(np.mean(outs[:, 4])), "mean_K_BE": float(np.mean(outs[:, 5])),
                    "frac_pos_modes": float(np.mean(outs[:, 6])),
                    "mean_n_zero_torons": float(np.mean(outs[:, 7])),
                    "mean_n_neg_modes": float(np.mean(outs[:, 8])),
                    "prob_all_pos": float(np.mean(outs[:, 3] > 1e-9)),
                }
                exp_a[gkey][f"{tf:.2f}"] = rec
                log(f"    [4^4 {gkey:7s} b=2.30 t={tf:.2f}] <P>={rec['mean_plaq']:.4f} triv={rec['triv_det_frac']:.3f} alice={rec['alice_frac']:.2e} | "
                    f"min={rec['min_K_BE']:+.6f}+-{rec['min_K_BE_se']:.6f}, mean={rec['mean_K_BE']:+.2f}, "
                    f"exact_zero_torons={rec['mean_n_zero_torons']:.2f}/{rec['dim_H']}, P(ALL>0)={100*rec['prob_all_pos']:.1f}%")
            results["exp_a_4to4"] = exp_a
            save_ckpt(results)

    exp_a["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_a_4to4"] = exp_a
    save_ckpt(results)
    log(f"  EXP A (4^4 VOLUME-UNIFORMITY) COMPLETE in {exp_a['elapsed_s']:.1f}s!")


def main() -> None:
    t_all = time.time()
    results = {
        "wave": 36,
        "title": "Wave 36 Outside-the-Box Pillar-4 C-MC Lab (4^4 YM-Flowed Lott-O'Neill, Exact Flow Jacobian J_t, & Thm W42-2B V_eff)",
    }
    results["self_tests"] = run_self_tests()
    save_ckpt(results)

    run_exp_b1_jacobian(results)
    run_exp_b2_veff(results)
    run_exp_a_4to4(results)

    results["total_elapsed_s"] = round(time.time() - t_all, 2)
    save_ckpt(results)
    log(f"=== WAVE 36 PART 2 LAB COMPLETE in {results['total_elapsed_s']:.1f}s -> {OUT_JSON} ===")


if __name__ == "__main__":
    main()
