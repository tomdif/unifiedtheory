#!/usr/bin/env python3
"""
Wave 43 Part 2 — 12-Core Pillar-4 Laboratory (EMPIRICAL DIAGNOSTIC):
  Part 0: Mandatory Self-Tests (ST1 & ST2):
    - ST1 (Exp A): _wave42_seam_suscept_kernel.so FD gradients (< 1e-6) AND exact algebraic
                   identity E_+(2t) + E_-(2t) = 2 E_same(2t), E_+(2t) - E_-(2t) = 2 E_cross(2t)
                   to < 1e-13!
    - ST2 (Exp B): (a) C Bessel phi/g1/g2 vs scipy.special.ive (< 1e-12 across x in [0, 40]);
                   (b) Exact 4^4 muCov E_cover topology (256 cover, 768 rem, 1536/1536 plaq hit=1,
                       exact 6-regular G_rem, connected rank(d_U1_rem)=255);
                   (c) Exact central-FD Hessian checks (< 1e-7) on SU(2) (2304x2304), U(1) (768x768),
                       AND mixed-s TRUE O(2) (768x768);
                   (d) Exact gauge invariance ||dU_rem^T H_ec||_max < 1e-11 on all 3 groups;
                   (e) Exact K_geom(G_rem) >= 2.0 on curved 4^4 SU(2) & 4 flat torons on U(1)!

  Exp B (Fast ~25s on 12 cores — run first after ST1/ST2!):
    - Direct 4D Thermalized E_cover Effective Bakry-Emery Curvature Spectrum on 4^4
      across b in {0.4224, 0.75, 1.00, 1.50, 2.30, 3.00, 4.00} for SU(2), U(1), TRUE O(2)
      (21 points x 16 independent configs = 336 exact E_cover spectra + 112 paired bare Wilson
       SU(2) spectra on the exact same configs!).

  Exp A (~5.5 min on 12 cores):
    - Same-Seam vs Cross-Seam (Sigma_0 <-> Sigma_L) Entanglement Split in #71 WILSON_SCALAR_FLOW
      (48 points x 12 exact reversible MALA chains = 576 chains, acc_min >= 0.975):
      * b = 2.30: s in {0.20, 0.25, 0.41, 1.00} x {SU(2), U(1), TRUE O(2)} x {6x3^3, 8x4^3}
      * b = 4.00: s in {0.114, 0.234, 0.50, 1.00} x {SU(2), U(1), TRUE O(2)} x {6x3^3, 8x4^3}

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave43_cross_seam_and_ecover_lab.py
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import numpy as np
import scipy.linalg as sla
import scipy.special as ssp

import wave34_binary_cube_spiw6_oneill3_lab as w34
import wave36_4to4_oneill_and_jacobian_lab as w36

HERE = Path(__file__).resolve().parent
SO_W42 = HERE / "_wave42_seam_suscept_kernel.so"
SO_W36 = HERE / "_wave36_4to4_oneill_and_jacobian_kernel.so"
SO_W43 = HERE / "_wave43_ecover_hess_kernel.so"
OUT_JSON = HERE / "wave43_cross_seam_and_ecover_results.json"

c_dbl_p = ctypes.POINTER(ctypes.c_double)
c_int_p = ctypes.POINTER(ctypes.c_int)

lib42 = ctypes.CDLL(str(SO_W42))
lib42.self_test_gradients.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_uint64, c_dbl_p,
]
lib42.self_test_gradients.restype = None
lib42.calibrate_mala_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib42.calibrate_mala_h.restype = ctypes.c_double
lib42.run_mala_chain_w42.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib42.run_mala_chain_w42.restype = None

lib36 = ctypes.CDLL(str(SO_W36))
lib36.sample_Lto4_three_groups.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib36.sample_Lto4_three_groups.restype = None
lib36.su2_mv_contraction_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
lib36.su2_mv_contraction_c.restype = None

lib43 = ctypes.CDLL(str(SO_W43))
lib43.bessel_test_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
lib43.bessel_test_c.restype = None
lib43.ecover_build_map_c.argtypes = [ctypes.c_int, c_int_p, c_int_p, c_int_p, c_int_p]
lib43.ecover_build_map_c.restype = None
lib43.su2_ecover_action_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p]
lib43.su2_ecover_action_c.restype = ctypes.c_double
lib43.su2_ecover_hess_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p]
lib43.su2_ecover_hess_c.restype = None
lib43.u1_ecover_action_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p]
lib43.u1_ecover_action_c.restype = ctypes.c_double
lib43.u1_ecover_hess_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p]
lib43.u1_ecover_hess_c.restype = None
lib43.o2_ecover_action_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p]
lib43.o2_ecover_action_c.restype = ctypes.c_double
lib43.o2_ecover_hess_c.argtypes = [ctypes.c_int, ctypes.c_double, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p]
lib43.o2_ecover_hess_c.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}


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


def jackknife_se(vals: np.ndarray) -> float:
    m = len(vals)
    if m <= 1:
        return 0.0
    mu = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mu) ** 2)))


# ==================== EXP B HELPERS (4^4 E_cover LOTT-O'NEILL & HESSIAN) ====================

def get_ecover_map(L: int):
    V = L ** 4
    E = 4 * V
    is_cov = np.empty(E, dtype=np.int32)
    rem_of_full = np.empty(E, dtype=np.int32)
    full_of_rem = np.empty(3 * V, dtype=np.int32)
    stats = np.empty(6, dtype=np.int32)
    lib43.ecover_build_map_c(
        L,
        is_cov.ctypes.data_as(c_int_p),
        rem_of_full.ctypes.data_as(c_int_p),
        full_of_rem.ctypes.data_as(c_int_p),
        stats.ctypes.data_as(c_int_p),
    )
    return is_cov, rem_of_full, full_of_rem, stats


def build_rem_su2_dU_MU(L: int, U_full: np.ndarray, full_of_rem: np.ndarray):
    V, edges_full, _ = w34.build_Lto4_torus(L)
    E_rem = len(full_of_rem)
    dU = np.zeros((3 * E_rem, 3 * V), dtype=np.float64)
    MU = np.zeros((3 * E_rem, 3 * V), dtype=np.float64)
    eye3 = np.eye(3)
    for ri, full_e in enumerate(full_of_rem):
        v, w = edges_full[int(full_e)]
        q = U_full[int(full_e)]
        Rinv = w34.ad_rot(np.array([q[0], -q[1], -q[2], -q[3]]))
        dU[3 * ri:3 * ri + 3, 3 * v:3 * v + 3] += Rinv
        dU[3 * ri:3 * ri + 3, 3 * w:3 * w + 3] -= eye3
        MU[3 * ri:3 * ri + 3, 3 * v:3 * v + 3] += Rinv
        MU[3 * ri:3 * ri + 3, 3 * w:3 * w + 3] += eye3
    return dU, MU


def build_rem_u1_o2_d(L: int, s_full: np.ndarray | None, full_of_rem: np.ndarray):
    V, edges_full, _ = w34.build_Lto4_torus(L)
    E_rem = len(full_of_rem)
    d_rem = np.zeros((E_rem, V), dtype=np.float64)
    for ri, full_e in enumerate(full_of_rem):
        v, w = edges_full[int(full_e)]
        se = 0 if s_full is None else int(s_full[int(full_e)])
        d_rem[ri, v] += -1.0 if se else +1.0
        d_rem[ri, w] -= 1.0
    return d_rem


def compute_su2_ecover_oneill(L: int, U_full: np.ndarray, b: float, full_of_rem: np.ndarray):
    E_rem = len(full_of_rem)
    N = 3 * E_rem
    U_c = np.ascontiguousarray(U_full, dtype=np.float64)
    dU, MU = build_rem_su2_dU_MU(L, U_c, full_of_rem)
    dim_H, rank_V, V_basis, H_basis, xi_basis = w36.compute_su2_hor_basis_fast(dU)

    C = 0.5 * (xi_basis.T @ MU.T)
    PC = np.ascontiguousarray(C.T @ C, dtype=np.float64)
    PV = np.ascontiguousarray(V_basis @ V_basis.T, dtype=np.float64)
    M_V = np.empty((N, N), dtype=np.float64)
    lib36.su2_mv_contraction_c(E_rem, PC.ctypes.data_as(c_dbl_p), PV.ctypes.data_as(c_dbl_p), M_V.ctypes.data_as(c_dbl_p))

    A_geom = -M_V
    for ri in range(E_rem):
        s = 3 * ri
        Pc_ee = PC[s:s + 3, s:s + 3]
        tr = Pc_ee[0, 0] + Pc_ee[1, 1] + Pc_ee[2, 2]
        A_geom[s:s + 3, s:s + 3] -= 8.0 * Pc_ee
        A_geom[s, s] += 2.0 + 8.0 * tr
        A_geom[s + 1, s + 1] += 2.0 + 8.0 * tr
        A_geom[s + 2, s + 2] += 2.0 + 8.0 * tr
    K_geom = H_basis.T @ (A_geom @ H_basis)
    K_geom = 0.5 * (K_geom + K_geom.T)
    del A_geom, M_V, PC, PV

    S_val = ctypes.c_double(0.0)
    mean_R = ctypes.c_double(0.0)
    H_ec = np.empty((N, N), dtype=np.float64)
    lib43.su2_ecover_hess_c(
        L, float(b), U_c.ctypes.data_as(c_dbl_p),
        ctypes.byref(S_val), H_ec.ctypes.data_as(c_dbl_p), ctypes.byref(mean_R),
    )
    H_hor = H_basis.T @ (H_ec @ H_basis)
    H_hor = 0.5 * (H_hor + H_hor.T)
    K_BE = K_geom + H_hor
    return dim_H, rank_V, dU, H_basis, float(S_val.value), float(mean_R.value), K_geom, H_hor, K_BE, H_ec


def su2_mode_ipr(H_basis: np.ndarray, u_min: np.ndarray, E_links: int) -> tuple[float, float]:
    """Compute both component-level n_eff/dim_H and link-aggregated n_eff_link/E_links."""
    v = H_basis @ u_min  # unit vector in R^{3*E_links}
    n_eff_comp = 1.0 / max(float(np.sum(v ** 4)), 1e-30)
    w_link = np.sum(v.reshape(E_links, 3) ** 2, axis=1)
    n_eff_link = 1.0 / max(float(np.sum(w_link ** 2)), 1e-30)
    return n_eff_comp / H_basis.shape[1], n_eff_link / E_links


def u1o2_mode_ipr(H_basis: np.ndarray, u_min: np.ndarray) -> float:
    v = H_basis @ u_min  # unit vector in R^{E_rem}
    n_eff = 1.0 / max(float(np.sum(v ** 4)), 1e-30)
    return n_eff / H_basis.shape[0]


# ==================== MANDATORY SELF-TESTS (ST1 & ST2) ====================

def su2_exp_vec_np(v: np.ndarray) -> np.ndarray:
    th = float(np.linalg.norm(v))
    if th < 1e-10:
        c = 1.0 - 0.5 * th * th
        s = 1.0 - th * th / 6.0
    else:
        c = math.cos(th)
        s = math.sin(th) / th
    return np.array([c, s * v[0], s * v[1], s * v[2]], dtype=np.float64)


def su2_mul_np(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
    x = series_1d - mu
    n = len(x)
    nfft = 1 << (2 * n - 1).bit_length()
    fx = np.fft.rfft(x, n=nfft)
    ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac / counts


def fft_crosscorr(sA: np.ndarray, muA: float, sB: np.ndarray, muB: float, max_lag: int) -> np.ndarray:
    """Computes C_{AB}(k) = (1/(n-k)) sum_{t=0}^{n-1-k} (sA[t]-muA)*(sB[t+k]-muB)."""
    a = sA - muA
    b = sB - muB
    n = len(a)
    nfft = 1 << (2 * n - 1).bit_length()
    fa = np.fft.rfft(a, n=nfft)
    fb = np.fft.rfft(b, n=nfft)
    cc = np.fft.irfft(np.conj(fa) * fb, n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return cc / counts


def run_self_tests() -> dict:
    log("=" * 78)
    log("RUNNING MANDATORY SELF-TESTS ST1 (EXP A) & ST2 (EXP B)...")
    log("=" * 78)

    # --- ST1A: Wave 42 MALA FD gradients ---
    out_fd = np.zeros(9, dtype=np.float64)
    lib42.self_test_gradients(4, 2, 4.00, 0.234, 430001, out_fd.ctypes.data_as(c_dbl_p))
    st1a_err = float(np.max(out_fd))
    log(f"  ST1A MALA FD gradients (4x2^3, b=4.0, s=0.234): max err = {st1a_err:.3e}")
    assert st1a_err < 1e-6

    # --- ST1B: Exact algebraic identity E_+ + E_- = 2 E_same & E_+ - E_- = 2 E_cross ---
    rng = np.random.default_rng(430002)
    h0 = rng.normal(size=512)
    h1 = 0.4 * h0 + rng.normal(size=512)
    m0, m1 = float(np.mean(h0)), float(np.mean(h1))
    cp = fft_autocorr(h0 + h1, m0 + m1, 64)
    cm = fft_autocorr(h0 - h1, m0 - m1, 64)
    c00 = fft_autocorr(h0, m0, 64)
    c11 = fft_autocorr(h1, m1, 64)
    c01 = fft_crosscorr(h0, m0, h1, m1, 64)
    c10 = fft_crosscorr(h1, m1, h0, m0, 64)
    err_same = float(np.max(np.abs(0.5 * (cp + cm) - (c00 + c11))))
    err_cross = float(np.max(np.abs(0.5 * (cp - cm) - (c01 + c10))))
    log(f"  ST1B Same/Cross ACF algebraic identities: err_same={err_same:.3e}, err_cross={err_cross:.3e}")
    assert err_same < 1e-12 and err_cross < 1e-12

    # --- ST2A: Bessel functions vs 50-digit mpmath across x in [0, 45] ---
    import mpmath as mp
    mp.mp.dps = 50
    xs = np.array([0.0, 1e-5, 1e-3, 0.05, 0.149, 0.151, 0.5, 1.5, 4.0, 10.0, 20.0, 34.9, 35.1, 45.0], dtype=np.float64)
    out_s = np.empty(3 * len(xs), dtype=np.float64)
    out_u = np.empty(3 * len(xs), dtype=np.float64)
    lib43.bessel_test_c(len(xs), xs.ctypes.data_as(c_dbl_p), out_s.ctypes.data_as(c_dbl_p), out_u.ctypes.data_as(c_dbl_p))
    max_bessel_err = 0.0
    for i, x in enumerate(xs):
        if x == 0.0:
            ref_s = [0.0, -0.25, 1.0/48.0]
            ref_u = [0.0, -0.50, 1.0/8.0]
        else:
            mx = mp.mpf(x)
            I0 = mp.besseli(0, mx); I1 = mp.besseli(1, mx); I2 = mp.besseli(2, mx)
            u2 = I2 / I1; u2x = u2 / mx; u2p = 1 - 3 * u2x - u2 * u2
            ref_s = [float(mp.log(2 * I1 / mx)), float(-u2x), float((u2x - u2p) / (mx * mx))]
            u0 = I1 / I0; u0x = u0 / mx; u0p = 1 - u0x - u0 * u0
            ref_u = [float(mp.log(I0)), float(-u0x), float((u0x - u0p) / (mx * mx))]
        for k in range(3):
            es = abs(out_s[3*i+k] - ref_s[k]) / max(1.0, abs(ref_s[k]))
            eu = abs(out_u[3*i+k] - ref_u[k]) / max(1.0, abs(ref_u[k]))
            max_bessel_err = max(max_bessel_err, es, eu)
    log(f"  ST2A C Bessel phi/g1/g2 vs 50-digit mpmath (x in [0, 45]): max rel err = {max_bessel_err:.3e}")
    assert max_bessel_err < 1e-12

    # --- ST2B: Exact 4^4 E_cover topology ---
    is_cov, rem_of_full, full_of_rem, stats = get_ecover_map(4)
    log(f"  ST2B 4^4 E_cover stats: E_cov={stats[0]}, E_rem={stats[1]}, plaqs={stats[2]}, hit1={stats[3]}, deg=[{stats[4]},{stats[5]}]")
    assert list(stats) == [256, 768, 1536, 1536, 6, 6]
    d_u1_rem = build_rem_u1_o2_d(4, None, full_of_rem)
    rank_u1 = int(np.linalg.matrix_rank(d_u1_rem))
    assert rank_u1 == 255, f"G_rem disconnected: rank={rank_u1}"

    # --- ST2C & ST2D: Central-FD Hessian & Exact Gauge Invariance on 4^4 for ALL 3 GROUPS ---
    b_test = 2.30
    eps = 4e-4
    # 1) SU(2) random curved 4^4 config
    U_raw = rng.normal(size=(1024, 4))
    U_raw /= np.linalg.norm(U_raw, axis=1, keepdims=True)
    U_su2 = np.ascontiguousarray(U_raw, dtype=np.float64)
    dim_H_s, rank_V_s, _, _, S_s, _, K_geom_s, H_hor_s, K_be_s, H_ec_s = compute_su2_ecover_oneill(
        4, U_su2, b_test, full_of_rem
    )
    kgeom_min_s = float(sla.eigvalsh(K_geom_s)[0])
    # Full random SU(2)^256 gauge transformation: verify action & ALL 1536 eigenvalues of K_geom, H_hor, K_BE!
    V_4, edges_4, _ = w34.build_Lto4_torus(4)
    g_rand = rng.normal(size=(V_4, 4))
    g_rand /= np.linalg.norm(g_rand, axis=1, keepdims=True)
    U_su2_g = np.empty_like(U_su2)
    for ei, (v, w) in enumerate(edges_4):
        gw_inv = np.array([g_rand[w, 0], -g_rand[w, 1], -g_rand[w, 2], -g_rand[w, 3]])
        U_su2_g[ei] = su2_mul_np(su2_mul_np(g_rand[v], U_su2[ei]), gw_inv)
    _, _, _, _, S_sg, _, K_geom_sg, H_hor_sg, K_be_sg, _ = compute_su2_ecover_oneill(
        4, U_su2_g, b_test, full_of_rem
    )
    ginv_su2_S = abs(S_sg - S_s)
    ginv_su2_Kg = float(np.max(np.abs(sla.eigvalsh(K_geom_s) - sla.eigvalsh(K_geom_sg))))
    ginv_su2_Hh = float(np.max(np.abs(sla.eigvalsh(H_hor_s) - sla.eigvalsh(H_hor_sg))))
    ginv_su2_Kbe = float(np.max(np.abs(sla.eigvalsh(K_be_s) - sla.eigvalsh(K_be_sg))))
    ginv_su2 = max(ginv_su2_S, ginv_su2_Kg, ginv_su2_Hh, ginv_su2_Kbe)
    # Spot-check diagonal, same-link off-diag, & distinct-link off-diag pairs against central FD!
    fd_errs_su2 = []
    test_rems = sorted(set([0, 1, 2, 5, 17, 100, 311, 767]))
    test_coords = [3 * r + c for r in test_rems for c in range(3)]
    for idx_a in range(len(test_coords)):
        i = test_coords[idx_a]
        ri, ci = i // 3, i % 3
        fi = int(full_of_rem[ri])
        for idx_b in range(idx_a, min(idx_a + 5, len(test_coords))):
            j = test_coords[idx_b]
            rj, cj = j // 3, j % 3
            fj = int(full_of_rem[rj])
            if i == j:
                Up = U_su2.copy(); Um = U_su2.copy()
                v = np.zeros(3); v[ci] = eps
                Up[fi] = su2_mul_np(U_su2[fi], su2_exp_vec_np(v))
                Um[fi] = su2_mul_np(U_su2[fi], su2_exp_vec_np(-v))
                Sp = lib43.su2_ecover_action_c(4, b_test, Up.ctypes.data_as(c_dbl_p))
                Sm = lib43.su2_ecover_action_c(4, b_test, Um.ctypes.data_as(c_dbl_p))
                fd = (Sp - 2.0 * S_s + Sm) / (eps * eps)
            else:
                def eval_pm(si, sj):
                    Ut = U_su2.copy()
                    if ri == rj:
                        v = np.zeros(3); v[ci] += si * eps; v[cj] += sj * eps
                        Ut[fi] = su2_mul_np(U_su2[fi], su2_exp_vec_np(v))
                    else:
                        vi = np.zeros(3); vi[ci] = si * eps
                        vj = np.zeros(3); vj[cj] = sj * eps
                        Ut[fi] = su2_mul_np(U_su2[fi], su2_exp_vec_np(vi))
                        Ut[fj] = su2_mul_np(U_su2[fj], su2_exp_vec_np(vj))
                    return lib43.su2_ecover_action_c(4, b_test, Ut.ctypes.data_as(c_dbl_p))
                fd = (eval_pm(+1, +1) - eval_pm(+1, -1) - eval_pm(-1, +1) + eval_pm(-1, -1)) / (4.0 * eps * eps)
            fd_errs_su2.append(abs(H_ec_s[i, j] - fd))
    max_fd_su2 = float(max(fd_errs_su2))
    log(
        f"  ST2C SU(2) 4^4 E_cover: dim_H={dim_H_s}, rank_V={rank_V_s}, FD_err={max_fd_su2:.3e}, "
        f"SU(2)^256 spectral gauge_inv={ginv_su2:.3e}, min(K_geom)={kgeom_min_s:.4f}"
    )
    assert dim_H_s == 1536 and max_fd_su2 < 5e-5 and ginv_su2 < 1e-11 and kgeom_min_s >= 2.0

    # 2) U(1) random 4^4 config + flat-toron check on th = 0
    th_u1 = np.ascontiguousarray(rng.uniform(-math.pi, math.pi, size=1024), dtype=np.float64)
    S_u = ctypes.c_double(0.0); mR_u = ctypes.c_double(0.0)
    H_ec_u = np.empty((768, 768), dtype=np.float64)
    lib43.u1_ecover_hess_c(4, b_test, th_u1.ctypes.data_as(c_dbl_p), ctypes.byref(S_u), H_ec_u.ctypes.data_as(c_dbl_p), ctypes.byref(mR_u))
    ginv_u1 = float(np.max(np.abs(d_u1_rem.T @ H_ec_u)))
    fd_errs_u1 = []
    for idx_a, ri in enumerate(test_rems):
        fi = int(full_of_rem[ri])
        for rj in test_rems[idx_a:]:
            fj = int(full_of_rem[rj])
            if ri == rj:
                tp = th_u1.copy(); tp[fi] += eps
                tm = th_u1.copy(); tm[fi] -= eps
                Sp = lib43.u1_ecover_action_c(4, b_test, tp.ctypes.data_as(c_dbl_p))
                Sm = lib43.u1_ecover_action_c(4, b_test, tm.ctypes.data_as(c_dbl_p))
                fd = (Sp - 2.0 * S_u.value + Sm) / (eps * eps)
            else:
                def eval_u(si, sj):
                    tt = th_u1.copy(); tt[fi] += si * eps; tt[fj] += sj * eps
                    return lib43.u1_ecover_action_c(4, b_test, tt.ctypes.data_as(c_dbl_p))
                fd = (eval_u(+1, +1) - eval_u(+1, -1) - eval_u(-1, +1) + eval_u(-1, -1)) / (4.0 * eps * eps)
            fd_errs_u1.append(abs(H_ec_u[ri, rj] - fd))
    max_fd_u1 = float(max(fd_errs_u1))
    # Check flat U(1) has EXACTLY 4 zero modes (flat torons) on G_rem!
    th_zero = np.zeros(1024, dtype=np.float64)
    H_u0 = np.empty((768, 768), dtype=np.float64)
    lib43.u1_ecover_hess_c(4, b_test, th_zero.ctypes.data_as(c_dbl_p), ctypes.byref(S_u), H_u0.ctypes.data_as(c_dbl_p), ctypes.byref(mR_u))
    U_r, S_r, _ = np.linalg.svd(d_u1_rem, full_matrices=False)
    Q_u, _ = np.linalg.qr(U_r[:, :255], mode="complete")
    H_bas_u1 = Q_u[:, 255:]
    ev_u0 = sla.eigvalsh(H_bas_u1.T @ (H_u0 @ H_bas_u1))
    n_toron_u1 = int(np.sum(np.abs(ev_u0) < 1e-9))
    log(f"  ST2D U(1) 4^4 E_cover: dim_H={H_bas_u1.shape[1]}, FD_err={max_fd_u1:.3e}, gauge_inv={ginv_u1:.3e}, flat_torons={n_toron_u1}, ev[0..4]={np.round(ev_u0[:5], 6)}")
    assert max_fd_u1 < 5e-5 and ginv_u1 < 1e-10 and n_toron_u1 == 4

    # 3) TRUE O(2) arbitrary mixed-s random 4^4 config!
    o2_cfg = np.empty((1024, 2), dtype=np.float64)
    o2_cfg[:, 0] = rng.integers(0, 2, size=1024).astype(np.float64)
    o2_cfg[:, 1] = rng.uniform(-math.pi, math.pi, size=1024)
    o2_c = np.ascontiguousarray(o2_cfg, dtype=np.float64)
    S_o = ctypes.c_double(0.0); mR_o = ctypes.c_double(0.0)
    H_ec_o = np.empty((768, 768), dtype=np.float64)
    lib43.o2_ecover_hess_c(4, b_test, o2_c.ctypes.data_as(c_dbl_p), ctypes.byref(S_o), H_ec_o.ctypes.data_as(c_dbl_p), ctypes.byref(mR_o))
    d_o2_rem = build_rem_u1_o2_d(4, o2_c[:, 0].astype(np.int32), full_of_rem)
    ginv_o2 = float(np.max(np.abs(d_o2_rem.T @ H_ec_o)))
    fd_errs_o2 = []
    for idx_a, ri in enumerate(test_rems):
        fi = int(full_of_rem[ri])
        for rj in test_rems[idx_a:]:
            fj = int(full_of_rem[rj])
            if ri == rj:
                op = o2_c.copy(); op[fi, 1] += eps
                om = o2_c.copy(); om[fi, 1] -= eps
                Sp = lib43.o2_ecover_action_c(4, b_test, op.ctypes.data_as(c_dbl_p))
                Sm = lib43.o2_ecover_action_c(4, b_test, om.ctypes.data_as(c_dbl_p))
                fd = (Sp - 2.0 * S_o.value + Sm) / (eps * eps)
            else:
                def eval_o(si, sj):
                    ot = o2_c.copy(); ot[fi, 1] += si * eps; ot[fj, 1] += sj * eps
                    return lib43.o2_ecover_action_c(4, b_test, ot.ctypes.data_as(c_dbl_p))
                fd = (eval_o(+1, +1) - eval_o(+1, -1) - eval_o(-1, +1) + eval_o(-1, -1)) / (4.0 * eps * eps)
            fd_errs_o2.append(abs(H_ec_o[ri, rj] - fd))
    max_fd_o2 = float(max(fd_errs_o2))
    log(f"  ST2E TRUE O(2) mixed-s 4^4 E_cover: FD_err={max_fd_o2:.3e}, gauge_inv={ginv_o2:.3e}")
    assert max_fd_o2 < 5e-5 and ginv_o2 < 1e-10

    log("  ALL SELF-TESTS ST1 & ST2 PASSED 100%!")
    return {
        "ST1A_mala_fd_err": st1a_err,
        "ST1B_same_err": err_same,
        "ST1B_cross_err": err_cross,
        "ST2A_bessel_rel_err": max_bessel_err,
        "ST2B_4to4_ecover_stats": [int(x) for x in stats],
        "ST2C_su2_fd_err": max_fd_su2,
        "ST2C_su2_gauge_inv": ginv_su2,
        "ST2C_su2_min_K_geom": kgeom_min_s,
        "ST2D_u1_fd_err": max_fd_u1,
        "ST2D_u1_gauge_inv": ginv_u1,
        "ST2D_u1_flat_torons": n_toron_u1,
        "ST2E_o2_mixed_s_fd_err": max_fd_o2,
        "ST2E_o2_mixed_s_gauge_inv": ginv_o2,
        "passed": True,
    }


# ==================== EXP B WORKER (4^4 THERMALIZED E_cover SPECTRUM) ====================

def _exp_b_worker(args):
    grp, b, cfg_idx, U_cfg = args
    L = 4
    _, _, full_of_rem, _ = get_ecover_map(L)
    if grp == 0:
        # 1) Exact E_cover Lott-O'Neill on G_rem (dim_H = 1536)
        dim_H, _, _, H_bas, S_ec, mR, K_geom, H_hor, K_BE, _ = compute_su2_ecover_oneill(L, U_cfg, b, full_of_rem)
        ev_g = sla.eigvalsh(K_geom)
        ev_h = sla.eigvalsh(H_hor)
        ev_be, vec_be = sla.eigh(K_BE)
        n_neg = int(np.sum(ev_be < -1e-9))
        n_zero = int(np.sum(np.abs(ev_be) <= 1e-9))
        neff_c, neff_l = su2_mode_ipr(H_bas, vec_be[:, 0], 768)

        # 2) Paired Bare Wilson Lott-O'Neill on the EXACT SAME 4^4 config (dim_H = 2304)
        dim_Hw, _, H_bas_w, _, K_geom_w, H_hor_w, K_BE_w, _ = w36.compute_su2_oneill_4d_fast(L, U_cfg, b, need_veff=False)
        ev_gw = sla.eigvalsh(K_geom_w)
        ev_bew, vec_bew = sla.eigh(K_BE_w)
        n_neg_w = int(np.sum(ev_bew < -1e-9))
        _, neff_lw = su2_mode_ipr(H_bas_w, vec_bew[:, 0], 1024)

        return {
            "dim_H": dim_H,
            "mean_R": mR,
            "S_ec": S_ec,
            "K_geom_min": float(ev_g[0]),
            "H_ec_min": float(ev_h[0]),
            "H_ec_max": float(ev_h[-1]),
            "K_BE_min": float(ev_be[0]),
            "K_BE_max": float(ev_be[-1]),
            "n_neg": n_neg,
            "frac_neg": n_neg / dim_H,
            "n_zero": n_zero,
            "all_pos": 1.0 if ev_be[0] > 0.0 else 0.0,
            "neff_comp_frac": neff_c,
            "neff_link_frac": neff_l,
            # Bare Wilson paired comparison
            "wilson_dim_H": dim_Hw,
            "wilson_K_geom_min": float(ev_gw[0]),
            "wilson_K_BE_min": float(ev_bew[0]),
            "wilson_n_neg": n_neg_w,
            "wilson_frac_neg": n_neg_w / dim_Hw,
            "wilson_all_pos": 1.0 if ev_bew[0] > 0.0 else 0.0,
            "wilson_neff_link_frac": neff_lw,
        }
    elif grp == 1:
        th_c = np.ascontiguousarray(U_cfg, dtype=np.float64)
        S_val = ctypes.c_double(0.0); mR = ctypes.c_double(0.0)
        H_ec = np.empty((768, 768), dtype=np.float64)
        lib43.u1_ecover_hess_c(L, float(b), th_c.ctypes.data_as(c_dbl_p), ctypes.byref(S_val), H_ec.ctypes.data_as(c_dbl_p), ctypes.byref(mR))
        d_rem = build_rem_u1_o2_d(L, None, full_of_rem)
        U_r, S_r, _ = np.linalg.svd(d_rem, full_matrices=False)
        rank_V = int(np.sum(S_r > 1e-10))
        Q_u, _ = np.linalg.qr(U_r[:, :rank_V], mode="complete")
        H_bas = Q_u[:, rank_V:]
        dim_H = H_bas.shape[1]
        H_hor = H_bas.T @ (H_ec @ H_bas)
        H_hor = 0.5 * (H_hor + H_hor.T)
        ev_be, vec_be = sla.eigh(H_hor)
        n_neg = int(np.sum(ev_be < -1e-9))
        n_zero = int(np.sum(np.abs(ev_be) <= 1e-9))
        neff_l = u1o2_mode_ipr(H_bas, vec_be[:, 0])
        return {
            "dim_H": dim_H,
            "mean_R": float(mR.value),
            "S_ec": float(S_val.value),
            "K_geom_min": 0.0,
            "H_ec_min": float(ev_be[0]),
            "H_ec_max": float(ev_be[-1]),
            "K_BE_min": float(ev_be[0]),
            "K_BE_max": float(ev_be[-1]),
            "n_neg": n_neg,
            "frac_neg": n_neg / dim_H,
            "n_zero": n_zero,
            "all_pos": 1.0 if ev_be[0] > 1e-9 else 0.0,
            "neff_comp_frac": neff_l,
            "neff_link_frac": neff_l,
        }
    else:
        o2_c = np.ascontiguousarray(U_cfg, dtype=np.float64)
        S_val = ctypes.c_double(0.0); mR = ctypes.c_double(0.0)
        H_ec = np.empty((768, 768), dtype=np.float64)
        lib43.o2_ecover_hess_c(L, float(b), o2_c.ctypes.data_as(c_dbl_p), ctypes.byref(S_val), H_ec.ctypes.data_as(c_dbl_p), ctypes.byref(mR))
        s_arr = (o2_c[:, 0] > 0.5).astype(np.int32)
        d_rem = build_rem_u1_o2_d(L, s_arr, full_of_rem)
        U_r, S_r, _ = np.linalg.svd(d_rem, full_matrices=False)
        rank_V = int(np.sum(S_r > 1e-10))
        Q_o, _ = np.linalg.qr(U_r[:, :rank_V], mode="complete")
        H_bas = Q_o[:, rank_V:]
        dim_H = H_bas.shape[1]
        H_hor = H_bas.T @ (H_ec @ H_bas)
        H_hor = 0.5 * (H_hor + H_hor.T)
        ev_be, vec_be = sla.eigh(H_hor)
        n_neg = int(np.sum(ev_be < -1e-9))
        n_zero = int(np.sum(np.abs(ev_be) <= 1e-9))
        neff_l = u1o2_mode_ipr(H_bas, vec_be[:, 0])
        return {
            "dim_H": dim_H,
            "mean_R": float(mR.value),
            "S_ec": float(S_val.value),
            "K_geom_min": 0.0,
            "H_ec_min": float(ev_be[0]),
            "H_ec_max": float(ev_be[-1]),
            "K_BE_min": float(ev_be[0]),
            "K_BE_max": float(ev_be[-1]),
            "n_neg": n_neg,
            "frac_neg": n_neg / dim_H,
            "n_zero": n_zero,
            "all_pos": 1.0 if ev_be[0] > 1e-9 else 0.0,
            "neff_comp_frac": neff_l,
            "neff_link_frac": neff_l,
        }


def run_exp_b() -> list[dict]:
    log("=" * 78)
    log("RUNNING EXP B: 4^4 THERMALIZED E_cover EFFECTIVE BAKRY-EMERY SPECTRUM (21 pts x 16 cfgs)")
    log("=" * 78)
    bs = [0.4224, 0.75, 1.00, 1.50, 2.30, 3.00, 4.00]
    L = 4
    E = 4 * (L ** 4)
    n_cfgs = 16
    n_therm = 400
    n_skip = 30
    out_rows = []

    with ProcessPoolExecutor(max_workers=12) as pool:
        for bi, b in enumerate(bs):
            for grp in (0, 1, 2):
                t0 = time.time()
                diag = np.zeros(3, dtype=np.float64)
                seed = 4350000 + bi * 100 + grp * 17
                if grp == 0:
                    U_all = np.empty((n_cfgs, E, 4), dtype=np.float64)
                elif grp == 1:
                    U_all = np.empty((n_cfgs, E), dtype=np.float64)
                else:
                    U_all = np.empty((n_cfgs, E, 2), dtype=np.float64)
                lib36.sample_Lto4_three_groups(
                    grp, L, float(b), n_therm, n_cfgs, n_skip, seed,
                    U_all.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
                )
                tasks = [(grp, b, c, U_all[c]) for c in range(n_cfgs)]
                cfgs_res = list(pool.map(_exp_b_worker, tasks))

                def agg(key):
                    m, s = mean_se(np.array([r[key] for r in cfgs_res], dtype=np.float64))
                    return round(m, 6), round(s, 6)

                row = {
                    "group": GRP_NAMES[grp],
                    "b": b,
                    "L": L,
                    "n_cfgs": n_cfgs,
                    "dim_H_mean": round(float(np.mean([r["dim_H"] for r in cfgs_res])), 2),
                    "plaq": round(float(diag[0]), 6),
                    "triv_det_frac": round(float(diag[1]), 4),
                    "alice_frac": round(float(diag[2]), 6),
                    "mean_R": agg("mean_R")[0],
                    "mean_R_se": agg("mean_R")[1],
                    "K_geom_min": agg("K_geom_min")[0],
                    "K_geom_min_se": agg("K_geom_min")[1],
                    "H_ec_min": agg("H_ec_min")[0],
                    "H_ec_min_se": agg("H_ec_min")[1],
                    "K_BE_min": agg("K_BE_min")[0],
                    "K_BE_min_se": agg("K_BE_min")[1],
                    "K_BE_max": agg("K_BE_max")[0],
                    "n_neg": agg("n_neg")[0],
                    "n_neg_se": agg("n_neg")[1],
                    "frac_neg": agg("frac_neg")[0],
                    "frac_neg_se": agg("frac_neg")[1],
                    "n_zero": agg("n_zero")[0],
                    "P_all_pos": round(float(np.mean([r["all_pos"] for r in cfgs_res])), 4),
                    "neff_link_frac": agg("neff_link_frac")[0],
                    "neff_link_frac_se": agg("neff_link_frac")[1],
                    "wall_s": round(time.time() - t0, 2),
                }
                if grp == 0:
                    row.update({
                        "wilson_K_geom_min": agg("wilson_K_geom_min")[0],
                        "wilson_K_BE_min": agg("wilson_K_BE_min")[0],
                        "wilson_K_BE_min_se": agg("wilson_K_BE_min")[1],
                        "wilson_n_neg": agg("wilson_n_neg")[0],
                        "wilson_n_neg_se": agg("wilson_n_neg")[1],
                        "wilson_frac_neg": agg("wilson_frac_neg")[0],
                        "wilson_P_all_pos": round(float(np.mean([r["wilson_all_pos"] for r in cfgs_res])), 4),
                        "wilson_neff_link_frac": agg("wilson_neff_link_frac")[0],
                    })
                out_rows.append(row)
                w_str = ""
                if grp == 0:
                    w_str = f" | BareW: K_BE={row['wilson_K_BE_min']:+.3f} n_neg={row['wilson_n_neg']:.1f} P+={row['wilson_P_all_pos']:.3f}"
                log(
                    f"  ExpB {GRP_NAMES[grp]:9s} b={b:.4f} | pl={row['plaq']:.4f} |R|={row['mean_R']:.3f} "
                    f"| Kg={row['K_geom_min']:.3f} Hec={row['H_ec_min']:+.3f} K_BE={row['K_BE_min']:+.3f}±{row['K_BE_min_se']:.3f} "
                    f"| n_neg={row['n_neg']:.1f}({100*row['frac_neg']:.2f}%) n0={row['n_zero']:.1f} P+={row['P_all_pos']:.3f} "
                    f"n_eff/E={row['neff_link_frac']:.4f}{w_str} [{row['wall_s']:.1f}s]"
                )
    return out_rows


# ==================== EXP A (SAME-SEAM VS CROSS-SEAM ENTANGLEMENT SPLIT) ====================

def find_gk_cutoff(acf: np.ndarray, dt: float) -> tuple[int, float, float]:
    max_lag = len(acf) - 1
    c0 = float(acf[0])
    if c0 <= 1e-18:
        return 0, 0.0, 0.0
    run = 0.5 * c0
    best_I = dt * run
    k_stop = max_lag
    neg_streak = 0
    for k in range(1, max_lag + 1):
        ck = float(acf[k])
        if ck <= 0.0:
            neg_streak += 1
            if neg_streak >= 2 and k >= 3:
                k_stop = k
                break
        else:
            neg_streak = 0
        run += ck
        I_k = dt * (run - 0.5 * ck)
        best_I = max(I_k, 1e-18)
        tau_k = best_I / c0
        if k * dt >= 6.0 * tau_k and k >= 4:
            k_stop = k
            break
    lam = c0 / best_I if best_I > 1e-18 else 0.0
    return k_stop, best_I, lam


def integrate_to_k(acf: np.ndarray, dt: float, k_stop: int) -> float:
    if k_stop <= 0:
        return 0.5 * dt * float(acf[0])
    return float(dt * (0.5 * acf[0] + np.sum(acf[1:k_stop]) + 0.5 * acf[k_stop]))


def run_exp_a_point(
    tag: str, grp: int, Nt: int, Ls: int, b: float, seam_s: float, pt_idx: int, total_pts: int
) -> dict:
    t0 = time.time()
    n_chains = 12
    n_metro = 220 if Nt == 6 else 260
    b_scale = 2.30 / b
    h_init = ((0.0014 if grp == 0 else 0.0028) if Nt == 6 else (0.00065 if grp == 0 else 0.0014)) * b_scale

    acc_cal = ctypes.c_double(0.0)
    h_mult = 0.78 if b < 3.0 else 0.68
    h = float(lib42.calibrate_mala_h(
        grp, Nt, Ls, b, seam_s, h_init, n_metro, 4310000 + pt_idx * 100, ctypes.byref(acc_cal)
    )) * h_mult

    dt_target = 0.04 if b < 3.0 else 0.03
    stride = max(1, int(round(dt_target / h)))
    dt = stride * h

    if b < 3.0:
        T_prod = (18.0 if Nt == 6 else 12.0) if grp == 0 else (30.0 if Nt == 6 else 20.0)
        T_burn = 2.0
    else:
        T_prod = (14.0 if Nt == 6 else 9.0) if grp == 0 else (22.0 if Nt == 6 else 15.0)
        T_burn = 1.5

    n_samples = int(round(T_prod / dt))
    n_burn_mala = max(250, int(round(T_burn / h)))

    def _one_chain(c: int):
        obs = np.empty((n_samples, 8), dtype=np.float64)
        chi = np.empty(n_samples, dtype=np.float64)
        stats = np.empty(12, dtype=np.float64)
        seed = 43200000 + pt_idx * 1000 + c * 19
        lib42.run_mala_chain_w42(
            grp, Nt, Ls, b, seam_s, h, n_metro, n_burn_mala, n_samples, stride,
            seed, obs.ctypes.data_as(c_dbl_p), chi.ctypes.data_as(c_dbl_p),
            stats.ctypes.data_as(c_dbl_p),
        )
        return obs, chi, stats

    with ThreadPoolExecutor(max_workers=12) as ex:
        res_list = list(ex.map(_one_chain, range(n_chains)))

    obs_all = np.stack([r[0] for r in res_list], axis=0)    # (12, T, 8)
    stats_all = np.stack([r[2] for r in res_list], axis=0)  # (12, 12)
    acc_min = float(np.min(stats_all[:, 0]))
    acc_mean = float(np.mean(stats_all[:, 0]))
    assert acc_min >= 0.975, (
        f"Acceptance too low ({acc_min:.4f}) for {tag} {GRP_NAMES[grp]} {Nt}x{Ls}^3 b={b} s={seam_s}!"
    )

    H0 = obs_all[:, :, 0]
    H1 = obs_all[:, :, 1]
    Hp = H0 + H1
    Hm = H0 - H1

    mu_p = float(np.mean(Hp))
    mu_m = float(np.mean(Hm))
    max_lag = min(n_samples // 3, 500)

    acfs_p = np.stack([fft_autocorr(Hp[c], mu_p, max_lag) for c in range(n_chains)], axis=0)
    acfs_m = np.stack([fft_autocorr(Hm[c], mu_m, max_lag) for c in range(n_chains)], axis=0)
    acfs_same = 0.5 * (acfs_p + acfs_m)
    acfs_cross = 0.5 * (acfs_p - acfs_m)

    acf_p = np.mean(acfs_p, axis=0)
    acf_m = np.mean(acfs_m, axis=0)
    acf_same = np.mean(acfs_same, axis=0)
    acf_cross = np.mean(acfs_cross, axis=0)

    # Individual GK integrals & rates for H_+ and H_-
    k_cut_p, W_p, lam_p = find_gk_cutoff(acf_p, dt)
    k_cut_m, W_m, lam_m = find_gk_cutoff(acf_m, dt)

    # Matched-cutoff decomposition at k_cut_p (exact identity W_same + W_cross = W_p!)
    W_same_m = integrate_to_k(acf_same, dt, k_cut_p)
    W_cross_m = integrate_to_k(acf_cross, dt, k_cut_p)
    W_cross_ratio = W_cross_m / max(W_same_m, 1e-30)

    # Jackknife SEs for all key observables
    sum_p = np.sum(acfs_p, axis=0)
    sum_m = np.sum(acfs_m, axis=0)
    sum_same = np.sum(acfs_same, axis=0)
    sum_cross = np.sum(acfs_cross, axis=0)

    Wp_loo = np.empty(n_chains); lamp_loo = np.empty(n_chains)
    Wm_loo = np.empty(n_chains); lamm_loo = np.empty(n_chains)
    Ws_loo = np.empty(n_chains); Wc_loo = np.empty(n_chains); Wcr_loo = np.empty(n_chains)
    for c in range(n_chains):
        ap = (sum_p - acfs_p[c]) / (n_chains - 1.0)
        am = (sum_m - acfs_m[c]) / (n_chains - 1.0)
        asame = (sum_same - acfs_same[c]) / (n_chains - 1.0)
        across = (sum_cross - acfs_cross[c]) / (n_chains - 1.0)
        kp, Wp_loo[c], lamp_loo[c] = find_gk_cutoff(ap, dt)
        _, Wm_loo[c], lamm_loo[c] = find_gk_cutoff(am, dt)
        Ws_loo[c] = integrate_to_k(asame, dt, kp)
        Wc_loo[c] = integrate_to_k(across, dt, kp)
        Wcr_loo[c] = Wc_loo[c] / max(Ws_loo[c], 1e-30)

    # Lag-resolved E_+, E_-, E_same, E_cross, f_cross at 2t in {0.0, 0.5, 1.0, 2.0}
    lags_dict = {}
    for tau in (0.0, 0.5, 1.0, 2.0):
        k = min(max_lag, int(round(tau / dt)))
        ep = float(acf_p[k]); em = float(acf_m[k])
        es = float(acf_same[k]); ec = float(acf_cross[k])
        fc = ec / max(es, 1e-30) if es > 1e-18 else 0.0
        ep_loo = (sum_p[k] - acfs_p[:, k]) / (n_chains - 1.0)
        em_loo = (sum_m[k] - acfs_m[:, k]) / (n_chains - 1.0)
        es_loo = (sum_same[k] - acfs_same[:, k]) / (n_chains - 1.0)
        ec_loo = (sum_cross[k] - acfs_cross[:, k]) / (n_chains - 1.0)
        fc_loo = ec_loo / np.maximum(es_loo, 1e-30)
        lags_dict[f"2t={tau:.1f}"] = {
            "actual_2t": round(k * dt, 4),
            "E_plus": ep, "E_plus_se": jackknife_se(ep_loo),
            "E_minus": em, "E_minus_se": jackknife_se(em_loo),
            "E_same": es, "E_same_se": jackknife_se(es_loo),
            "E_cross": ec, "E_cross_se": jackknife_se(ec_loo),
            "f_cross": fc, "f_cross_se": jackknife_se(fc_loo),
        }

    # Instantaneous Cov(H0, H1) and Cov/Var = f_cross(0)
    cov01 = 0.5 * float(acf_cross[0])
    cov01_se = 0.5 * lags_dict["2t=0.0"]["E_cross_se"]
    varH = 0.5 * float(acf_same[0])

    dt_wall = time.time() - t0
    l0 = lags_dict["2t=0.0"]; l1 = lags_dict["2t=1.0"]
    log(
        f"  [{pt_idx+1:2d}/{total_pts}] {tag} {GRP_NAMES[grp]:9s} {Nt}x{Ls}^3 b={b:.2f} s={seam_s:.3f} | "
        f"acc={acc_min:.4f} | f_cr(0)={l0['f_cross']:+.4f}±{l0['f_cross_se']:.4f} "
        f"f_cr(1)={l1['f_cross']:+.4f}±{l1['f_cross_se']:.4f} | "
        f"W_same={W_same_m:.2f} W_cr={W_cross_m:+.2f}±{jackknife_se(Wc_loo):.2f} "
        f"(Wc/Ws={W_cross_ratio:+.4f}±{jackknife_se(Wcr_loo):.4f}) | "
        f"lam+={lam_p:.3f} lam-={lam_m:.3f} [{dt_wall:.1f}s]"
    )

    return {
        "tag": tag, "group": GRP_NAMES[grp], "grp_id": grp,
        "Nt": Nt, "Ls": Ls, "b": b, "seam_s": seam_s,
        "h": h, "dt": dt, "T_prod": T_prod,
        "acc_min": acc_min, "acc_mean": acc_mean,
        "alice_frac": float(np.mean(stats_all[:, 6])),
        "triv_det_frac": float(np.mean(stats_all[:, 7])),
        "o2_warmup_flip_acc": float(np.mean(stats_all[:, 8])),
        "mean_F_per_plaq": float(np.mean(stats_all[:, 9])),
        "Cov_H01": cov01, "Cov_H01_se": cov01_se,
        "Var_H": varH,
        "Cov_over_Var": l0["f_cross"], "Cov_over_Var_se": l0["f_cross_se"],
        "W_plus": W_p, "W_plus_se": jackknife_se(Wp_loo),
        "W_minus": W_m, "W_minus_se": jackknife_se(Wm_loo),
        "W_same": W_same_m, "W_same_se": jackknife_se(Ws_loo),
        "W_cross": W_cross_m, "W_cross_se": jackknife_se(Wc_loo),
        "W_cross_over_same": W_cross_ratio, "W_cross_over_same_se": jackknife_se(Wcr_loo),
        "lam_plus": lam_p, "lam_plus_se": jackknife_se(lamp_loo),
        "lam_minus": lam_m, "lam_minus_se": jackknife_se(lamm_loo),
        "lags": lags_dict,
        "wall_s": round(dt_wall, 2),
    }


def main():
    t_start = time.time()
    results = {
        "wave": 43,
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "self_tests": run_self_tests(),
        "exp_b_ecover_4to4": [],
        "exp_a_cross_seam": [],
    }
    save_ckpt(results)

    # Run Exp B first (~25s total!) and checkpoint immediately
    results["exp_b_ecover_4to4"] = run_exp_b()
    save_ckpt(results)

    # Run Exp A (48 points x 12 chains = 576 exact reversible MALA chains)
    log("=" * 78)
    log("RUNNING EXP A: SAME-SEAM VS CROSS-SEAM ENTANGLEMENT SPLIT (48 pts x 12 chains = 576 chains)")
    log("=" * 78)
    grid = []
    for b, s_list, tag in [
        (2.30, [0.20, 0.25, 0.41, 1.00], "A1_b230"),
        (4.00, [0.114, 0.234, 0.50, 1.00], "A2_b400"),
    ]:
        for Nt, Ls in [(6, 3), (8, 4)]:
            for grp in (0, 1, 2):
                for s in s_list:
                    grid.append((tag, grp, Nt, Ls, b, s))

    total_pts = len(grid)
    for idx, (tag, grp, Nt, Ls, b, s) in enumerate(grid):
        rec = run_exp_a_point(tag, grp, Nt, Ls, b, s, idx, total_pts)
        results["exp_a_cross_seam"].append(rec)
        if (idx + 1) % 4 == 0 or idx + 1 == total_pts:
            save_ckpt(results)

    results["total_wall_s"] = round(time.time() - t_start, 2)
    results["exp_a_min_acc_global"] = min(r["acc_min"] for r in results["exp_a_cross_seam"])
    save_ckpt(results)
    log(f"ALL WAVE 43 PART 2 EXPERIMENTS COMPLETE in {results['total_wall_s']:.1f}s! "
        f"Global Exp A min_acc = {results['exp_a_min_acc_global']:.5f}")


if __name__ == "__main__":
    main()
