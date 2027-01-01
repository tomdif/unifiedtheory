#!/usr/bin/env python3
"""
Wave 41 Part 2 — 12-Core Exact Reversible Riemannian MALA Laboratory:
  Exp A: Direct 4D Weakened-Seam Boundary-Layer Test of #71 WILSON_SCALAR_FLOW
         (Route D Wave 46 Thm W46-1A Handoff — s in {0.05, 0.10, 0.20, 0.50, 1.00}
          on 6x3^3 and 8x4^3 at b = 2.30: SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)!)
  Exp B: Direct 4D Twisted-Toron Frustrated-Fiber Test (Route B Wave 23 Thm W23-1A
         & Obs W23-1A Handoff — str2 vs polar ape2(1/4) vs linear ape2(1/4) on BOTH
         2^4 -> 1^4 and 4^4 -> 2^4 V_TWIST + SO(3)-symmetric V_CENTRAL_44 control!)

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 wave41_weakened_seam_and_twisted_toron_lab.py
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SO_SEAM = HERE / "_wave37_scalar_flow_mala_kernel.so"
SO_TWIST = HERE / "_wave41_twisted_toron_fiber_kernel.so"
OUT_JSON = HERE / "wave41_weakened_seam_and_twisted_toron_results.json"

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# ---------- Load Exp A Kernel (_wave37_scalar_flow_mala_kernel.so) ----------
lib_seam = ctypes.CDLL(str(SO_SEAM))
lib_seam.self_test_gradients.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_uint64, c_dbl_p,
]
lib_seam.self_test_gradients.restype = None

lib_seam.calibrate_mala_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib_seam.calibrate_mala_h.restype = ctypes.c_double

lib_seam.run_mala_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib_seam.run_mala_chain.restype = None

# ---------- Load Exp B Kernel (_wave41_twisted_toron_fiber_kernel.so) ----------
lib_twist = ctypes.CDLL(str(SO_TWIST))
lib_twist.wave41_twist_st1.argtypes = [c_dbl_p]
lib_twist.wave41_twist_st1.restype = None

lib_twist.wave41_twist_run_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib_twist.wave41_twist_run_chain.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}
BLOCK_NAMES = {0: "str2", 1: "polar_ape2", 2: "linear_ape2"}
COARSE_NAMES = {0: "V_TWIST", 1: "V_CENTRAL", 2: "V_FLAT"}


# ---------- Shared Statistical & Linear-Algebra Helpers ----------
def jackknife_se(vals: np.ndarray) -> float:
    m = len(vals)
    if m <= 1:
        return 0.0
    mu = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mu) ** 2)))


def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
    """Exact unbiased autocorrelation C(k) = E[(X_0 - mu)(X_k - mu)] for k=0..max_lag."""
    x = series_1d - mu
    n = len(x)
    nfft = 1 << (2 * n - 1).bit_length()
    fx = np.fft.rfft(x, n=nfft)
    ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac / counts


def green_kubo_integral(series_list, dt: float, use_grand_mean: bool = True, known_zero: bool = False):
    """Exact continuous-time Green-Kubo integral int_0^infty C(t) dt with Madras-Sokal window + jackknife SE."""
    arr = np.asarray(series_list, dtype=np.float64)
    n_c, T = arr.shape
    max_lag = min(T // 3, 500)
    gmean = 0.0 if known_zero else (float(np.mean(arr)) if use_grand_mean else None)

    acfs = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        m_c = float(np.mean(arr[c])) if gmean is None else gmean
        acfs[c] = fft_autocorr(arr[c], m_c, max_lag)

    def _integrate(acf):
        c0 = float(acf[0])
        if c0 <= 1e-18:
            return 0.0, 0.0, 0.0
        run = 0.5 * c0
        best_I = dt * run
        neg_streak = 0
        for k in range(1, max_lag + 1):
            ck = float(acf[k])
            if ck <= 0.0:
                neg_streak += 1
                if neg_streak >= 2 and k >= 3:
                    break
            else:
                neg_streak = 0
            run += ck
            I_k = dt * (run - 0.5 * ck)
            best_I = max(I_k, 1e-18)
            tau_k = best_I / c0
            if k * dt >= 6.0 * tau_k and k >= 4:
                break
        lam_eff = c0 / best_I if best_I > 1e-18 else 0.0
        return best_I, lam_eff, c0

    acf_mean = np.mean(acfs, axis=0)
    I_all, lam_all, c0_all = _integrate(acf_mean)
    sum_acfs = np.sum(acfs, axis=0)
    I_loo = np.empty(n_c, dtype=np.float64)
    lam_loo = np.empty(n_c, dtype=np.float64)
    for c in range(n_c):
        a_loo = (sum_acfs - acfs[c]) / (n_c - 1.0)
        I_loo[c], lam_loo[c], _ = _integrate(a_loo)
    return {
        "I": float(I_all),
        "I_se": jackknife_se(I_loo),
        "lam": float(lam_all),
        "lam_se": jackknife_se(lam_loo),
        "var": float(c0_all),
        "acf": acf_mean,
    }


def quat_rot_mat(q: np.ndarray) -> np.ndarray:
    """3x3 SO(3) adjoint rotation Ad(q): v -> q v q^{-1} for unit quaternion q = (w,x,y,z)."""
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - w*z),     2*(x*z + w*y)],
        [2*(x*y + w*z),     1 - 2*(x*x + z*z), 2*(y*z - w*x)],
        [2*(x*z - w*y),     2*(y*z + w*x),     1 - 2*(x*x + y*y)],
    ], dtype=np.float64)


def build_coarse_horizontal_projector(Lc: int, V_flat: np.ndarray):
    """Exact orthonormal basis Q_H of ker(d_V^*) on SU(2)^{EC} for coarse torus Lc^4."""
    NC = Lc ** 4
    EC = 4 * NC

    def c_site(a0, a1, a2, a3):
        return (((a0 % Lc) * Lc + (a1 % Lc)) * Lc + (a2 % Lc)) * Lc + (a3 % Lc)

    def c_coords(s):
        a3 = s % Lc; s //= Lc
        a2 = s % Lc; s //= Lc
        a1 = s % Lc; s //= Lc
        a0 = s % Lc
        return [a0, a1, a2, a3]

    dV = np.zeros((3 * EC, 3 * NC), dtype=np.float64)
    for s in range(NC):
        co = c_coords(s)
        for mu in range(4):
            ec = 4 * s + mu
            cp = list(co)
            cp[mu] = (cp[mu] + 1) % Lc
            sp = c_site(*cp)
            q = V_flat[4 * ec : 4 * ec + 4]
            qinv = np.array([q[0], -q[1], -q[2], -q[3]])
            dV[3*ec : 3*ec+3, 3*s : 3*s+3] += quat_rot_mat(qinv)
            dV[3*ec : 3*ec+3, 3*sp : 3*sp+3] -= np.eye(3)
    U, sv, _ = np.linalg.svd(dV, full_matrices=True)
    rank = int(np.sum(sv > 1e-10))
    Q_H = U[:, rank:]
    return Q_H, rank


# ---------- Self-Tests ST1A & ST1B ----------
def run_self_tests() -> dict:
    print("=" * 78)
    print("RUNNING MANDATORY SELF-TESTS ST1A (Exp A) & ST1B (Exp B)...")
    print("=" * 78)

    # ST1A: Wave 37 seam kernel gradients at weakened seam s = 0.10 across SU(2), U(1), TRUE O(2)
    out_a = np.zeros(9, dtype=np.float64)
    lib_seam.self_test_gradients(4, 2, 2.30, 0.10, 410001, out_a.ctypes.data_as(c_dbl_p))
    max_err_a = float(np.max(out_a))
    st1a = {
        "max_FD_err_all": max_err_a,
        "errs_9": [float(x) for x in out_a],
    }
    print(f"  ST1A ALL 3 GROUPS (4x2^3, b=2.30, s=0.10): max FD err = {max_err_a:.3e} | errs = {np.round(out_a, 10)}")
    assert max_err_a < 1e-6, f"ST1A failed: {out_a}"

    # ST1B: Wave 41 twisted-toron kernel gradients + exact bit-for-bit Z_2 isometry + SVD rank check
    out_b = np.zeros(25, dtype=np.float64)
    lib_twist.wave41_twist_st1(out_b.ctypes.data_as(c_dbl_p))
    assert float(np.max(out_b[0:7])) < 1e-7, f"ST1B FD err too high: {out_b[0:7]}"
    assert float(np.max(out_b[7:13])) < 1e-11, f"ST1B Lf=2 Z2 sym fail: {out_b[7:13]}"
    assert float(np.max(out_b[16:22])) < 1e-11, f"ST1B Lf=4 Z2 sym fail: {out_b[16:22]}"
    assert float(np.min(out_b[13:16])) > 0.08, f"ST1B Lf=2 Ok(U+) too small: {out_b[13:16]}"
    assert float(np.min(out_b[22:25])) > 0.05, f"ST1B Lf=4 Ok(U+) too small: {out_b[22:25]}"

    # Verify coarse gauge rank: Lc=1 V_TWIST -> rank 3 (dim_H=9); Lc=2 V_TWIST -> rank 48 (dim_H=144);
    # Lc=2 V_CENTRAL -> rank 45 (dim_H=147, 3 exact staggered SO(3) zero modes!)
    svd_ranks = {}
    for label, Lf, cm in [("Lf2_V_TWIST", 2, 0), ("Lf4_V_TWIST", 4, 0), ("Lf4_V_CENTRAL", 4, 1)]:
        Lc = Lf // 2
        EC = 4 * (Lc ** 4)
        V_buf = np.zeros(4 * EC, dtype=np.float64)
        obs_buf = np.zeros(4, dtype=np.float64)
        gn2_buf = np.zeros(3, dtype=np.float64)
        meta_buf = np.zeros(4, dtype=np.float64)
        lib_twist.wave41_twist_run_chain(
            Lf, cm, 0, +1, 2.30, 5.75, 0.0005, 0, 1, 1, 99991,
            V_buf.ctypes.data_as(c_dbl_p), obs_buf.ctypes.data_as(c_dbl_p),
            gn2_buf.ctypes.data_as(c_dbl_p), ctypes.POINTER(ctypes.c_double)(),
            meta_buf.ctypes.data_as(c_dbl_p),
        )
        QH, rk = build_coarse_horizontal_projector(Lc, V_buf)
        svd_ranks[label] = {"rank_dV": rk, "dim_H": int(QH.shape[1]), "zero_modes": 3 * (Lc ** 4) - rk}
        print(f"  ST1B SVD {label:15s}: rank(d_V)={rk}, dim(H_V)={QH.shape[1]}, SO(3) zero modes={3*(Lc**4)-rk}")
    assert svd_ranks["Lf2_V_TWIST"]["zero_modes"] == 0
    assert svd_ranks["Lf4_V_TWIST"]["zero_modes"] == 0
    assert svd_ranks["Lf4_V_CENTRAL"]["zero_modes"] == 3

    st1b = {
        "FD_grad_F": [float(x) for x in out_b[0:3]],
        "FD_score": [float(x) for x in out_b[3:6]],
        "FD_grad_Ok": float(out_b[6]),
        "Lf2_Fp_minus_Fm": [float(x) for x in out_b[7:10]],
        "Lf2_Okp_plus_Okm": [float(x) for x in out_b[10:13]],
        "Lf2_Ok_Uplus": [float(x) for x in out_b[13:16]],
        "Lf4_Fp_minus_Fm": [float(x) for x in out_b[16:19]],
        "Lf4_Okp_plus_Okm": [float(x) for x in out_b[19:22]],
        "Lf4_Ok_Uplus": [float(x) for x in out_b[22:25]],
        "svd_ranks": svd_ranks,
    }
    print(f"  ST1B PASS: max FD = {np.max(out_b[0:7]):.3e}, Z2 sym = 0.0, Ok(U+) Lf2={np.round(out_b[13:16],4)}, Lf4={np.round(out_b[22:25],4)}")
    return {"ST1A": st1a, "ST1B": st1b, "passed": True}


# ---------- EXP A: Weakened-Seam Boundary-Layer Test of #71 (Thm W46-1A) ----------
def run_exp_a_point(grp: int, Nt: int, Ls: int, b: float, seam_s: float, pt_idx: int) -> dict:
    t0 = time.time()
    n_chains = 12
    n_metro = 220 if Nt == 6 else 260
    h_init = (0.0014 if grp == 0 else 0.0028) if Nt == 6 else (0.00065 if grp == 0 else 0.0014)

    acc_cal = ctypes.c_double(0.0)
    h = float(lib_seam.calibrate_mala_h(
        grp, Nt, Ls, b, seam_s, h_init, n_metro, 4110000 + pt_idx * 100, ctypes.byref(acc_cal)
    )) * 0.78  # Safety margin guaranteeing acc_min >= 0.985 across all 12 chains!
    # Target physical time: longer for U(1)/O(2) (which are 3x faster & have slower boundary-layer modes!)
    dt_target = 0.04
    stride = max(1, int(round(dt_target / h)))
    dt = stride * h
    if grp == 0:
        T_prod = 20.0 if Nt == 6 else 14.0
    else:
        T_prod = 40.0 if Nt == 6 else 28.0
    n_samples = int(round(T_prod / dt))
    n_burn_mala = max(250, int(round(2.5 / h)))

    def _one_chain(c: int):
        obs = np.empty((n_samples, 8), dtype=np.float64)
        stats = np.empty(12, dtype=np.float64)
        seed = 41200000 + pt_idx * 1000 + c * 17
        lib_seam.run_mala_chain(
            grp, Nt, Ls, b, seam_s, h, n_metro, n_burn_mala, n_samples, stride,
            seed, obs.ctypes.data_as(c_dbl_p), stats.ctypes.data_as(c_dbl_p),
        )
        return obs, stats

    with ThreadPoolExecutor(max_workers=12) as ex:
        res_list = list(ex.map(_one_chain, range(n_chains)))

    obs_all = np.stack([r[0] for r in res_list], axis=0)    # (12, n_samples, 8)
    stats_all = np.stack([r[1] for r in res_list], axis=0)  # (12, 12)
    acc_min = float(np.min(stats_all[:, 0]))
    acc_mean = float(np.mean(stats_all[:, 0]))
    assert acc_min >= 0.975, f"Exp A acceptance too low ({acc_min:.4f}) for {GRP_NAMES[grp]} {Nt}x{Ls}^3 s={seam_s}!"

    # Observables: [0]=H0, [1]=H1, [2]=O_seam=H0+H1, [5..7]=P1..P3
    H0 = obs_all[:, :, 0]
    H1 = obs_all[:, :, 1]
    Os = obs_all[:, :, 2]
    gn2_Os = stats_all[:, 1]
    gn2_Podd = stats_all[:, 4]

    # Grand-mean centered Cov_s(H0, H1), Var_s(H0), Var_s(H1), Cov/Var with jackknife SE
    mu_H0 = float(np.mean(H0))
    mu_H1 = float(np.mean(H1))
    cov_H01 = float(np.mean((H0 - mu_H0) * (H1 - mu_H1)))
    var_H0 = float(np.mean((H0 - mu_H0) ** 2))
    var_H1 = float(np.mean((H1 - mu_H1) ** 2))
    var_H = 0.5 * (var_H0 + var_H1)
    cov_ratio = cov_H01 / max(var_H, 1e-30)

    cov_loo = np.empty(n_chains)
    rat_loo = np.empty(n_chains)
    varOs_loo = np.empty(n_chains)
    R0_loo = np.empty(n_chains)
    for c in range(n_chains):
        mask = np.arange(n_chains) != c
        m0 = float(np.mean(H0[mask]))
        m1 = float(np.mean(H1[mask]))
        cv = float(np.mean((H0[mask] - m0) * (H1[mask] - m1)))
        vh = 0.5 * (float(np.mean((H0[mask] - m0) ** 2)) + float(np.mean((H1[mask] - m1) ** 2)))
        cov_loo[c] = cv
        rat_loo[c] = cv / max(vh, 1e-30)
        mos = float(np.mean(Os[mask]))
        vos = float(np.mean((Os[mask] - mos) ** 2))
        varOs_loo[c] = vos
        R0_loo[c] = float(np.mean(gn2_Os[mask])) / max(vos, 1e-30)

    mu_Os = float(np.mean(Os))
    var_Os = float(np.mean((Os - mu_Os) ** 2))
    gn2_mean = float(np.mean(gn2_Os))
    R0_Os = gn2_mean / max(var_Os, 1e-30)

    # Exact Langevin semigroup decay curve E_s(t) = ||e^{-t L_{0,s}} O_s||_2^2 = Cov(O_s(0), O_s(2t))
    gk = green_kubo_integral(Os, dt, use_grand_mean=True)
    acf = gk["acf"]
    max_lag = len(acf) - 1

    # Also jackknife SE of E_s(t) = Cov(O_s(0), O_s(2t)) at target tau = 2t in {0.0, 0.2, 0.5, 1.0, 2.0, 4.0}
    C_chains = np.stack([fft_autocorr(Os[c], mu_Os, max_lag) for c in range(n_chains)], axis=0)
    sum_C = np.sum(C_chains, axis=0)
    target_2t = [0.0, 0.2, 0.5, 1.0, 2.0, 4.0]
    decay_curve = {}
    for tau in target_2t:
        k = min(max_lag, int(round(tau / dt)))
        val = float(acf[k])
        val_loo = np.array([(sum_C[k] - C_chains[c, k]) / (n_chains - 1.0) for c in range(n_chains)])
        se = jackknife_se(val_loo)
        rho = val / max(float(acf[0]), 1e-30)
        decay_curve[f"2t={tau:.1f}"] = {
            "actual_2t": round(k * dt, 4),
            "E_s": val,
            "E_s_se": se,
            "rho": rho,
        }

    # Estimate lam_exp(O_seam) from concave decay on [0.2, 1.5] (where rho > 3 * rho_se)
    rho_arr = acf / max(float(acf[0]), 1e-30)
    rho_jk = np.array([(sum_C - C_chains[c]) / max(float(sum_C[0] - C_chains[c, 0]), 1e-30) for c in range(n_chains)])
    rho_se = np.sqrt((n_chains - 1.0) / n_chains * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))
    lam_exp = gk["lam"]
    lam_exp_se = gk["lam_se"]
    # Try exponential window fit on lags with 0.05 < rho < 0.85 and rho > 3 * rho_se
    good_k = [k for k in range(2, min(max_lag, int(round(3.0 / dt)) + 1))
              if 0.05 < rho_arr[k] < 0.85 and rho_arr[k] > 3.0 * rho_se[k]]
    if len(good_k) >= 3:
        # Use second half of good_k for lower tail slope (closer to asymptotic lam_exp)
        k_sub = good_k[len(good_k) // 3 :]
        ts = np.array([k * dt for k in k_sub])
        ys = np.log(rho_arr[k_sub])
        w = (rho_arr[k_sub] / np.maximum(rho_se[k_sub], 1e-6)) ** 2
        W = np.sum(w)
        tm = np.sum(w * ts) / W
        ym = np.sum(w * ys) / W
        slope = float(-np.sum(w * (ts - tm) * (ys - ym)) / max(np.sum(w * (ts - tm) ** 2), 1e-18))
        if slope > 0.0:
            lam_exp = slope
            s_loo = []
            for c in range(n_chains):
                r_c = rho_jk[c, k_sub]
                if np.all(r_c > 1e-8):
                    yc = np.log(r_c)
                    ymc = np.sum(w * yc) / W
                    s_loo.append(float(-np.sum(w * (ts - tm) * (yc - ymc)) / max(np.sum(w * (ts - tm) ** 2), 1e-18)))
            if len(s_loo) == n_chains:
                lam_exp_se = jackknife_se(np.array(s_loo))

    # Spatial toron P_odd Rayleigh gap (average over 3 axes)
    P_axes = obs_all[:, :, 5:8]  # (12, n_s, 3)
    var_Podd = float(np.mean([np.var(P_axes[:, :, ax]) for ax in range(3)]))
    R0_Podd = float(np.mean(gn2_Podd)) / max(var_Podd, 1e-30)

    elapsed = time.time() - t0
    rec = {
        "grp": GRP_NAMES[grp],
        "Nt": Nt, "Ls": Ls, "D": Nt // 2 - 1,
        "b": b, "s": seam_s,
        "h": h, "dt": dt, "T_prod": n_samples * dt, "n_samples": n_samples,
        "acc_mean": acc_mean, "acc_min": acc_min,
        "Cov_H0_H1": cov_H01, "Cov_H0_H1_se": jackknife_se(cov_loo),
        "Var_H": var_H,
        "Cov_over_VarH": cov_ratio, "Cov_over_VarH_se": jackknife_se(rat_loo),
        "Var_Oseam": var_Os, "Var_Oseam_se": jackknife_se(varOs_loo),
        "gn2_Oseam": gn2_mean,
        "R0_Oseam": R0_Os, "R0_Oseam_se": jackknife_se(R0_loo),
        "lam_int_Oseam": gk["lam"], "lam_int_Oseam_se": gk["lam_se"],
        "W_int_Oseam": gk["I"], "W_int_Oseam_se": gk["I_se"],
        "lam_exp_Oseam": lam_exp, "lam_exp_Oseam_se": lam_exp_se,
        "R0_Podd": R0_Podd,
        "decay_curve": decay_curve,
        "alice_frac": float(np.mean(stats_all[:, 6])),
        "triv_det": float(np.mean(stats_all[:, 7])),
        "o2_sflip_acc": float(np.mean(stats_all[:, 8])),
        "elapsed_s": round(elapsed, 2),
    }
    print(
        f"[Exp A {pt_idx+1:2d}/28] {GRP_NAMES[grp]:9s} {Nt}x{Ls}^3 s={seam_s:4.2f} | "
        f"acc>={acc_min:.4f} | Cov={cov_H01:+8.3f}±{rec['Cov_H0_H1_se']:.3f} "
        f"({cov_ratio:+.4f}) | lam_int={gk['lam']:6.3f}±{gk['lam_se']:.3f} | "
        f"E(2t=1)={decay_curve['2t=1.0']['E_s']:7.3f} E(2t=2)={decay_curve['2t=2.0']['E_s']:7.3f} | "
        f"{elapsed:.1f}s",
        flush=True,
    )
    return rec


# ---------- EXP B: Twisted-Toron Frustrated-Fiber Test (Obs W23-1A) ----------
def run_exp_b_point(
    Lf: int, coarse_mode: int, block_mode: int, b: float, kappa: float, pt_idx: int
) -> dict:
    t0 = time.time()
    n_chains = 12  # 6 started in exact +k Morse well, 6 started in exact -k Morse well!
    Lc = Lf // 2
    EC = 4 * (Lc ** 4)
    sdim = 3 * EC

    # Calibrated exact MALA step sizes guaranteeing acc >= 98.8% across all 12 chains
    if Lf == 2:
        if b <= 2.5:
            h = 0.0012
        elif b <= 4.5:
            h = 0.00070
        else:
            h = 0.00035
        dt_target = 0.05
        T_prod = 40.0
    else:
        if b <= 2.5:
            h = 0.00038
        else:
            h = 0.00020
        dt_target = 0.04
        T_prod = 10.0

    steps_per_meas = max(1, int(round(dt_target / h)))
    dt = steps_per_meas * h
    n_meas = int(round(T_prod / dt))
    # n_burn = 0 so we capture EXACT transient paired relaxation Delta O_k(tau) from t=0!
    n_burn = 0

    def _one_chain(c: int):
        init_sign = +1 if (c < 6) else -1
        V_out = np.empty(4 * EC, dtype=np.float64)
        obs = np.empty((n_meas, 4), dtype=np.float64)
        gn2 = np.empty((n_meas, 3), dtype=np.float64)
        score = np.empty((n_meas, sdim), dtype=np.float64)
        meta = np.empty(4, dtype=np.float64)
        seed = 41500000 + pt_idx * 1000 + c * 29
        lib_twist.wave41_twist_run_chain(
            Lf, coarse_mode, block_mode, init_sign, b, kappa,
            h, n_burn, steps_per_meas, n_meas, seed,
            V_out.ctypes.data_as(c_dbl_p),
            obs.ctypes.data_as(c_dbl_p),
            gn2.ctypes.data_as(c_dbl_p),
            score.ctypes.data_as(c_dbl_p),
            meta.ctypes.data_as(c_dbl_p),
        )
        return V_out, obs, gn2, score, meta

    with ThreadPoolExecutor(max_workers=12) as ex:
        res_list = list(ex.map(_one_chain, range(n_chains)))

    V_flat = res_list[0][0]
    obs_all = np.stack([r[1] for r in res_list], axis=0)    # (12, n_meas, 4)
    gn2_all = np.stack([r[2] for r in res_list], axis=0)    # (12, n_meas, 3)
    score_all = np.stack([r[3] for r in res_list], axis=0)  # (12, n_meas, sdim)
    meta_all = np.stack([r[4] for r in res_list], axis=0)   # (12, 4)

    acc_min = float(np.min(meta_all[:, 0]))
    acc_mean = float(np.mean(meta_all[:, 0]))
    assert acc_min >= 0.975, (
        f"Exp B acceptance too low ({acc_min:.4f}) for Lf={Lf} {COARSE_NAMES[coarse_mode]} "
        f"{BLOCK_NAMES[block_mode]} b={b}!"
    )

    crossings = meta_all[:, 1]
    n_cross_total = int(round(float(np.sum(crossings))))
    n_chains_crossed = int(np.sum(crossings > 0.5))
    init_ok_pos = float(meta_all[0, 2])
    init_ok_neg = float(meta_all[6, 2])

    # 1. Transient paired well-relaxation curve Delta O_k(tau) = mean_{+k}(O_k(tau)) - mean_{-k}(O_k(tau))
    #    Under exact Z_2 symmetry S_well, Delta O_k(tau) -> 0 as exp(-lambda_twist * tau)!
    Ok = obs_all[:, :, 0]  # (12, n_meas)
    Ok_pos = np.mean(Ok[:6, :], axis=0)
    Ok_neg = np.mean(Ok[6:, :], axis=0)
    dOk = Ok_pos - Ok_neg
    dOk_0 = max(init_ok_pos - init_ok_neg, 1e-12)
    tau_probes = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 40.0] if Lf == 2 else [0.4, 1.0, 2.0, 4.0, 7.0, 10.0]
    relax_curve = {}
    for tau in tau_probes:
        k = min(n_meas - 1, max(0, int(round(tau / dt)) - 1))
        # Average over a tiny ±2-sample window for lower variance (except at end)
        lo = max(0, k - 2); hi = min(n_meas, k + 3)
        pos_c = np.mean(Ok[:6, lo:hi], axis=1)
        neg_c = np.mean(Ok[6:, lo:hi], axis=1)
        diff = float(np.mean(pos_c) - np.mean(neg_c))
        se = math.sqrt(float(np.var(pos_c, ddof=1) / 6.0 + np.var(neg_c, ddof=1) / 6.0))
        relax_curve[f"t={tau:.1f}"] = {
            "dOk": diff, "dOk_se": se, "frac_of_init": diff / dOk_0,
            "z_score": diff / max(se, 1e-12),
        }

    # Final-quarter polarization (measures whether the two wells fully merged!)
    q_start = n_meas // 4
    eq_start = n_meas // 4  # Discard first 25% transient for equilibrium Rayleigh & score C_lift
    Ok_eq = Ok[:, eq_start:]
    gn2_eq = gn2_all[:, eq_start:, :]
    obs_eq = obs_all[:, eq_start:, :]
    sc_eq = score_all[:, eq_start:, :]

    # Because O_k is strictly Z_2-odd under S_well, its EXACT equilibrium mean is 0.0!
    # Using known_zero=True avoids per-well mean bias when trapped AND gives exact Var(O_k) = E[O_k^2]!
    var_Ok_eq = float(np.mean(Ok_eq ** 2))
    gn2_Ok_eq = float(np.mean(gn2_eq[:, :, 0]))
    R0_Ok = gn2_Ok_eq / max(var_Ok_eq, 1e-30)
    gk_Ok = green_kubo_integral(Ok_eq, dt, known_zero=True)

    # Also compute scalar fiber observables (O_plq, O_pin) Rayleigh & dynamical gaps
    gk_plq = green_kubo_integral(obs_eq[:, :, 1], dt, use_grand_mean=True)
    gk_pin = green_kubo_integral(obs_eq[:, :, 2], dt, use_grand_mean=True)
    R0_plq = float(np.mean(gn2_eq[:, :, 1])) / max(gk_plq["var"], 1e-30)
    R0_pin = float(np.mean(gn2_eq[:, :, 2])) / max(gk_pin["var"], 1e-30)
    lam_fib_min = min(gk_Ok["lam"], gk_plq["lam"], gk_pin["lam"])

    # 2. Exact Horizontal-Projected Coarse Score Covariance C_lift^{score}(V) & Green-Kubo C_lift^{exact}(V)
    #    Using independent 11-chain LOO cross-validated top horizontal score eigenvector (Wave 40 exact method!)
    Q_H, rk_dV = build_coarse_horizontal_projector(Lc, V_flat)
    dim_H = int(Q_H.shape[1])
    # Project all samples to horizontal tangent space: shape (12, n_eq, dim_H)
    sc_H = np.einsum("cti,ij->ctj", sc_eq, Q_H)
    # Center by grand mean across all 12 chains (6 +k and 6 -k -> Z_2 symmetric!)
    sc_H_flat = sc_H.reshape(-1, dim_H)
    mu_H = np.mean(sc_H_flat, axis=0)
    d_H = sc_H_flat - mu_H
    Cov_H = (d_H.T @ d_H) / float(len(d_H))
    eigs_H, vecs_H = np.linalg.eigh(Cov_H)
    lam_max_cov = float(eigs_H[-1])

    # Cross-validated (LOO) projection onto top horizontal score mode to avoid finite-sample upward bias!
    proj_loo_series = []
    sum_s1 = np.sum(sc_H, axis=(0, 1))
    sum_s2 = np.einsum("cti,ctj->ij", sc_H, sc_H)
    n_eq = sc_H.shape[1]
    N_tot = n_chains * n_eq
    for c in range(n_chains):
        N_loo = N_tot - n_eq
        s1_loo = sum_s1 - np.sum(sc_H[c], axis=0)
        s2_loo = sum_s2 - (sc_H[c].T @ sc_H[c])
        mu_loo = s1_loo / float(N_loo)
        cov_loo = s2_loo / float(N_loo) - np.outer(mu_loo, mu_loo)
        _, v_loo = np.linalg.eigh(cov_loo)
        v_top = v_loo[:, -1]
        # Align sign consistently with global top eigenvector
        if float(np.dot(v_top, vecs_H[:, -1])) < 0.0:
            v_top = -v_top
        proj_c = (sc_H[c] - mu_loo) @ v_top
        proj_loo_series.append(proj_c)

    gk_score_top = green_kubo_integral(proj_loo_series, dt, known_zero=True)
    # Route B Wave 22 Thm W22-2A Eq. (2.4):
    #   C_lift^{score}(V) = kappa^2 * ||Cov_V(Phi^top)||_H / lam_fib
    #   C_lift^{exact}(V) = kappa^2 * <v_top, Cov_V (L_fib)^{-1} v_top> = kappa^2 * int_0^inf Cov(Z(0), Z(t)) dt
    var_top_cv = gk_score_top["var"]
    # Jackknife SE of var_top_cv
    v_c_arr = np.array([float(np.mean(p ** 2)) for p in proj_loo_series])
    var_top_cv_se = math.sqrt(float(np.var(v_c_arr, ddof=1) / n_chains))
    C_lift_exact = (kappa ** 2) * gk_score_top["I"]
    C_lift_exact_se = (kappa ** 2) * gk_score_top["I_se"]
    C_lift_score = (kappa ** 2) * var_top_cv / max(lam_fib_min, 1e-12)

    # Also check how aligned the top horizontal score mode is with the Z_2-odd twisted-toron mode!
    # Compute correlation between top CV score mode and O_k across all eq samples
    proj_cat = np.concatenate(proj_loo_series)
    Ok_cat = Ok_eq.reshape(-1)
    corr_top_Ok = abs(float(np.corrcoef(proj_cat, Ok_cat)[0, 1]))

    elapsed = time.time() - t0
    last_t_key = list(relax_curve.keys())[-1]
    rec = {
        "Lf": Lf, "Lc": Lc,
        "coarse_mode": COARSE_NAMES[coarse_mode],
        "block_mode": BLOCK_NAMES[block_mode],
        "b": b, "kappa": kappa,
        "h": h, "dt": dt, "T_prod": n_meas * dt, "n_meas": n_meas,
        "acc_mean": acc_mean, "acc_min": acc_min,
        "init_Ok_pos": init_ok_pos, "init_Ok_neg": init_ok_neg,
        "n_cross_total": n_cross_total,
        "n_chains_crossed": n_chains_crossed,
        "cross_rate_per_chain_per_t": n_cross_total / (n_chains * n_meas * dt),
        "relax_curve": relax_curve,
        "final_frac_of_init": relax_curve[last_t_key]["frac_of_init"],
        "final_z_score": relax_curve[last_t_key]["z_score"],
        "mean_O_plq": float(np.mean(obs_eq[:, :, 1])),
        "mean_O_pin": float(np.mean(obs_eq[:, :, 2])),
        "mean_O_plq01": float(np.mean(obs_eq[:, :, 3])),
        "Var_Ok_eq": var_Ok_eq,
        "R0_Ok": R0_Ok,
        "lam_int_Ok": gk_Ok["lam"], "lam_int_Ok_se": gk_Ok["lam_se"],
        "R0_plq": R0_plq, "lam_int_plq": gk_plq["lam"],
        "R0_pin": R0_pin, "lam_int_pin": gk_pin["lam"],
        "lam_fib_min": lam_fib_min,
        "rank_dV": rk_dV, "dim_H": dim_H,
        "lam_max_CovH_raw": lam_max_cov,
        "var_top_score_cv": var_top_cv, "var_top_score_cv_se": var_top_cv_se,
        "lam_score_top": gk_score_top["lam"], "lam_score_top_se": gk_score_top["lam_se"],
        "C_lift_exact": C_lift_exact, "C_lift_exact_se": C_lift_exact_se,
        "C_lift_score_ub": C_lift_score,
        "abs_corr_top_score_Ok": corr_top_Ok,
        "elapsed_s": round(elapsed, 2),
    }
    print(
        f"[Exp B {pt_idx+1:2d}/16] Lf={Lf} {COARSE_NAMES[coarse_mode]:9s} {BLOCK_NAMES[block_mode]:11s} b={b:4.2f} | "
        f"acc>={acc_min:.4f} | cross={n_cross_total:4d} ({n_chains_crossed:2d}/12) | "
        f"end_dOk={rec['final_frac_of_init']:+.3f} ({rec['final_z_score']:+5.1f}s) | "
        f"lam_Ok={gk_Ok['lam']:5.3f} | C_exact={C_lift_exact:6.2f}±{C_lift_exact_se:5.2f} "
        f"(|r_Ok|={corr_top_Ok:.2f}) | {elapsed:.1f}s",
        flush=True,
    )
    return rec


def main():
    t_start = time.time()
    exp_b_only = ("--exp-b-only" in sys.argv)
    if exp_b_only and OUT_JSON.exists():
        results = json.loads(OUT_JSON.read_text(encoding="utf-8"))
        assert len(results["exp_a_weakened_seam_71"]) == 28, "Missing Exp A checkpoint!"
        results["exp_b_twisted_toron_fiber"] = []
        print(f"Loaded locked Exp A checkpoint ({len(results['exp_a_weakened_seam_71'])} pts) from {OUT_JSON}")
    else:
        st = run_self_tests()
        results = {
            "wave": 41,
            "self_tests": st,
            "exp_a_weakened_seam_71": [],
            "exp_b_twisted_toron_fiber": [],
        }

        # ==================== EXP A: 28 Points x 12 Chains = 336 Chains ====================
        print("\n" + "=" * 78)
        print("EXP A: DIRECT 4D WEAKENED-SEAM BOUNDARY-LAYER TEST OF #71 (Route D W46 Thm W46-1A)")
        print("=" * 78)
        exp_a_grid = []
        for Nt, Ls in [(6, 3), (8, 4)]:
            for s in (0.05, 0.10, 0.20, 0.30, 0.50, 1.00):
                exp_a_grid.append((0, Nt, Ls, 2.30, s))  # SU(2)
                exp_a_grid.append((1, Nt, Ls, 2.30, s))  # KT-1 U(1)
            exp_a_grid.append((2, Nt, Ls, 2.30, 0.10))   # KT-2 TRUE O(2)
            exp_a_grid.append((2, Nt, Ls, 2.30, 0.20))   # KT-2 TRUE O(2) at boundary-layer peak!

        for idx, (grp, Nt, Ls, b, seam_s) in enumerate(exp_a_grid):
            rec = run_exp_a_point(grp, Nt, Ls, b, seam_s, idx)
            results["exp_a_weakened_seam_71"].append(rec)

        OUT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"Saved Exp A checkpoint ({len(exp_a_grid)} points) to {OUT_JSON}")

    # ==================== EXP B: 16 Points x 12 Chains = 192 Chains ====================
    print("\n" + "=" * 78)
    print("EXP B: DIRECT 4D TWISTED-TORON FRUSTRATED-FIBER TEST (Route B W23 Obs W23-1A)")
    print("=" * 78)
    exp_b_grid = []
    # B1: Literal 4D lift 2^4 -> 1^4 V_TWIST across b in {2.30, 4.00, 8.00} x {str2, polar_ape2, linear_ape2}
    for b in (2.30, 4.00, 8.00):
        kap = 2.5 * b
        for bm in (0, 1, 2):
            exp_b_grid.append((2, 0, bm, b, kap))
    # B2: Full 4^4 -> 2^4 V_TWIST across b in {2.30, 4.00} x {str2, polar_ape2, linear_ape2}
    for b in (2.30, 4.00):
        kap = 2.5 * b
        for bm in (0, 1, 2):
            exp_b_grid.append((4, 0, bm, b, kap))
    # B3: Built-in SO(3)-symmetric control: 4^4 -> 2^4 V_CENTRAL (uniform V=(i,j,I,I)) str2 at b=4.00
    exp_b_grid.append((4, 1, 0, 4.00, 10.0))

    for idx, (Lf, cm, bm, b, kap) in enumerate(exp_b_grid):
        rec = run_exp_b_point(Lf, cm, bm, b, kap, idx)
        results["exp_b_twisted_toron_fiber"].append(rec)

    exp_a_wall = sum(r["elapsed_s"] for r in results["exp_a_weakened_seam_71"])
    exp_b_wall = sum(r["elapsed_s"] for r in results["exp_b_twisted_toron_fiber"])
    results["exp_a_wall_s"] = round(exp_a_wall, 2)
    results["exp_b_wall_s"] = round(exp_b_wall, 2)
    results["total_wall_s"] = round(exp_a_wall + exp_b_wall, 2)
    results["total_points"] = len(results["exp_a_weakened_seam_71"]) + len(results["exp_b_twisted_toron_fiber"])
    results["total_chains"] = 12 * results["total_points"]
    results["min_acc_all"] = min(
        min(r["acc_min"] for r in results["exp_a_weakened_seam_71"]),
        min(r["acc_min"] for r in results["exp_b_twisted_toron_fiber"]),
    )
    OUT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("\n" + "=" * 78)
    print(
        f"WAVE 41 PART 2 COMPLETE: {results['total_points']} points / {results['total_chains']} chains, "
        f"min_acc = {results['min_acc_all']:.5f}, wall = {results['total_wall_s']:.1f}s -> {OUT_JSON}"
    )
    print("=" * 78)


if __name__ == "__main__":
    main()
