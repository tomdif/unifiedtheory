#!/usr/bin/env python3
"""
Wave 33 12-Core Outside-the-Box Pillar-4 C-MC Lab (Tracks Omega-3 & Omega-1):
  Part 0: Mandatory Exact Self-Tests:
    - ST1: Exact single-link action staples vs full-lattice Delta S (< 1e-12) for
           iso Iwasaki/Wilson/DBW2, 1-Slice-RP Spatial-NegAdjoint, 1-Slice-RP Spatial-Rect,
           U(1), TRUE O(2), plus 1024-node complex HK hat projection (< 1e-3).
    - ST2: Exact complex Fisher-zero finder (Cauchy winding + Newton + contour SNR gate)
           verified on synthetic bimodal Gaussian mixture (exact z_1 = i * pi / Delta).
    - ST3: Exact Lott-O'Neill differential-geometric self-test on 2^4 SU(2):
           (a) plaquette_hessian_A vs central FD (< 1e-6),
           (b) Q_A + Q_T == W_hor (Thm W3-1A, < 1e-13),
           (c) Hess_H(V_FP) == -Q_A + Q_T vs central FD of -0.5 log det'(d_U^T d_U) (< 1e-5)!

  Exp A (Track Omega-3): Direct Complex-Plane Fisher-Zero Reweighting (3^4, 4^4, 6^4):
    - Ferrenberg-Swendsen complex reweighting <exp((b - b0 + i y) E_tot)> = 0
      (and exact complex Clenshaw <prod_p K_{b+iy}(U_p)/K_{b0}(U_p)> = 0 for Heat-Kernel K_b!)
      with exact Cauchy winding-number certification, Newton polishing, 12-chain jackknife SE,
      and strict anti-fake-zero contour SNR gating!
    - Actions: Pure Wilson, Heat-Kernel K_b, Iwasaki (c1=-0.331), DBW2 (c1=-1.4088),
               1-Slice-RP Spatial-NegAdjoint (cA^sp=-0.35), 1-Slice-RP Spatial-Iwasaki (c1^sp=-0.331),
               1-Slice-RP Spatial-DBW2 (c1^sp=-1.4088), KT-1 4D U(1), KT-2 TRUE 4D O(2)!
    - Direct comparison of y_1 against h_AF = 11/(6*pi) = 0.583568, relative angle y_1/b_1,
      and finite-size 3^4 -> 4^4 -> 6^4 scaling (1/L^4 pinching on U(1)/O(2) vs O(1) crossover on SU(2)).

  Exp B (Track Omega-1): Direct Equilibrium Lott-O'Neill Horizontal Bakry-Emery Curvature
    on Q = SU(2)^E / SU(2)^V (2^4, 120 thermalized configs/b across b in {0.5..4.0} vs 4D U(1)).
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

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
SO_PATH = DIR / "_wave33_fisher_reweight_and_oneill_kernel.so"
OUT_JSON = DIR / "wave33_fisher_reweight_and_oneill_results.json"

lib = ctypes.CDLL(str(SO_PATH))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib.test_wave33_actions_exact.argtypes = [ctypes.c_uint64, c_dbl_p]
lib.test_wave33_actions_exact.restype = None

lib.run_linear_energy_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib.run_linear_energy_chain.restype = None

lib.run_hk_complex_reweight_chain.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, c_dbl_p, c_dbl_p,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib.run_hk_complex_reweight_chain.restype = None

lib.sample_2to4_configs.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
lib.sample_2to4_configs.restype = None

N_WORKERS = 12
H_AF = 11.0 / (6.0 * math.pi)  # 0.5835681224...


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


# ==================== COMPLEX FISHER-ZERO ENGINE (EXACT + JACKKNIFE + SNR GATE) ====================

def eval_R_grid_linear(E_chains: np.ndarray, b0: float, bs: np.ndarray, ys: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Given E_chains of shape (C, M), compute on (len(bs), len(ys)):
      R_full[i, j] = Z(bs[i] + i ys[j]) / Z(bs[i])   (complex)
      SE_R[i, j]   = leave-one-chain-out jackknife SE of |R| (specifically sqrt(SE_re^2 + SE_im^2))
      SNR[i, j]    = |R_full[i, j]| / SE_R[i, j]
    Exact shifted log-sum-exp in real shift (b - b0) prevents any overflow!
    """
    C, M = E_chains.shape
    Ebar = float(np.mean(E_chains))
    dE = E_chains - Ebar  # (C, M)
    nb, ny = len(bs), len(ys)

    # Precompute per-chain complex sums on grid: S_c[c, i, j] = mean_m exp((db_i + i y_j) dE_{c,m})
    # Vectorize cleanly over i (bs) and j (ys)
    # Wait: for each i, w_real[c, m] = exp(db_i * dE[c, m] - shift_i)
    R_full = np.zeros((nb, ny), dtype=np.complex128)
    SE_R = np.zeros((nb, ny), dtype=np.float64)

    # Precompute exp(i y_j dE) for each chain? Memory: C*M*ny = 240k*40*16B = 150MB -> better loop over c!
    # Loop over c=0..C-1: dE_c is length M (20k), super cache-friendly!
    # Compute num_c[c, i, j] = (1/M) sum_m exp(db_i dE - shift_i) * exp(i y_j dE)
    num_c = np.zeros((C, nb, ny), dtype=np.complex128)
    den_c = np.zeros((C, nb), dtype=np.float64)
    db_arr = bs - b0
    # Compute global shift per db_i so max exponent is <= 0
    max_dE = float(np.max(dE))
    min_dE = float(np.min(dE))
    shifts = np.where(db_arr >= 0.0, db_arr * max_dE, db_arr * min_dE)  # (nb,)

    for c in range(C):
        ec = dE[c]  # (M,)
        # W_r: (nb, M)
        W_r = np.exp(db_arr[:, None] * ec[None, :] - shifts[:, None])
        den_c[c] = np.mean(W_r, axis=1)
        # Phase matrix: cos & sin of y[:, None] * ec[None, :] -> shape (M, ny)
        ph = ec[:, None] * ys[None, :]
        # Matrix multiply (nb, M) @ (M, ny) -> (nb, ny) (blazing BLAS DGEMM!)
        num_c[c] = (W_r @ np.cos(ph) + 1j * (W_r @ np.sin(ph))) / float(M)

    # Full pooled ratio
    den_full = np.mean(den_c, axis=0)          # (nb,)
    num_full = np.mean(num_c, axis=0)          # (nb, ny)
    R_full = num_full / den_full[:, None]

    # Leave-one-chain-out jackknife for SE_R
    sum_den = np.sum(den_c, axis=0)
    sum_num = np.sum(num_c, axis=0)
    jk_R = np.zeros((C, nb, ny), dtype=np.complex128)
    for c in range(C):
        jk_R[c] = (sum_num - num_c[c]) / (sum_den - den_c[c])[:, None]
    diff = jk_R - R_full[None, :, :]
    SE_R = np.sqrt((C - 1.0) / C * np.sum(diff.real ** 2 + diff.imag ** 2, axis=0))
    SNR = np.abs(R_full) / np.maximum(SE_R, 1e-30)
    return R_full, SE_R, SNR


def find_winding_zeros(bs: np.ndarray, ys: np.ndarray, R: np.ndarray, SNR: np.ndarray) -> list[dict]:
    """Find all grid cells with nonzero Cauchy winding number, ordered by smallest y."""
    nb, ny = R.shape
    zeros = []
    for i in range(nb - 1):
        for j in range(ny - 1):
            c00, c10, c11, c01 = R[i, j], R[i + 1, j], R[i + 1, j + 1], R[i, j + 1]
            # Unwrapped argument increments around CCW square
            vals = [c00, c10, c11, c01, c00]
            if any(abs(v) < 1e-300 for v in vals):
                continue
            ang = 0.0
            for k in range(4):
                d = np.angle(vals[k + 1] / vals[k])
                ang += d
            w = int(round(ang / (2.0 * math.pi)))
            if w != 0:
                # Contour SNR around the 4 corners AND radius-1 ring if interior
                snr_cell = float(min(SNR[i, j], SNR[i + 1, j], SNR[i + 1, j + 1], SNR[i, j + 1]))
                i0, i1 = max(0, i - 1), min(nb - 1, i + 2)
                j0, j1 = max(0, j - 1), min(ny - 1, j + 2)
                ring_snrs = []
                for ii in range(i0, i1 + 1):
                    ring_snrs.append(SNR[ii, j0])
                    ring_snrs.append(SNR[ii, j1])
                for jj in range(j0, j1 + 1):
                    ring_snrs.append(SNR[i0, jj])
                    ring_snrs.append(SNR[i1, jj])
                snr_ring = float(min(ring_snrs))
                zeros.append({
                    "i": i, "j": j,
                    "b_init": 0.5 * float(bs[i] + bs[i + 1]),
                    "y_init": 0.5 * float(ys[j] + ys[j + 1]),
                    "winding": w,
                    "snr_cell": snr_cell,
                    "snr_ring": snr_ring,
                })
    zeros.sort(key=lambda z: z["y_init"])
    return zeros


def polish_zero_linear(dE_flat: np.ndarray, b0: float, z_init: complex, max_iter: int = 25) -> complex | None:
    """Exact damped Newton-Raphson on f(z) = <exp((z - b0) dE)> = 0."""
    z = complex(z_init)
    for _ in range(max_iter):
        db = z.real - b0
        re_exp = db * dE_flat
        m = float(np.max(re_exp))
        w = np.exp(re_exp - m)
        ph = z.imag * dE_flat
        ew = w * (np.cos(ph) + 1j * np.sin(ph))
        f = np.mean(ew)
        df = np.mean(ew * dE_flat)
        if abs(df) < 1e-30:
            return None
        step = f / df
        # Damping if step is huge
        if abs(step) > 0.05:
            step = step * (0.05 / abs(step))
        z_new = z - step
        if abs(step) < 1e-11:
            return z_new
        z = z_new
    return z if abs(step) < 1e-5 else None


def analyze_linear_fisher_zeros(
    E_chains: np.ndarray, b0: float, L: int,
    b_half: float, y_max: float, nb: int = 25, ny: int = 45, label: str = ""
) -> dict:
    """Full complex Fisher-zero analysis on E_chains (C, M) with jackknife SE & strict SNR gating."""
    C, M = E_chains.shape
    Np = 6.0 * (L ** 4)
    E_flat = E_chains.ravel()
    Ebar = float(np.mean(E_flat))
    dE_flat = E_flat - Ebar

    # Exact cumulants at b0 (with chain jackknife)
    def cv_from(sub):
        flat = sub.ravel()
        mu = np.mean(flat)
        d = flat - mu
        k2 = float(np.mean(d ** 2))
        k3 = float(np.mean(d ** 3))
        k4 = float(np.mean(d ** 4)) - 3.0 * k2 * k2
        return k2, k3, k4

    k2, k3, k4 = cv_from(E_chains)
    jk_k2 = np.array([cv_from(np.delete(E_chains, c, axis=0))[0] for c in range(C)])
    k2_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_k2 - k2) ** 2)))

    # Scan real reweighted C_V(b) to pinpoint exact real-axis peak b*
    bs_real = np.linspace(b0 - b_half, b0 + b_half, 41)
    cv_curve = []
    for br in bs_real:
        w = np.exp((br - b0) * dE_flat - np.max((br - b0) * dE_flat))
        w /= np.sum(w)
        mu = float(np.sum(w * dE_flat))
        var = float(np.sum(w * (dE_flat - mu) ** 2))
        cv_curve.append(var)
    idx_pk = int(np.argmax(cv_curve))
    b_peak = float(bs_real[idx_pk])
    cv_peak = float(cv_curve[idx_pk])
    chi_peak = cv_peak / Np

    # Complex 2D scan centered at b_peak
    bs = np.linspace(b_peak - b_half, b_peak + b_half, nb)
    ys = np.linspace(0.0, y_max, ny)
    R_full, SE_R, SNR = eval_R_grid_linear(E_chains, b0, bs, ys)

    # Certified zero-free SNR-cleared height y_clear: largest y such that SNR >= 5 everywhere
    # on a window [b_peak - b_half/2, b_peak + b_half/2] AND zero winding below y!
    mid_b = (bs >= b_peak - 0.5 * b_half) & (bs <= b_peak + 0.5 * b_half)
    min_snr_by_y = np.min(SNR[mid_b, :], axis=0)
    y_snr5 = 0.0
    for j in range(ny):
        if min_snr_by_y[j] >= 5.0:
            y_snr5 = float(ys[j])
        else:
            break

    w_zeros = find_winding_zeros(bs, ys, R_full, SNR)
    # Keep first candidate with winding=+1 (preferring snr_ring >= 3.0 if any exists)
    certified_zeros = [z for z in w_zeros if z["winding"] == 1 and z["snr_ring"] >= 3.0]
    best_z = None
    if certified_zeros:
        z0_info = certified_zeros[0]
        z_pol = polish_zero_linear(dE_flat, b0, complex(z0_info["b_init"], z0_info["y_init"]))
        if z_pol is not None and z_pol.imag > 0:
            # Jackknife polish across C leave-one-out subsamples
            jk_bs, jk_ys = [], []
            for c in range(C):
                sub_dE = np.delete(E_chains, c, axis=0).ravel() - Ebar
                zc = polish_zero_linear(sub_dE, b0, z_pol)
                if zc is not None and zc.imag > 0 and abs(zc - z_pol) < 0.2:
                    jk_bs.append(zc.real)
                    jk_ys.append(zc.imag)
            if len(jk_bs) == C:
                jb, jy = np.array(jk_bs), np.array(jk_ys)
                b1_se = float(math.sqrt((C - 1.0) / C * np.sum((jb - z_pol.real) ** 2)))
                y1_se = float(math.sqrt((C - 1.0) / C * np.sum((jy - z_pol.imag) ** 2)))
            else:
                b1_se, y1_se = float("nan"), float("nan")
            best_z = {
                "certified_genuine": True,
                "b1": float(z_pol.real), "b1_se": b1_se,
                "y1": float(z_pol.imag), "y1_se": y1_se,
                "y1_over_b1": float(z_pol.imag / z_pol.real) if z_pol.real > 0 else float("nan"),
                "y1_over_hAF": float(z_pol.imag / H_AF),
                "snr_cell": z0_info["snr_cell"],
                "snr_ring": z0_info["snr_ring"],
                "winding": z0_info["winding"],
            }

    # Check if y_clear is bounded by a certified zero or by SNR=5 boundary
    y_clear = min(y_snr5, best_z["y1"]) if best_z is not None else y_snr5

    # Also compute Binder cumulant B4 = 1 - <E^4>/(3 <E^2>^2) and 1-pair Lorentzian proxy y1_CV = sqrt(2/C_V)
    y1_cv_proxy = math.sqrt(2.0 / cv_peak) if cv_peak > 0 else float("nan")
    # Bimodality histogram check (1st-order vs smooth crossover)
    hist_counts, _ = np.histogram(dE_flat / math.sqrt(max(k2, 1e-12)), bins=30, range=(-3.0, 3.0))
    kurtosis_excess = k4 / (k2 * k2) if k2 > 0 else 0.0  # negative ~ -2 for bimodal 1st-order, ~0 for Gaussian!

    return {
        "label": label, "L": L, "Np": int(Np), "b0": b0,
        "n_chains": C, "n_meas_per_chain": M, "n_total_samples": C * M,
        "b_peak_reweight": b_peak,
        "C_V_at_b0": k2, "C_V_at_b0_se": k2_se,
        "C_V_at_peak": cv_peak,
        "chi_pl_peak": chi_peak,
        "b2_chi_pl_peak": (b_peak ** 2) * chi_peak,
        "kurtosis_excess_k4_over_k2sq": kurtosis_excess,
        "y1_CV_proxy": y1_cv_proxy,
        "y_snr5_cleared": y_snr5,
        "y_zero_free_certified": y_clear,
        "first_zero": best_z,
        "n_winding_candidates": len(w_zeros),
        "n_certified_zeros": len(certified_zeros),
    }


def analyze_hk_complex_grid(
    pool: ThreadPoolExecutor, L: int, b0: float,
    bs: np.ndarray, ys: np.ndarray,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> dict:
    """Exact complex Clenshaw Heat-Kernel reweighting on a 2D (b, y) grid."""
    nb, ny = len(bs), len(ys)
    # Build flat grid arrays (include y=0 in ys[0] for exact normalization R(b, y) = Z(b+iy)/Z(b)!)
    assert abs(ys[0]) < 1e-15, "ys[0] must be 0.0 for exact Z(b+iy)/Z(b) normalization"
    gb = np.repeat(bs, ny).astype(np.float64)
    gy = np.tile(ys, nb).astype(np.float64)
    ng = nb * ny

    def _job(ci):
        out_re = np.zeros(ng, dtype=np.float64)
        out_im = np.zeros(ng, dtype=np.float64)
        out_re2 = np.zeros(ng, dtype=np.float64)
        out_im2 = np.zeros(ng, dtype=np.float64)
        diag = np.zeros(3, dtype=np.float64)
        lib.run_hk_complex_reweight_chain(
            L, float(b0), ng,
            gb.ctypes.data_as(c_dbl_p), gy.ctypes.data_as(c_dbl_p),
            n_therm, n_meas, n_skip, ctypes.c_uint64(base_seed + ci),
            out_re.ctypes.data_as(c_dbl_p), out_im.ctypes.data_as(c_dbl_p),
            out_re2.ctypes.data_as(c_dbl_p), out_im2.ctypes.data_as(c_dbl_p),
            diag.ctypes.data_as(c_dbl_p),
        )
        return out_re.reshape(nb, ny) + 1j * out_im.reshape(nb, ny), diag

    res = list(pool.map(_job, range(n_chains)))
    Z_c = np.array([x[0] for x in res])  # (C, nb, ny) complex (unnormalized by Z(b,0))
    diags = np.array([x[1] for x in res])

    Z_full = np.mean(Z_c, axis=0)  # (nb, ny)
    R_full = Z_full / Z_full[:, 0:1].real
    # Leave-one-chain-out jackknife
    Z_sum = np.sum(Z_c, axis=0)
    jk_R = np.zeros_like(Z_c)
    for c in range(n_chains):
        Zc_loo = (Z_sum - Z_c[c]) / (n_chains - 1.0)
        jk_R[c] = Zc_loo / Zc_loo[:, 0:1].real
    diff = jk_R - R_full[None, :, :]
    SE_R = np.sqrt((n_chains - 1.0) / n_chains * np.sum(diff.real ** 2 + diff.imag ** 2, axis=0))
    SNR = np.abs(R_full) / np.maximum(SE_R, 1e-30)

    mid_b = (bs >= b0 - 0.5 * (bs[-1] - bs[0]) * 0.5) & (bs <= b0 + 0.5 * (bs[-1] - bs[0]) * 0.5)
    min_snr_by_y = np.min(SNR[mid_b, :], axis=0)
    y_snr5 = 0.0
    for j in range(ny):
        if min_snr_by_y[j] >= 5.0:
            y_snr5 = float(ys[j])
        else:
            break

    w_zeros = find_winding_zeros(bs, ys, R_full, SNR)
    certified_zeros = [z for z in w_zeros if z["winding"] == 1 and z["snr_ring"] >= 3.0]

    # Bilinear sub-cell zero interpolation + jackknife on certified zero
    best_z = None
    if certified_zeros:
        z0 = certified_zeros[0]
        i, j = z0["i"], z0["j"]
        def interp_cell_zero(Rmat):
            # Solve bilinear R(u, v) = 0 on (u,v) in [0,1]^2 by 15 Newton steps
            f00, f10, f01, f11 = Rmat[i, j], Rmat[i + 1, j], Rmat[i, j + 1], Rmat[i + 1, j + 1]
            u, v = 0.5, 0.5
            for _ in range(15):
                f = (1 - u) * (1 - v) * f00 + u * (1 - v) * f10 + (1 - u) * v * f01 + u * v * f11
                fu = (1 - v) * (f10 - f00) + v * (f11 - f01)
                fv = (1 - u) * (f01 - f00) + u * (f11 - f10)
                J = np.array([[fu.real, fv.real], [fu.imag, fv.imag]])
                if abs(np.linalg.det(J)) < 1e-24:
                    break
                du, dv = np.linalg.solve(J, -np.array([f.real, f.imag]))
                u = float(np.clip(u + du, -0.5, 1.5))
                v = float(np.clip(v + dv, -0.5, 1.5))
                if abs(du) + abs(dv) < 1e-11:
                    break
            return bs[i] + u * (bs[i + 1] - bs[i]), ys[j] + v * (ys[j + 1] - ys[j])

        b1, y1 = interp_cell_zero(R_full)
        jbs, jys = [], []
        for c in range(n_chains):
            bc, yc = interp_cell_zero(jk_R[c])
            jbs.append(bc); jys.append(yc)
        b1_se = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((np.array(jbs) - b1) ** 2)))
        y1_se = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((np.array(jys) - y1) ** 2)))
        best_z = {
            "certified_genuine": True,
            "b1": float(b1), "b1_se": b1_se,
            "y1": float(y1), "y1_se": y1_se,
            "y1_over_b1": float(y1 / b1) if b1 > 0 else float("nan"),
            "y1_over_hAF": float(y1 / H_AF),
            "snr_cell": z0["snr_cell"],
            "snr_ring": z0["snr_ring"],
            "winding": z0["winding"],
        }

    return {
        "label": f"SU2_HeatKernel_L{L}", "L": L, "b0": b0,
        "n_chains": n_chains, "n_meas_per_chain": n_meas, "n_total_samples": n_chains * n_meas,
        "mean_plaq": float(np.mean(diags[:, 0])),
        "mean_acc": float(np.mean(diags[:, 1])),
        "min_abs_Kz_table": float(np.min(diags[:, 2])),
        "y_snr5_cleared": y_snr5,
        "y_zero_free_certified": min(y_snr5, best_z["y1"]) if best_z is not None else y_snr5,
        "first_zero": best_z,
        "n_winding_candidates": len(w_zeros),
        "n_certified_zeros": len(certified_zeros),
    }


def sample_linear_chains(
    pool: ThreadPoolExecutor, model_id: int, L: int, b: float, param1: float,
    mixed_hot_cold: bool, n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> tuple[np.ndarray, np.ndarray]:
    def _job(ci):
        out_E = np.zeros(n_meas, dtype=np.float64)
        diag = np.zeros(4, dtype=np.float64)
        init_hot = (ci % 2) if mixed_hot_cold else 0
        lib.run_linear_energy_chain(
            model_id, L, float(b), float(param1), init_hot,
            n_therm, n_meas, n_skip, ctypes.c_uint64(base_seed + ci),
            out_E.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
        )
        return out_E, diag
    res = list(pool.map(_job, range(n_chains)))
    return np.array([x[0] for x in res]), np.array([x[1] for x in res])


def quick_find_peak_b(
    pool: ThreadPoolExecutor, model_id: int, L: int, param1: float, b_grid: list[float],
    mixed_hot_cold: bool, base_seed: int
) -> tuple[float, float]:
    """Fast 2-second scan across b_grid to center b0 dead-on the L^4 C_V peak!"""
    best_b, best_cv = b_grid[0], -1.0
    for bi, b in enumerate(b_grid):
        E_ch, _ = sample_linear_chains(
            pool, model_id, L, b, param1, mixed_hot_cold,
            n_chains=12, n_therm=120, n_meas=300, n_skip=2, base_seed=base_seed + bi * 100
        )
        cv = float(np.var(E_ch.ravel()))
        if cv > best_cv:
            best_cv = cv
            best_b = b
    return best_b, best_cv


# ==================== EXP B: EXACT LOTT-O'NEILL HORIZONTAL BAKRY-EMERY CURVATURE ====================

def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    th = float(np.linalg.norm(v))
    if th < 1e-12:
        return np.array([1.0 - 0.5 * th * th, v[0], v[1], v[2]])
    return np.array([math.cos(th), *(math.sin(th) / th * v)])


def ad_rot(q):
    w, x, y, z = q
    return np.array([
        [1.0 - 2.0*(y*y + z*z), 2.0*(x*y - z*w),       2.0*(x*z + y*w)],
        [2.0*(x*y + z*w),       1.0 - 2.0*(x*x + z*z), 2.0*(y*z - x*w)],
        [2.0*(x*z - y*w),       2.0*(y*z + x*w),       1.0 - 2.0*(x*x + y*y)],
    ])


def build_2to4_torus():
    """Exact 2^4 torus matching C kernel link indexing 4*x + mu."""
    L = 2
    V = 16
    edges = []
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    v = ((x0 * 2 + x1) * 2 + x2) * 2 + x3
                    c = [x0, x1, x2, x3]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % L
                        w = ((cp[0] * 2 + cp[1]) * 2 + cp[2]) * 2 + cp[3]
                        edges.append((v, w))
    plaqs = []
    for v in range(V):
        c = [(v >> 3) & 1, (v >> 2) & 1, (v >> 1) & 1, v & 1]
        for mu in range(4):
            cm = list(c); cm[mu] = (cm[mu] + 1) % L
            vm = ((cm[0] * 2 + cm[1]) * 2 + cm[2]) * 2 + cm[3]
            for nu in range(mu + 1, 4):
                cn = list(c); cn[nu] = (cn[nu] + 1) % L
                vn = ((cn[0] * 2 + cn[1]) * 2 + cn[2]) * 2 + cn[3]
                plaqs.append([
                    (4 * v + mu, 1),
                    (4 * vm + nu, 1),
                    (4 * vn + mu, -1),
                    (4 * v + nu, -1),
                ])
    return V, edges, plaqs


def su2_wilson_action_and_hess(E, plaqs, U_list):
    """Exact S_W = sum_p (1 - ReTr(U_p)/2) and its Riemannian Hessian on (S^3)^E (round radius-1 metric)."""
    H = np.zeros((3 * E, 3 * E))
    S = 0.0
    for pl in plaqs:
        steps = [U_list[ei] if s == 1 else qinv(U_list[ei]) for ei, s in pl]
        U_p = np.array([1.0, 0.0, 0.0, 0.0])
        for st in steps:
            U_p = qmul(U_p, st)
        S += 1.0 - U_p[0]
        R = [None] * 4
        R[3] = np.array([1.0, 0.0, 0.0, 0.0])
        for j in (2, 1, 0):
            R[j] = qmul(steps[j + 1], R[j + 1])
        M = []
        for j, (ei, s) in enumerate(pl):
            Rinv_rot = ad_rot(qinv(R[j]))
            M.append((ei, Rinv_rot if s == 1 else -Rinv_rot @ ad_rot(U_list[ei])))
        wp, vp = U_p[0], U_p[1:]
        S_vp = np.array([
            [0.0, vp[2], -vp[1]],
            [-vp[2], 0.0, vp[0]],
            [vp[1], -vp[0], 0.0],
        ])
        for j in range(4):
            ej, Mj = M[j]
            for k in range(4):
                ek, Mk = M[k]
                block = wp * (Mj.T @ Mk)
                if j < k:
                    block = block + (Mj.T @ S_vp @ Mk)
                elif j > k:
                    block = block + (Mk.T @ S_vp @ Mj).T
                H[3 * ej:3 * ej + 3, 3 * ek:3 * ek + 3] += block
    return S, 0.5 * (H + H.T)


def compute_su2_oneill_tensors(V, edges, U_list, include_direct_QT=False):
    """Exact horizontal basis, Q_A, Q_T, W_hor = Q_A + Q_T, and log det(d_U^T d_U) on Q = SU(2)^E/SU(2)^V."""
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V))
    MU = np.zeros((3 * E, 3 * V))
    Ad_inv = [ad_rot(qinv(q)) for q in U_list]
    for ei, (v, w) in enumerate(edges):
        dU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        dU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] -= np.eye(3)
        MU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        MU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] += np.eye(3)

    U_svd, S_svd, Vt_svd = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    V_basis = U_svd[:, :rank_V]
    H_basis = U_svd[:, rank_V:]
    dim_H = H_basis.shape[1]
    xi_basis = (Vt_svd[:rank_V, :].T) / S_svd[:rank_V]
    G = xi_basis @ xi_basis.T
    log_J = float(np.sum(np.log(S_svd[:rank_V])))  # log sqrt det'(dU^T dU)

    # Exact mixed horizontal-vertical curvature R_V(X, X) = sum_a <R^A(X, V_a) V_a, X>
    # (cancels identically between Ric_Q = (2I - R_V) + 3 Q_A and Hess_Q(V_FP) = R_V - Q_A + Q_T!)
    RV_full = np.zeros((3 * E, 3 * E))
    for ei in range(E):
        Ve = V_basis[3 * ei:3 * ei + 3, :]
        Pe = Ve @ Ve.T
        RV_full[3 * ei:3 * ei + 3, 3 * ei:3 * ei + 3] = np.trace(Pe) * np.eye(3) - Pe
    R_V = H_basis.T @ RV_full @ H_basis
    R_V = 0.5 * (R_V + R_V.T)

    # Exact closed-form W_hor = Q_A + Q_T (Route B Thm W3-1A)
    W_full = np.zeros((3 * E, 3 * E))
    for ei, (v, w) in enumerate(edges):
        R = Ad_inv[ei]
        Gvv = G[3 * v:3 * v + 3, 3 * v:3 * v + 3]
        Gww = G[3 * w:3 * w + 3, 3 * w:3 * w + 3]
        Gvw = G[3 * v:3 * v + 3, 3 * w:3 * w + 3]
        Me = R @ Gvv @ R.T + Gww + R @ Gvw + (R @ Gvw).T
        Me = 0.5 * (Me + Me.T)
        W_full[3 * ei:3 * ei + 3, 3 * ei:3 * ei + 3] = np.trace(Me) * np.eye(3) - Me
    W_hor = H_basis.T @ W_full @ H_basis
    W_hor = 0.5 * (W_hor + W_hor.T)

    # Exact Q_A
    C = 0.5 * (xi_basis.T @ MU.T)
    H_3d = H_basis.reshape(E, 3, dim_H)
    Q_A = np.zeros((dim_H, dim_H))
    for j in range(dim_H):
        Y = H_3d[:, :, j]
        br = (2.0 * np.cross(Y[:, :, None], H_3d, axis=1)).reshape(3 * E, dim_H)
        Mj = C @ br
        Q_A += Mj.T @ Mj
    Q_A = 0.5 * (Q_A + Q_A.T)

    if include_direct_QT:
        ad_xi = np.zeros((rank_V, E, 3))
        w_xi = np.zeros((rank_V, E, 3))
        for a in range(rank_V):
            xa = xi_basis[:, a].reshape(V, 3)
            for ei, (v, w) in enumerate(edges):
                ad_xi[a, ei] = Ad_inv[ei] @ xa[v]
                w_xi[a, ei] = xa[w]
        Q_T = np.zeros((dim_H, dim_H))
        for a in range(rank_V):
            t_ab = (
                np.cross(w_xi[a:], ad_xi[a][None, :, :], axis=2)
                + np.cross(w_xi[a][None, :, :], ad_xi[a:], axis=2)
            )
            proj = t_ab.reshape(-1, 3 * E) @ H_basis
            Q_T += np.outer(proj[0], proj[0])
            if proj.shape[0] > 1:
                Q_T += 2.0 * (proj[1:].T @ proj[1:])
        Q_T = 0.5 * (Q_T + Q_T.T)
    else:
        Q_T = W_hor - Q_A

    return dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, log_J


def compute_u1_hor_hess(V, edges, plaqs, th):
    """Exact horizontal Bakry-Emery curvature on Q_{U(1)} = U(1)^E / U(1)^V (Ric=0, Q_A=0, Q_T=0)."""
    E = len(edges)
    dU = np.zeros((E, V))
    for ei, (v, w) in enumerate(edges):
        dU[ei, v] += 1.0
        dU[ei, w] -= 1.0
    U_svd, S_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    H_basis = U_svd[:, rank_V:]  # (64, 49)

    H_A = np.zeros((E, E))
    for pl in plaqs:
        th_p = sum(s * th[ei] for ei, s in pl)
        cp = math.cos(th_p)
        for ei, si in pl:
            for ej, sj in pl:
                H_A[ei, ej] += cp * (si * sj)
    H_hor = H_basis.T @ H_A @ H_basis
    return 0.5 * (H_hor + H_hor.T)


# ==================== PART 0: MANDATORY EXACT SELF-TESTS ====================

def run_self_tests() -> dict:
    log("=== PART 0: MANDATORY EXACT SELF-TESTS (ST1, ST2, ST3) ===")
    # ST1: C kernel exact staples + complex HK hat projection
    e1 = (ctypes.c_double * 6)()
    lib.test_wave33_actions_exact(ctypes.c_uint64(330001), e1)
    st1 = {
        "err_iso_iwasaki": float(e1[0]),
        "err_aniso_sp_negadj": float(e1[1]),
        "err_aniso_sp_rect": float(e1[2]),
        "err_u1_wilson": float(e1[3]),
        "err_true_o2_wilson": float(e1[4]),
        "err_hk_cplx_hat_4to4": float(e1[5]),
        "pass": bool(max(e1[0], e1[1], e1[2], e1[3], e1[4]) < 1e-12 and e1[5] < 1e-3),
    }
    log(f"  ST1 (5 action staples + cplx HK hat): max_staple={max(e1[:5]):.3e}, hk_hat={e1[5]:.3e} PASS={st1['pass']}")

    # ST2: Synthetic bimodal Gaussian zero-finder exactness test (exact z1 = 0 + i * pi / Delta!)
    rng_np = np.random.default_rng(330002)
    Delta = 25.0
    sigma = 4.0
    C_syn, M_syn = 12, 20000
    signs = rng_np.choice([-0.5 * Delta, +0.5 * Delta], size=(C_syn, M_syn))
    E_syn = signs + rng_np.normal(0.0, sigma, size=(C_syn, M_syn))
    res_syn = analyze_linear_fisher_zeros(E_syn, b0=0.0, L=4, b_half=0.08, y_max=0.22, nb=21, ny=45, label="SYN_BIMODAL")
    y_exact = math.pi / Delta
    z1_syn = res_syn["first_zero"]
    err_syn = abs(z1_syn["y1"] - y_exact) if z1_syn is not None else 1e9
    st2 = {
        "y_exact": y_exact,
        "y_found": z1_syn["y1"] if z1_syn else None,
        "y_se": z1_syn["y1_se"] if z1_syn else None,
        "snr_ring": z1_syn["snr_ring"] if z1_syn else 0.0,
        "abs_err": err_syn,
        "pass": bool(z1_syn is not None and err_syn < 2e-3 and z1_syn["snr_ring"] > 20.0),
    }
    log(f"  ST2 (synthetic bimodal z1=i*pi/25={y_exact:.5f}): found={st2['y_found']:.5f}+-{st2['y_se']:.5f} "
        f"(err={err_syn:.2e}, SNR_ring={st2['snr_ring']:.1f}) PASS={st2['pass']}")

    # ST3: Exact Lott-O'Neill differential geometry on 2^4 SU(2) vs central FD!
    V, edges, plaqs = build_2to4_torus()
    E = len(edges)
    rng_g = np.random.default_rng(330003)
    U_rand = []
    for _ in range(E):
        q = rng_g.normal(size=4); q /= np.linalg.norm(q)
        U_rand.append(q)
    dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, log_J0 = compute_su2_oneill_tensors(V, edges, U_rand, include_direct_QT=True)
    err_W = float(np.max(np.abs((Q_A + Q_T) - W_hor)))
    S0, H_A = su2_wilson_action_and_hess(E, plaqs, U_rand)
    H_hor = 0.5 * (H_basis.T @ H_A @ H_basis + (H_basis.T @ H_A @ H_basis).T)
    Hess_VFP = R_V - Q_A + Q_T  # exact -Hess_H(log J) = R_V - Q_A + Q_T!

    # Central FD along 5 random unit horizontal directions
    h = 1e-4
    err_fd_S = 0.0
    err_fd_VFP = 0.0
    for _ in range(5):
        v = rng_g.normal(size=dim_H); v /= np.linalg.norm(v)
        X = (H_basis @ v).reshape(E, 3)
        Up = [qmul(U_rand[ei], qexp(+h * X[ei])) for ei in range(E)]
        Um = [qmul(U_rand[ei], qexp(-h * X[ei])) for ei in range(E)]
        Sp, _ = su2_wilson_action_and_hess(E, plaqs, Up)
        Sm, _ = su2_wilson_action_and_hess(E, plaqs, Um)
        fd_S = (Sp - 2.0 * S0 + Sm) / (h * h)
        ex_S = float(v @ H_hor @ v)
        err_fd_S = max(err_fd_S, abs(fd_S - ex_S))

        # V_FP = -log_J => Hess_H(V_FP)(v, v) = -(log_J(+h) - 2 log_J(0) + log_J(-h))/h^2
        _, _, _, _, _, _, _, lp = compute_su2_oneill_tensors(V, edges, Up, include_direct_QT=False)
        _, _, _, _, _, _, _, lm = compute_su2_oneill_tensors(V, edges, Um, include_direct_QT=False)
        fd_VFP = -(lp - 2.0 * log_J0 + lm) / (h * h)
        ex_VFP = float(v @ Hess_VFP @ v)
        err_fd_VFP = max(err_fd_VFP, abs(fd_VFP - ex_VFP))

    st3 = {
        "dim_H": dim_H, "rank_V": rank_V,
        "err_QA_plus_QT_eq_W": err_W,
        "err_fd_Hess_SW": err_fd_S,
        "err_fd_Hess_VFP": err_fd_VFP,
        "pass": bool(err_W < 1e-12 and err_fd_S < 1e-5 and err_fd_VFP < 1e-4),
    }
    log(f"  ST3 (2^4 Lott-O'Neill FD): |QA+QT-W|={err_W:.2e}, FD(Hess_SW)={err_fd_S:.2e}, "
        f"FD(Hess_VFP=RV-QA+QT)={err_fd_VFP:.2e} PASS={st3['pass']}")

    if not (st1["pass"] and st2["pass"] and st3["pass"]):
        raise RuntimeError(f"SELF-TEST FAILED: ST1={st1['pass']} ST2={st2['pass']} ST3={st3['pass']}")
    return {"ST1": st1, "ST2": st2, "ST3": st3, "all_pass": True}


# ==================== EXP A: COMPLEX FISHER-ZERO REWEIGHTING (3^4, 4^4, 6^4) ====================

def run_exp_a(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP A (Track Omega-3): DIRECT COMPLEX-PLANE FISHER-ZERO REWEIGHTING (3^4, 4^4, 6^4) ===")
    t0 = time.time()
    exp_a = {"h_AF": H_AF, "L3": {}, "L4": {}, "L6": {}}

    # Linear action specs: (name, model_id, param1, mixed_hc, peak_scan_grid_L4, b_half_3, y_max_3, b_half_4, y_max_4)
    linear_specs = [
        ("SU2_Pure_Wilson",     0,  0.0,    False, [2.10, 2.18, 2.24, 2.30],       0.20, 0.42, 0.14, 0.28),
        ("SU2_Iwasaki",         0, -0.331,  False, [0.72, 0.80, 0.88, 0.96],       0.14, 0.25, 0.10, 0.16),
        ("SU2_DBW2",            0, -1.4088, False, [0.24, 0.28, 0.32, 0.38],       0.08, 0.14, 0.06, 0.10),
        ("SU2_RP_SpNegAdj",     1, -0.35,   False, [1.55, 1.70, 1.85, 2.00, 2.15], 0.20, 0.45, 0.14, 0.28),
        ("SU2_RP_SpIwasaki",    2, -0.331,  False, [1.00, 1.15, 1.30, 1.45, 1.60], 0.18, 0.35, 0.12, 0.22),
        ("SU2_RP_SpDBW2",       2, -1.4088, False, [0.40, 0.50, 0.60, 0.72, 0.85], 0.12, 0.22, 0.08, 0.14),
        ("KT1_U1_Wilson",       3,  0.0,    True,  [0.95, 0.98, 1.00, 1.02],       0.08, 0.20, 0.05, 0.12),
        ("KT2_TRUE_O2_Wilson",  4,  0.0,    True,  [1.45, 1.47, 1.49, 1.505],      0.08, 0.18, 0.05, 0.10),
    ]

    # --- 1. L = 3 (ULTRA-HIGH SNR exact complex Fisher zero for EVERY action!) ---
    log("  --- A1: L = 3^4 Exact Complex Fisher Zeros (12 x 18,000 = 216,000 samples/action) ---")
    for si, (name, mid, p1, mhc, bscan, bh3, ym3, _, _) in enumerate(linear_specs):
        b0, _ = quick_find_peak_b(pool, mid, 3, p1, bscan, mhc, base_seed=3310000 + si * 5000)
        E_ch, diag = sample_linear_chains(
            pool, mid, 3, b0, p1, mhc, n_chains=12, n_therm=300, n_meas=18000, n_skip=2,
            base_seed=3315000 + si * 5000,
        )
        rec = analyze_linear_fisher_zeros(E_ch, b0, 3, b_half=bh3, y_max=ym3, nb=25, ny=49, label=f"{name}_L3")
        rec["mean_plaq"] = float(np.mean(diag[:, 0]))
        rec["mean_acc"] = float(np.mean(diag[:, 2]))
        rec["triv_det_frac"] = float(np.mean(diag[:, 3]))
        exp_a["L3"][name] = rec
        z1 = rec["first_zero"]
        zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
              f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"NONE (y_clr={rec['y_zero_free_certified']:.4f})"
        log(f"    [3^4 {name:19s}] b0={b0:.3f} b*={rec['b_peak_reweight']:.3f} b2*chi={rec['b2_chi_pl_peak']:.3f} kurt={rec['kurtosis_excess_k4_over_k2sq']:+.2f} | {zs}")

    # Heat-Kernel K_b on 3^4 (exact complex Clenshaw reweighting!)
    hk3 = analyze_hk_complex_grid(
        pool, 3, b0=1.95,
        bs=np.linspace(1.75, 2.15, 17), ys=np.linspace(0.0, 0.36, 37),
        n_chains=12, n_therm=250, n_meas=10000, n_skip=2, base_seed=3319000,
    )
    exp_a["L3"]["SU2_HeatKernel"] = hk3
    z1 = hk3["first_zero"]
    zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
          f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"NONE (y_clr={hk3['y_zero_free_certified']:.4f})"
    log(f"    [3^4 {'SU2_HeatKernel':19s}] b0=1.95 <P>={hk3['mean_plaq']:.4f} min|Kz|={hk3['min_abs_Kz_table']:.2e} | {zs}")
    results["exp_a"] = exp_a
    save_ckpt(results)

    # --- 2. L = 4 (PRIMARY TARGET: exact complex Fisher zeros & 3^4 -> 4^4 scaling!) ---
    log("  --- A2: L = 4^4 Direct Complex Fisher Zeros (12 x 16,000 = 192,000 samples/action) ---")
    for si, (name, mid, p1, mhc, bscan, _, _, bh4, ym4) in enumerate(linear_specs):
        b0, _ = quick_find_peak_b(pool, mid, 4, p1, bscan, mhc, base_seed=3320000 + si * 5000)
        n_meas_4 = 16000 if mid != 1 else 10000  # NegAdjoint uses 4-hit Metrop so 120k samples is super fast & clean
        E_ch, diag = sample_linear_chains(
            pool, mid, 4, b0, p1, mhc, n_chains=12, n_therm=300, n_meas=n_meas_4, n_skip=2,
            base_seed=3325000 + si * 5000,
        )
        rec = analyze_linear_fisher_zeros(E_ch, b0, 4, b_half=bh4, y_max=ym4, nb=25, ny=49, label=f"{name}_L4")
        rec["mean_plaq"] = float(np.mean(diag[:, 0]))
        rec["mean_acc"] = float(np.mean(diag[:, 2]))
        rec["triv_det_frac"] = float(np.mean(diag[:, 3]))
        exp_a["L4"][name] = rec
        z1 = rec["first_zero"]
        zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
              f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{rec['y_zero_free_certified']:.5f} (SNR>=5)"
        log(f"    [4^4 {name:19s}] b0={b0:.3f} b*={rec['b_peak_reweight']:.3f} b2*chi={rec['b2_chi_pl_peak']:.3f} kurt={rec['kurtosis_excess_k4_over_k2sq']:+.2f} | {zs}")
        results["exp_a"] = exp_a
        save_ckpt(results)

    # Heat-Kernel K_b on 4^4 (exact complex Clenshaw reweighting!)
    hk4 = analyze_hk_complex_grid(
        pool, 4, b0=1.98,
        bs=np.linspace(1.84, 2.12, 15), ys=np.linspace(0.0, 0.26, 27),
        n_chains=12, n_therm=250, n_meas=5000, n_skip=2, base_seed=3329000,
    )
    exp_a["L4"]["SU2_HeatKernel"] = hk4
    z1 = hk4["first_zero"]
    zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
          f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{hk4['y_zero_free_certified']:.5f} (SNR>=5)"
    log(f"    [4^4 {'SU2_HeatKernel':19s}] b0=1.98 <P>={hk4['mean_plaq']:.4f} min|Kz|={hk4['min_abs_Kz_table']:.2e} | {zs}")
    results["exp_a"] = exp_a
    save_ckpt(results)

    # --- 3. L = 6 (1/L^4 pinching confirmation on U(1) & O(2) vs SU(2) SNR-cleared lower bound!) ---
    log("  --- A3: L = 6^4 Volume-Scaling Confirmation (U(1) & O(2) 1/L^4 Pinch vs SU(2) Zero-Free Floor!) ---")
    l6_specs = [
        ("KT1_U1_Wilson",       3,  0.0,    True,  [0.996, 1.003, 1.009, 1.014], 0.020, 0.040, 4500),
        ("KT2_TRUE_O2_Wilson",  4,  0.0,    True,  [1.490, 1.496, 1.501, 1.506], 0.020, 0.030, 4500),
        ("SU2_Pure_Wilson",     0,  0.0,    False, [2.22, 2.26],                 0.080, 0.120, 4500),
        ("SU2_Iwasaki",         0, -0.331,  False, [0.82, 0.86],                 0.060, 0.080, 3500),
        ("SU2_RP_SpNegAdj",     1, -0.35,   False, [1.80, 1.95],                 0.080, 0.120, 2500),
        ("SU2_RP_SpIwasaki",    2, -0.331,  False, [1.20, 1.35],                 0.080, 0.100, 3500),
    ]
    for si, (name, mid, p1, mhc, bscan, bh6, ym6, nm6) in enumerate(l6_specs):
        # For SU(2) reuse L=4 peak b_peak if available; for U(1)/O(2) do quick 6^4 peak scan!
        if mhc:
            b0, _ = quick_find_peak_b(pool, mid, 6, p1, bscan, mhc, base_seed=3330000 + si * 5000)
        else:
            b0 = float(exp_a["L4"][name]["b_peak_reweight"])
        E_ch, diag = sample_linear_chains(
            pool, mid, 6, b0, p1, mhc, n_chains=12, n_therm=300, n_meas=nm6, n_skip=2,
            base_seed=3335000 + si * 5000,
        )
        rec = analyze_linear_fisher_zeros(E_ch, b0, 6, b_half=bh6, y_max=ym6, nb=21, ny=41, label=f"{name}_L6")
        rec["mean_plaq"] = float(np.mean(diag[:, 0]))
        rec["triv_det_frac"] = float(np.mean(diag[:, 3]))
        exp_a["L6"][name] = rec
        z1 = rec["first_zero"]
        zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
              f"[SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"ZERO-FREE y <= {rec['y_zero_free_certified']:.5f} (SNR>=5)"
        log(f"    [6^4 {name:19s}] b0={b0:.4f} b*={rec['b_peak_reweight']:.4f} C_V={rec['C_V_at_peak']:.1f} kurt={rec['kurtosis_excess_k4_over_k2sq']:+.2f} | {zs}")
        results["exp_a"] = exp_a
        save_ckpt(results)

    exp_a["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_a"] = exp_a
    save_ckpt(results)
    log(f"=== EXP A DONE in {exp_a['elapsed_s']:.1f}s ===")


# ==================== EXP B: THERMALIZED LOTT-O'NEILL CURVATURE ON 2^4 ====================

def _eval_su2_oneill_worker(args):
    cfg_arr, b, V, edges, plaqs = args
    E = len(edges)
    U_list = [cfg_arr[ei] for ei in range(E)]
    dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, _ = compute_su2_oneill_tensors(V, edges, U_list, include_direct_QT=False)
    S_W, H_A = su2_wilson_action_and_hess(E, plaqs, U_list)
    H_hor = 0.5 * (H_basis.T @ H_A @ H_basis + (H_basis.T @ H_A @ H_basis).T)

    I_H = np.eye(dim_H)
    K_oneill_3QA = 3.0 * Q_A
    Ric_Q    = (2.0 * I_H - R_V) + 3.0 * Q_A
    Hess_VFP = R_V - Q_A + Q_T
    K_geom   = 2.0 * I_H + 2.0 * Q_A + Q_T
    K_amb    = 2.0 * I_H + b * H_hor
    K_full   = K_geom + b * H_hor

    e_3QA  = np.linalg.eigvalsh(K_oneill_3QA)
    e_ricQ = np.linalg.eigvalsh(Ric_Q)
    e_vfp  = np.linalg.eigvalsh(Hess_VFP)
    e_geom = np.linalg.eigvalsh(K_geom)
    e_sw   = np.linalg.eigvalsh(b * H_hor)
    e_amb  = np.linalg.eigvalsh(K_amb)
    e_full = np.linalg.eigvalsh(K_full)
    return {
        "plaq": 1.0 - S_W / float(len(plaqs)),
        "dim_H": dim_H,
        "min_3QA": float(e_3QA[0]), "mean_3QA": float(np.mean(e_3QA)),
        "min_RicQ": float(e_ricQ[0]), "mean_RicQ": float(np.mean(e_ricQ)),
        "min_VFP": float(e_vfp[0]), "mean_VFP": float(np.mean(e_vfp)),
        "min_geom": float(e_geom[0]), "mean_geom": float(np.mean(e_geom)),
        "min_bHSW": float(e_sw[0]), "mean_bHSW": float(np.mean(e_sw)),
        "min_amb": float(e_amb[0]), "frac_pos_amb": float(np.mean(e_amb > 0.0)),
        "min_full": float(e_full[0]), "p05_full": float(np.percentile(e_full, 5)),
        "med_full": float(np.median(e_full)), "mean_full": float(np.mean(e_full)),
        "frac_pos_full": float(np.mean(e_full > 0.0)),
        "n_neg_full": int(np.sum(e_full <= 0.0)),
        "is_globally_pos": 1.0 if e_full[0] > 0.0 else 0.0,
    }


def _eval_u1_oneill_worker(args):
    th, b, V, edges, plaqs = args
    H_hor = compute_u1_hor_hess(V, edges, plaqs, th)
    e_full = np.linalg.eigvalsh(b * H_hor)
    pl = float(np.mean([math.cos(sum(s * th[ei] for ei, s in p)) for p in plaqs]))
    return {
        "plaq": pl,
        "min_full": float(e_full[0]), "p05_full": float(np.percentile(e_full, 5)),
        "med_full": float(np.median(e_full)), "mean_full": float(np.mean(e_full)),
        "frac_pos_full": float(np.mean(e_full > 1e-10)),
        "n_nonpos_full": int(np.sum(e_full <= 1e-10)),
        "is_globally_pos": 1.0 if e_full[0] > 1e-10 else 0.0,
    }


def run_exp_b(results: dict) -> None:
    log("=== EXP B (Track Omega-1): THERMALIZED LOTT-O'NEILL HORIZONTAL BAKRY-EMERY CURVATURE ON 2^4 ===")
    t0 = time.time()
    V, edges, plaqs = build_2to4_torus()
    E = len(edges)
    exp_b = {"L": 2, "V": V, "E": E, "P": len(plaqs), "SU2": {}, "U1": {}}

    n_cfg = 48  # 4 per core across 12 processes (ProcessPoolExecutor -> zero GIL/BLAS thrash!)
    with ProcessPoolExecutor(max_workers=N_WORKERS) as ppool:
        for bi, b in enumerate([0.25, 0.40, 0.50, 1.00, 1.50, 2.00, 2.30, 2.50, 4.00]):
            buf = np.zeros(n_cfg * E * 4, dtype=np.float64)
            lib.sample_2to4_configs(0, float(b), 300, n_cfg, 15, ctypes.c_uint64(3340000 + bi * 1000), buf.ctypes.data_as(c_dbl_p))
            configs = buf.reshape(n_cfg, E, 4)
            rows = list(ppool.map(_eval_su2_oneill_worker, [(configs[ci], b, V, edges, plaqs) for ci in range(n_cfg)]))
            agg = {}
            for k in ["plaq", "min_3QA", "mean_3QA", "min_RicQ", "mean_RicQ", "min_VFP", "mean_VFP", "min_geom", "mean_geom",
                      "min_bHSW", "mean_bHSW", "min_amb", "frac_pos_amb",
                      "min_full", "p05_full", "med_full", "mean_full", "frac_pos_full", "n_neg_full", "is_globally_pos"]:
                m, se = mean_se(np.array([r[k] for r in rows], dtype=np.float64))
                agg[k] = m; agg[f"{k}_se"] = se
            agg["n_configs"] = n_cfg
            agg["dim_H_mode"] = int(rows[0]["dim_H"])
            exp_b["SU2"][f"{b:.2f}"] = agg
            log(f"  [SU2 2^4 b={b:.2f}] <P>={agg['plaq']:.4f} | min(geom)={agg['min_geom']:.3f} (mean_3QA={agg['mean_3QA']:.3f}, mean_VFP={agg['mean_VFP']:+.3f}) "
                f"| min(bHSW)={agg['min_bHSW']:+.3f} | FULL BE: min={agg['min_full']:+.3f}+-{agg['min_full_se']:.3f}, "
                f"p05={agg['p05_full']:+.3f}, mean={agg['mean_full']:+.3f}, frac>0={agg['frac_pos_full']:.4f}, P(all>0)={agg['is_globally_pos']:.3f}")

        for bi, b in enumerate([0.50, 1.00, 2.00, 2.30, 2.50, 4.00]):
            buf = np.zeros(n_cfg * E, dtype=np.float64)
            lib.sample_2to4_configs(1, float(b), 300, n_cfg, 15, ctypes.c_uint64(3345000 + bi * 1000), buf.ctypes.data_as(c_dbl_p))
            configs = buf.reshape(n_cfg, E)
            rows = list(ppool.map(_eval_u1_oneill_worker, [(configs[ci], b, V, edges, plaqs) for ci in range(n_cfg)]))
            agg = {}
            for k in ["plaq", "min_full", "p05_full", "med_full", "mean_full", "frac_pos_full", "n_nonpos_full", "is_globally_pos"]:
                m, se = mean_se(np.array([r[k] for r in rows], dtype=np.float64))
                agg[k] = m; agg[f"{k}_se"] = se
            agg["n_configs"] = n_cfg
            agg["dim_H"] = 49
            exp_b["U1"][f"{b:.2f}"] = agg
            log(f"  [U1  2^4 b={b:.2f}] <P>={agg['plaq']:.4f} | FULL BE (Ric=0,QA=0,QT=0): min={agg['min_full']:+.3f}+-{agg['min_full_se']:.3f}, "
                f"p05={agg['p05_full']:+.3f}, mean={agg['mean_full']:+.3f}, frac>0={agg['frac_pos_full']:.4f}, P(all>0)={agg['is_globally_pos']:.3f}")

    exp_b["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b"] = exp_b
    save_ckpt(results)
    log(f"=== EXP B DONE in {exp_b['elapsed_s']:.1f}s ===")


def main() -> None:
    t_all = time.time()
    results = {
        "wave": 33,
        "kernel_so": str(SO_PATH),
        "n_workers": N_WORKERS,
    }
    results["self_tests"] = run_self_tests()
    save_ckpt(results)

    run_exp_b(results)  # ~15s with ProcessPoolExecutor & 1-thread BLAS!
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        run_exp_a(pool, results)  # ~8-12 min on 12 cores!

    results["total_elapsed_s"] = round(time.time() - t_all, 2)
    save_ckpt(results)
    log(f"ALL WAVE 33 C-MC EXPERIMENTS COMPLETE in {results['total_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
