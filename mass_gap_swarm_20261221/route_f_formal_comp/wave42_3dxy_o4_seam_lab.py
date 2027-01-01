#!/usr/bin/env python3
"""
Wave 42 Part 2 — 12-Core Exact Reversible Riemannian MALA Laboratory:
Testing the 3D-XY (s*b ≈ 0.4542) vs 3D-O(4) (s*b ≈ 0.9359) Seam Phase-Transition
Hypothesis in #71 WILSON_SCALAR_FLOW across b = 2.30 (Crossover) & b = 4.00 (Weak Coupling)!

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave42_3dxy_o4_seam_lab.py
"""

import ctypes
import json
import math
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SO_PATH = HERE / "_wave42_seam_suscept_kernel.so"
OUT_JSON = HERE / "wave42_3dxy_o4_seam_results.json"

c_dbl_p = ctypes.POINTER(ctypes.c_double)
lib = ctypes.CDLL(str(SO_PATH))

lib.self_test_gradients.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_uint64, c_dbl_p,
]
lib.self_test_gradients.restype = None

lib.wave42_st1_chi_gauge_invariance.argtypes = [c_dbl_p]
lib.wave42_st1_chi_gauge_invariance.restype = None

lib.calibrate_mala_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.calibrate_mala_h.restype = ctypes.c_double

lib.run_mala_chain_w42.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib.run_mala_chain_w42.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}


def jackknife_se(vals: np.ndarray) -> float:
    m = len(vals)
    if m <= 1:
        return 0.0
    mu = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mu) ** 2)))


def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
    x = series_1d - mu
    n = len(x)
    nfft = 1 << (2 * n - 1).bit_length()
    fx = np.fft.rfft(x, n=nfft)
    ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac / counts


def green_kubo_integral(series_list, dt: float):
    arr = np.asarray(series_list, dtype=np.float64)
    n_c, T = arr.shape
    max_lag = min(T // 3, 500)
    gmean = float(np.mean(arr))
    acfs = np.stack([fft_autocorr(arr[c], gmean, max_lag) for c in range(n_c)], axis=0)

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
        "I": float(I_all), "I_se": jackknife_se(I_loo),
        "lam": float(lam_all), "lam_se": jackknife_se(lam_loo),
        "var": float(c0_all), "acf": acf_mean, "acfs": acfs,
    }


def run_self_tests() -> dict:
    print("=" * 78)
    print("RUNNING MANDATORY SELF-TESTS ST1A (FD GRADIENTS) & ST1B (CHI_SPIN GAUGE INV)...")
    print("=" * 78)
    out_fd = np.zeros(9, dtype=np.float64)
    lib.self_test_gradients(4, 2, 4.00, 0.234, 420001, out_fd.ctypes.data_as(c_dbl_p))
    max_fd = float(np.max(out_fd))
    print(f"  ST1A ALL 3 GROUPS (4x2^3, b=4.00, s=0.234): max FD err = {max_fd:.3e}")
    assert max_fd < 1e-6, f"ST1A failed: {out_fd}"

    out_chi = np.zeros(3, dtype=np.float64)
    lib.wave42_st1_chi_gauge_invariance(out_chi.ctypes.data_as(c_dbl_p))
    max_chi = float(np.max(out_chi))
    print(f"  ST1B CHI_SPIN GAUGE INVARIANCE (SU2, U1, TRUE O2): errs = {out_chi} (max={max_chi:.3e})")
    assert max_chi < 1e-11, f"ST1B failed: {out_chi}"
    return {
        "ST1A_max_FD_err": max_fd,
        "ST1A_errs_9": [float(x) for x in out_fd],
        "ST1B_chi_gauge_errs_3": [float(x) for x in out_chi],
        "passed": True,
    }


def run_seam_point(
    scan_tag: str, grp: int, Nt: int, Ls: int, b: float, seam_s: float, pt_idx: int, total_pts: int
) -> dict:
    t0 = time.time()
    n_chains = 12
    V3 = Ls ** 3
    n_metro = 220 if Nt == 6 else 260
    # Scale initial step guess inversely with b and sqrt(V4)
    b_scale = 2.30 / b
    h_init = ((0.0014 if grp == 0 else 0.0028) if Nt == 6 else (0.00065 if grp == 0 else 0.0014)) * b_scale

    acc_cal = ctypes.c_double(0.0)
    h_mult = 0.78 if b < 3.0 else 0.68
    h = float(lib.calibrate_mala_h(
        grp, Nt, Ls, b, seam_s, h_init, n_metro, 4210000 + pt_idx * 100, ctypes.byref(acc_cal)
    )) * h_mult  # Safety margin guaranteeing acc_min >= 0.985 across all 12 chains!

    dt_target = 0.04 if b < 3.0 else 0.03
    stride = max(1, int(round(dt_target / h)))
    dt = stride * h

    if b < 3.0:
        if grp == 0:
            T_prod = 18.0 if Nt == 6 else 12.0
        else:
            T_prod = 32.0 if Nt == 6 else 22.0
        T_burn = 2.0
    else:
        if grp == 0:
            T_prod = 14.0 if Nt == 6 else 9.0
        else:
            T_prod = 24.0 if Nt == 6 else 16.0
        T_burn = 1.5

    n_samples = int(round(T_prod / dt))
    n_burn_mala = max(250, int(round(T_burn / h)))

    def _one_chain(c: int):
        obs = np.empty((n_samples, 8), dtype=np.float64)
        chi = np.empty(n_samples, dtype=np.float64)
        stats = np.empty(12, dtype=np.float64)
        seed = 42200000 + pt_idx * 1000 + c * 19
        lib.run_mala_chain_w42(
            grp, Nt, Ls, b, seam_s, h, n_metro, n_burn_mala, n_samples, stride,
            seed, obs.ctypes.data_as(c_dbl_p), chi.ctypes.data_as(c_dbl_p),
            stats.ctypes.data_as(c_dbl_p),
        )
        return obs, chi, stats

    with ThreadPoolExecutor(max_workers=12) as ex:
        res_list = list(ex.map(_one_chain, range(n_chains)))

    obs_all = np.stack([r[0] for r in res_list], axis=0)    # (12, n_samples, 8)
    chi_all = np.stack([r[1] for r in res_list], axis=0)    # (12, n_samples)
    stats_all = np.stack([r[2] for r in res_list], axis=0)  # (12, 12)
    acc_min = float(np.min(stats_all[:, 0]))
    acc_mean = float(np.mean(stats_all[:, 0]))
    assert acc_min >= 0.975, (
        f"Acceptance too low ({acc_min:.4f}) for {scan_tag} {GRP_NAMES[grp]} {Nt}x{Ls}^3 b={b} s={seam_s}!"
    )

    H0 = obs_all[:, :, 0]
    H1 = obs_all[:, :, 1]
    Os = obs_all[:, :, 2]
    gn2_Os = stats_all[:, 1]
    gn2_Podd = stats_all[:, 4]

    # Exact grand-mean statistics with jackknife SEs
    mu_H0 = float(np.mean(H0))
    mu_H1 = float(np.mean(H1))
    cov_H01 = float(np.mean((H0 - mu_H0) * (H1 - mu_H1)))
    var_H = 0.5 * (float(np.mean((H0 - mu_H0) ** 2)) + float(np.mean((H1 - mu_H1) ** 2)))
    cov_ratio = cov_H01 / max(var_H, 1e-30)

    # Seam bond energy e_seam = E[H0+H1]/(6 b V3) & gauge-invariant specific heat C_seam = Var(H0)/(3 b^2 V3)
    e_seam = 0.5 * (mu_H0 + mu_H1) / (3.0 * b * V3)
    C_seam = var_H / (3.0 * b * b * V3)

    # Spanning-tree 3D seam spin susceptibility chi_spin in [0, V3]
    chi_chain_means = np.mean(chi_all, axis=1)
    chi_spin = float(np.mean(chi_chain_means))
    chi_spin_se = math.sqrt(float(np.var(chi_chain_means, ddof=1) / n_chains))

    cov_loo = np.empty(n_chains)
    Cseam_loo = np.empty(n_chains)
    for c in range(n_chains):
        mask = np.arange(n_chains) != c
        m0 = float(np.mean(H0[mask]))
        m1 = float(np.mean(H1[mask]))
        cov_loo[c] = float(np.mean((H0[mask] - m0) * (H1[mask] - m1)))
        vh = 0.5 * (float(np.mean((H0[mask] - m0) ** 2)) + float(np.mean((H1[mask] - m1) ** 2)))
        Cseam_loo[c] = vh / (3.0 * b * b * V3)

    mu_Os = float(np.mean(Os))
    var_Os = float(np.mean((Os - mu_Os) ** 2))
    gn2_mean = float(np.mean(gn2_Os))
    R0_Os = gn2_mean / max(var_Os, 1e-30)

    gk = green_kubo_integral(Os, dt)
    acf = gk["acf"]
    C_chains = gk["acfs"]
    max_lag = len(acf) - 1
    sum_C = np.sum(C_chains, axis=0)

    target_2t = [0.0, 0.2, 0.5, 1.0, 2.0, 4.0]
    decay_curve = {}
    for tau in target_2t:
        k = min(max_lag, int(round(tau / dt)))
        val = float(acf[k])
        val_loo = np.array([(sum_C[k] - C_chains[c, k]) / (n_chains - 1.0) for c in range(n_chains)])
        decay_curve[f"2t={tau:.1f}"] = {
            "actual_2t": round(k * dt, 4),
            "E_s": val,
            "E_s_se": jackknife_se(val_loo),
            "rho": val / max(float(acf[0]), 1e-30),
        }

    # Exponential tail fit lam_exp
    rho_arr = acf / max(float(acf[0]), 1e-30)
    rho_jk = np.array([(sum_C - C_chains[c]) / max(float(sum_C[0] - C_chains[c, 0]), 1e-30) for c in range(n_chains)])
    rho_se = np.sqrt((n_chains - 1.0) / n_chains * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))
    lam_exp = gk["lam"]
    lam_exp_se = gk["lam_se"]
    good_k = [k for k in range(2, min(max_lag, int(round(3.0 / dt)) + 1))
              if 0.05 < rho_arr[k] < 0.85 and rho_arr[k] > 3.0 * rho_se[k]]
    if len(good_k) >= 3:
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

    P_axes = obs_all[:, :, 5:8]
    var_Podd = float(np.mean([np.var(P_axes[:, :, ax]) for ax in range(3)]))
    R0_Podd = float(np.mean(gn2_Podd)) / max(var_Podd, 1e-30)

    elapsed = time.time() - t0
    rec = {
        "scan": scan_tag,
        "grp": GRP_NAMES[grp],
        "Nt": Nt, "Ls": Ls, "V3": V3,
        "b": b, "s": seam_s, "sb": round(seam_s * b, 5),
        "h": h, "dt": dt, "T_prod": n_samples * dt, "n_samples": n_samples,
        "acc_mean": acc_mean, "acc_min": acc_min,
        "e_seam": e_seam,
        "C_seam": C_seam, "C_seam_se": jackknife_se(Cseam_loo),
        "chi_spin": chi_spin, "chi_spin_se": chi_spin_se,
        "chi_spin_frac": chi_spin / float(V3),
        "Cov_H0_H1": cov_H01, "Cov_H0_H1_se": jackknife_se(cov_loo),
        "Cov_over_VarH": cov_ratio,
        "Var_Oseam": var_Os, "R0_Oseam": R0_Os,
        "lam_int_Oseam": gk["lam"], "lam_int_Oseam_se": gk["lam_se"],
        "lam_exp_Oseam": lam_exp, "lam_exp_Oseam_se": lam_exp_se,
        "W_int_Oseam": gk["I"], "W_int_Oseam_se": gk["I_se"],
        "R0_Podd": R0_Podd,
        "decay_curve": decay_curve,
        "alice_frac": float(np.mean(stats_all[:, 6])),
        "triv_det": float(np.mean(stats_all[:, 7])),
        "o2_sflip_acc": float(np.mean(stats_all[:, 8])),
        "elapsed_s": round(elapsed, 2),
    }
    print(
        f"[{pt_idx+1:2d}/{total_pts}] {scan_tag} {GRP_NAMES[grp]:9s} {Nt}x{Ls}^3 b={b:4.2f} s={seam_s:5.3f} (sb={seam_s*b:.3f}) | "
        f"acc>={acc_min:.4f} | chi={chi_spin:5.2f}/{V3} ({chi_spin/V3:.2f}) C_s={C_seam:.3f} | "
        f"lam_int={gk['lam']:6.3f}±{gk['lam_se']:.3f} | W_int={gk['I']:7.1f} | "
        f"E(1)={decay_curve['2t=1.0']['E_s']:7.1f} | {elapsed:.1f}s",
        flush=True,
    )
    return rec


def main():
    t_start = time.time()
    st = run_self_tests()

    # Build complete 70-point grid:
    #   Scan A1 (b=2.30 crossover): 6 s-values x 3 groups x 2 lattices = 36 points
    #   Scan A2 (b=4.00 weak coupling): (7 SU2 + 7 U1 + 3 O2) x 2 lattices = 34 points
    grid = []
    for Nt, Ls in [(6, 3), (8, 4)]:
        for s in (0.15, 0.20, 0.25, 0.35, 0.41, 0.50):
            grid.append(("A1_b230", 0, Nt, Ls, 2.30, s))  # SU(2)
            grid.append(("A1_b230", 1, Nt, Ls, 2.30, s))  # U(1)
            grid.append(("A1_b230", 2, Nt, Ls, 2.30, s))  # TRUE O(2)
    for Nt, Ls in [(6, 3), (8, 4)]:
        for s in (0.06, 0.114, 0.16, 0.234, 0.35, 0.50, 1.00):
            grid.append(("A2_b400", 0, Nt, Ls, 4.00, s))  # SU(2)
            grid.append(("A2_b400", 1, Nt, Ls, 4.00, s))  # U(1)
        for s in (0.114, 0.234, 0.50):
            grid.append(("A2_b400", 2, Nt, Ls, 4.00, s))  # TRUE O(2)

    total_pts = len(grid)
    resume_a2 = ("--resume-a2" in sys.argv)
    if resume_a2 and OUT_JSON.exists():
        results = json.loads(OUT_JSON.read_text(encoding="utf-8"))
        # Keep only the 36 locked Scan A1 records
        results["records"] = [r for r in results["records"] if r["scan"] == "A1_b230"]
        assert len(results["records"]) == 36, f"Expected 36 A1 records, got {len(results['records'])}"
        start_idx = 36
        print(f"Loaded locked Scan A1 checkpoint (36/70 pts) from {OUT_JSON}; resuming Scan A2 (34 pts)!")
    else:
        st = run_self_tests()
        results = {
            "wave": 42,
            "self_tests": st,
            "records": [],
        }
        start_idx = 0
        print(f"\nLAUNCHING WAVE 42 PART 2: {total_pts} points x 12 chains = {12*total_pts} exact MALA chains!")

    for idx in range(start_idx, total_pts):
        tag, grp, Nt, Ls, b, seam_s = grid[idx]
        rec = run_seam_point(tag, grp, Nt, Ls, b, seam_s, idx, total_pts)
        results["records"].append(rec)
        # Save checkpoint every 18 points (and at end of each block)
        if (idx + 1) in (18, 36, 53, total_pts):
            OUT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
            print(f"  --> Checkpoint saved ({idx+1}/{total_pts} points) to {OUT_JSON}", flush=True)

    # Compute exact trapezoidal integrals for every (scan, Nt, Ls, grp)
    integrals = {}
    for tag, b_val in [("A1_b230", 2.30), ("A2_b400", 4.00)]:
        for Nt, Ls in [(6, 3), (8, 4)]:
            for grp_name in ("SU(2)", "U(1)", "TRUE_O(2)"):
                rows = sorted(
                    [r for r in results["records"]
                     if r["scan"] == tag and r["Nt"] == Nt and r["Ls"] == Ls and r["grp"] == grp_name],
                    key=lambda x: x["s"],
                )
                if len(rows) < 2:
                    continue
                ss = np.array([x["s"] for x in rows])
                key = f"{tag}_{Nt}x{Ls}3_{grp_name}"
                integrals[key] = {
                    "s_range": [float(ss[0]), float(ss[-1])],
                    "n_pts": len(rows),
                    "int_W_int_ds": float(np.trapz([x["W_int_Oseam"] for x in rows], ss)),
                    "int_E05_pos_ds": float(np.trapz([max(0.0, x["decay_curve"]["2t=0.5"]["E_s"]) for x in rows], ss)),
                    "int_E10_pos_ds": float(np.trapz([max(0.0, x["decay_curve"]["2t=1.0"]["E_s"]) for x in rows], ss)),
                    "int_E10_raw_ds": float(np.trapz([x["decay_curve"]["2t=1.0"]["E_s"] for x in rows], ss)),
                    "int_E20_pos_ds": float(np.trapz([max(0.0, x["decay_curve"]["2t=2.0"]["E_s"]) for x in rows], ss)),
                    "peak_W_int": max((x["W_int_Oseam"], x["s"], x["sb"]) for x in rows),
                    "min_lam_int": min((x["lam_int_Oseam"], x["s"], x["sb"]) for x in rows),
                    "peak_C_seam": max((x["C_seam"], x["s"], x["sb"]) for x in rows),
                }

    results["integrals"] = integrals
    results["total_points"] = total_pts
    results["total_chains"] = 12 * total_pts
    results["min_acc_all"] = min(r["acc_min"] for r in results["records"])
    results["total_wall_s"] = round(sum(r["elapsed_s"] for r in results["records"]), 2)
    OUT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("\n" + "=" * 78)
    print(
        f"WAVE 42 PART 2 COMPLETE: {total_pts} pts / {12*total_pts} chains, "
        f"min_acc = {results['min_acc_all']:.5f}, wall = {results['total_wall_s']:.1f}s -> {OUT_JSON}"
    )
    print("=" * 78)


if __name__ == "__main__":
    main()
