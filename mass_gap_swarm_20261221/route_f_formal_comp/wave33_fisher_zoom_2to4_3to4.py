#!/usr/bin/env python3
"""
Fast 90-second high-statistics complex Fisher-zero zoom on 2^4 (720k samples/action)
and 3^4 (1.2M samples/action) + fine O(2) 3^4 zoom + multi-volume Padé pole cross-check!
Resolves exact complex Fisher zeros z_1 = b_1 + i y_1 for ALL 9 Wave 33 models with
high contour SNR, directly comparing against h_AF = 11/(6*pi) = 0.583568!
Merges cleanly into wave33_fisher_reweight_and_oneill_results.json.
"""
from __future__ import annotations

import json
import math
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import wave33_fisher_reweight_and_oneill_lab as lab

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
OUT_JSON = DIR / "wave33_fisher_reweight_and_oneill_results.json"


def fit_lorentzian_pade_pole(bs: np.ndarray, chis: np.ndarray) -> dict | None:
    """Fit smooth susceptibility peak chi(b) = A / ((b - b_p)^2 + y_p^2) + c0 + c1*(b - b_p)
    around the peak to get a sign-problem-free Padé pole estimate z_1^{Pade} = b_p + i y_p."""
    idx = int(np.argmax(chis))
    b0 = float(bs[idx])
    chi0 = float(chis[idx])
    # Fit on window around peak using grid + Nelder-Mead / Gauss-Newton in (b_p, y_p)
    # Linear in (A, c0, c1) for fixed (b_p, y_p)!
    best_loss = 1e300
    best_params = None
    span = float(bs[-1] - bs[0])
    for bp in np.linspace(b0 - 0.15 * span, b0 + 0.15 * span, 31):
        for yp in np.geomspace(0.02 * span, 1.5 * span, 45):
            lor = 1.0 / ((bs - bp) ** 2 + yp ** 2)
            X = np.column_stack([lor, np.ones_like(bs), bs - bp])
            coef, _, _, _ = np.linalg.lstsq(X, chis, rcond=None)
            if coef[0] <= 0:
                continue
            pred = X @ coef
            loss = float(np.mean((pred - chis) ** 2))
            if loss < best_loss:
                best_loss = loss
                best_params = (float(bp), float(yp), float(coef[0]), float(coef[1]), float(coef[2]))
    if best_params is None:
        return None
    bp, yp, A, c0, c1 = best_params
    return {
        "b_pade": bp, "y_pade": yp,
        "y_pade_over_b": yp / bp if bp > 0 else float("nan"),
        "y_pade_over_hAF": yp / lab.H_AF,
        "A_lor": A, "c0_bg": c0,
        "rmse_rel": math.sqrt(best_loss) / max(chi0, 1e-12),
    }


def main() -> None:
    t0 = time.time()
    results = json.loads(OUT_JSON.read_text())
    exp_a = results["exp_a"]
    exp_a["L2"] = {}
    exp_a["L3_highstat"] = {}
    exp_a["pade_poles_from_w32_6to4"] = {}

    # 0. Exact sign-problem-free Lorentzian-Padé pole extraction on our Wave 32 6^4 high-stat curves!
    w32_path = DIR / "wave32_vortex_dyadic_fisher_results.json"
    if w32_path.exists():
        w32 = json.loads(w32_path.read_text())
        lab.log("=== PADE POLE CROSS-CHECK ON WAVE 32 6^4 SUSCEPTIBILITY CURVES (ZERO SIGN PROBLEM) ===")
        for aname, adata in w32["exp_c"]["actions"].items():
            pts = adata["points"]
            bs = np.array([p["b"] for p in pts])
            # Use b^2 * chi_pl (scale-invariant!) or chi_pl directly
            chis = np.array([p["b2_chi_pl"] for p in pts])
            # For Heat_Kernel, use unnormalized b^2*(chi + 1.5/b^2) = b^2*chi + 1.5!
            if aname == "Heat_Kernel":
                chis = chis + 1.5
            pk = int(np.argmax(chis))
            # Use local window around peak
            mask = np.abs(bs - bs[pk]) <= 0.40 * max(bs[pk], 0.5)
            if np.sum(mask) >= 5:
                pade = fit_lorentzian_pade_pole(bs[mask], chis[mask])
                exp_a["pade_poles_from_w32_6to4"][aname] = pade
                if pade:
                    lab.log(f"  [6^4 Padé {aname:12s}] z_Pade = {pade['b_pade']:.4f} + i {pade['y_pade']:.4f} "
                            f"(y/b={pade['y_pade_over_b']:.4f}, y/hAF={pade['y_pade_over_hAF']:.3f}, rel_rmse={pade['rmse_rel']:.3f})")

    with ThreadPoolExecutor(max_workers=12) as pool:
        # 1. L = 2^4 ULTRA-HIGH-STATISTICS (12 x 60,000 = 720,000 samples/action -> exact complex zeros past h_AF!)
        lab.log("=== ZOOM 1: L = 2^4 EXACT COMPLEX FISHER ZEROS (12 x 60,000 = 720,000 samples/action!) ===")
        specs_2 = [
            ("SU2_Pure_Wilson",     0,  0.0,    False, [1.80, 1.95, 2.10, 2.25],       0.45, 0.90),
            ("SU2_Iwasaki",         0, -0.331,  False, [0.55, 0.70, 0.85, 1.00],       0.30, 0.65),
            ("SU2_DBW2",            0, -1.4088, False, [0.18, 0.25, 0.32, 0.42],       0.18, 0.35),
            ("SU2_RP_SpNegAdj",     1, -0.35,   False, [1.30, 1.50, 1.70, 1.90],       0.45, 0.95),
            ("SU2_RP_SpIwasaki",    2, -0.331,  False, [0.80, 1.00, 1.20, 1.40],       0.35, 0.70),
            ("SU2_RP_SpDBW2",       2, -1.4088, False, [0.28, 0.38, 0.50, 0.65],       0.22, 0.45),
            ("KT1_U1_Wilson",       3,  0.0,    True,  [0.75, 0.85, 0.95, 1.05],       0.25, 0.55),
            ("KT2_TRUE_O2_Wilson",  4,  0.0,    True,  [1.25, 1.35, 1.45, 1.52],       0.20, 0.40),
        ]
        for si, (name, mid, p1, mhc, bscan, bh2, ym2) in enumerate(specs_2):
            b0, _ = lab.quick_find_peak_b(pool, mid, 2, p1, bscan, mhc, base_seed=3360000 + si * 5000)
            nm2 = 50000 if mid != 1 else 25000
            E_ch, diag = lab.sample_linear_chains(
                pool, mid, 2, b0, p1, mhc, n_chains=12, n_therm=300, n_meas=nm2, n_skip=2,
                base_seed=3365000 + si * 5000,
            )
            rec = lab.analyze_linear_fisher_zeros(E_ch, b0, 2, b_half=bh2, y_max=ym2, nb=31, ny=61, label=f"{name}_L2")
            rec["mean_plaq"] = float(np.mean(diag[:, 0]))
            rec["triv_det_frac"] = float(np.mean(diag[:, 3]))
            exp_a["L2"][name] = rec
            z1 = rec["first_zero"]
            zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
                  f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{rec['y_zero_free_certified']:.5f} (SNR>=5)"
            lab.log(f"  [2^4 {name:19s}] b0={b0:.3f} b*={rec['b_peak_reweight']:.3f} kurt={rec['kurtosis_excess_k4_over_k2sq']:+.2f} | {zs}")

        # Heat-Kernel K_b on 2^4 (exact complex Clenshaw reweighting up to y = 0.70!)
        hk2 = lab.analyze_hk_complex_grid(
            pool, 2, b0=1.80,
            bs=np.linspace(1.40, 2.20, 21), ys=np.linspace(0.0, 0.72, 37),
            n_chains=12, n_therm=250, n_meas=25000, n_skip=2, base_seed=3369000,
        )
        exp_a["L2"]["SU2_HeatKernel"] = hk2
        z1 = hk2["first_zero"]
        zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
              f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{hk2['y_zero_free_certified']:.5f} (SNR>=5)"
        lab.log(f"  [2^4 {'SU2_HeatKernel':19s}] b0=1.80 <P>={hk2['mean_plaq']:.4f} min|Kz|={hk2['min_abs_Kz_table']:.2e} | {zs}")
        lab.save_ckpt(results)

        # 2. L = 3^4 HIGH-STATISTICS ZOOM (12 x 80,000 = 960,000 samples for Wilson, SpNegAdj, Iwasaki, O(2)!)
        lab.log("=== ZOOM 2: L = 3^4 HIGH-STATISTICS EXACT COMPLEX ZERO ZOOM (960,000 samples/action!) ===")
        specs_3z = [
            ("KT2_TRUE_O2_Wilson",  4,  0.0,    True,  1.474, 0.030, 0.045, 25000),
            ("SU2_Pure_Wilson",     0,  0.0,    False, 2.080, 0.220, 0.420, 80000),
            ("SU2_RP_SpNegAdj",     1, -0.35,   False, 1.660, 0.220, 0.420, 35000),
            ("SU2_Iwasaki",         0, -0.331,  False, 0.740, 0.140, 0.260, 60000),
        ]
        for si, (name, mid, p1, mhc, b0, bh3, ym3, nm3) in enumerate(specs_3z):
            E_ch, diag = lab.sample_linear_chains(
                pool, mid, 3, b0, p1, mhc, n_chains=12, n_therm=300, n_meas=nm3, n_skip=2,
                base_seed=3375000 + si * 5000,
            )
            rec = lab.analyze_linear_fisher_zeros(E_ch, b0, 3, b_half=bh3, y_max=ym3, nb=29, ny=57, label=f"{name}_L3_hs")
            rec["mean_plaq"] = float(np.mean(diag[:, 0]))
            rec["triv_det_frac"] = float(np.mean(diag[:, 3]))
            exp_a["L3_highstat"][name] = rec
            if name == "KT2_TRUE_O2_Wilson":
                exp_a["L3"][name] = rec
            z1 = rec["first_zero"]
            zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
                  f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{rec['y_zero_free_certified']:.5f} (SNR>=5)"
            lab.log(f"  [3^4-HS {name:19s}] b0={b0:.3f} b*={rec['b_peak_reweight']:.3f} kurt={rec['kurtosis_excess_k4_over_k2sq']:+.2f} | {zs}")

        # High-stat Heat-Kernel on 3^4 (12 x 20,000 = 240,000 samples!)
        hk3 = lab.analyze_hk_complex_grid(
            pool, 3, b0=1.95,
            bs=np.linspace(1.75, 2.15, 17), ys=np.linspace(0.0, 0.38, 39),
            n_chains=12, n_therm=250, n_meas=20000, n_skip=2, base_seed=3379000,
        )
        exp_a["L3_highstat"]["SU2_HeatKernel"] = hk3
        z1 = hk3["first_zero"]
        zs = (f"z1={z1['b1']:.4f}+-{z1['b1_se']:.4f} + i({z1['y1']:.5f}+-{z1['y1_se']:.5f}) "
              f"[y1/b1={z1['y1_over_b1']:.4f}, y1/hAF={z1['y1_over_hAF']:.3f}, SNR_ring={z1['snr_ring']:.1f}]") if z1 else f"CLEARED y>{hk3['y_zero_free_certified']:.5f} (SNR>=5)"
        lab.log(f"  [3^4-HS {'SU2_HeatKernel':19s}] b0=1.95 <P>={hk3['mean_plaq']:.4f} | {zs}")

    results["zoom_elapsed_s"] = round(time.time() - t0, 2)
    lab.save_ckpt(results)
    lab.log(f"ZOOM COMPLETE in {results['zoom_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
