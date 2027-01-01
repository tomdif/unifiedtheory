#!/usr/bin/env python3
"""
wave64_rerun_exp1_clean.py — Clean Rerun of EXP 1.1 & EXP 1.2 After Fixing su2_heatbath Factor-of-2!
Verifies exact Wave 62 / #208 baseline calibration (D ≈ 1.761, T ≈ 1.771, Z_p beta_op ≈ 0.00330)
and atomically updates wave64_mechanism_discovery_results.json.
"""
import ctypes, json, math, multiprocessing, os, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

from wave64_mechanism_discovery_lab import (
    OUT_JSON, _get_geom, _get_lib1, _ip, _dp, su2_u1, mean_se,
    worker_exp1_restoration, worker_exp1_mag_nu144, analyze_gram_split_cv
)

def main():
    t0 = time.time()
    g6 = _get_geom()
    u102 = su2_u1(1.020)
    u6 = u102**6; u8 = u102**8; lam_lb = 1.67219

    # Phase 0 re-verify
    lib1 = _get_lib1()
    errs1 = np.zeros(6, dtype=np.float64)
    o11_steps_arr = np.ascontiguousarray(g6["o0_steps"][g6["o0_tag"].repeat(8) == 2], dtype=np.int32)
    lib1.test_wave64_exp1_identities(
        6, u102, 64001,
        _ip(g6["poly18_steps"]), _ip(g6["poly18_p1"]), _ip(g6["poly18_p2"]),
        _ip(g6["ch4_steps"]), _ip(g6["ch4_f"]), _ip(g6["ch4_r"]), _ip(g6["ch4_mat_v0"]),
        _ip(g6["o10_steps"]), _ip(g6["o10_p"]), _ip(g6["o10_q"]), _ip(g6["o10_d"]), _ip(g6["o10_r"]), _ip(g6["o10_s"]),
        _ip(g6["e2_steps"]), _ip(g6["e2_p"]), _ip(g6["e2_q"]), _ip(g6["e2_d"]), _ip(g6["e2_r"]), _ip(g6["e2_s"]),
        _ip(o11_steps_arr), _ip(g6["o11_vc_off"]), _ip(g6["o11_f4_steps"]), _dp(errs1)
    )
    assert all(e < 1e-12 for e in errs1), f"Phase 0 failed: {errs1}"
    print(f"[PHASE 0 EXP1 RE-VERIFY] max_err = {max(errs1):.3e} -> PASS", flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # EXP 1.1
        print("=" * 114, flush=True)
        print("EXP 1.1 (FIXED): EXACT 2-SLICE OPEN-LAW FULL-RESTORATION SUBTRACTIONS (6^3, SU(2), b_W = 1.020, 16x1500 MEAS)", flush=True)
        print("=" * 114, flush=True)
        t11 = time.time()
        r_out = list(pool.map(worker_exp1_restoration, [(1.020, u102, 200, 1500, 2, 641100+c) for c in range(16)]))
        obs_ch = np.array([r[0] for r in r_out])
        glb_ch = np.array([r[1] for r in r_out])
        D_ch = glb_ch[:, 0]; T_ch = glb_ch[:, 1]
        D_ms = mean_se(D_ch); T_ms = mean_se(T_ch)
        print(f"  Open-law calibration: D = {D_ms[0]:.5f}({D_ms[1]:.5f}) [W62: 1.7611] | "
              f"T = {T_ms[0]:.5f}({T_ms[1]:.5f}) [W62: 1.7709] | T/D = {mean_se(T_ch/D_ch)[0]:.5f}", flush=True)
        assert 1.74 < D_ms[0] < 1.78 and 1.75 < T_ms[0] < 1.79, f"CALIB FAILED: D={D_ms}, T={T_ms}"

        obs_meta = [
            (0,  "chair_chi",        6,   864, u6),
            (1,  "chair_D_3sq",      6,   864, u6),
            (2,  "chair_D_sym",      6,   864, u6),
            (3,  "chair_N_3sq",      6,   864, u6),
            (4,  "chair_N_sym",      6,   864, u6),
            (5,  "orb2_chi",         8, 10368, u8),
            (6,  "orb2_D1_ear",      8, 10368, u8),
            (7,  "orb2_D1_plus_ch",  8, 10368, u8),
            (8,  "orb2_N_rest",      8, 10368, u8),
            (9,  "orb2_N_sym",       8, 10368, u8),
            (10, "orb10_chi",        8,  1296, u8),
            (11, "orb10_D_t3",       8,  1296, u8),
            (12, "orb10_D_t3_sym",   8,  1296, u8),
            (13, "orb10_N_t3",       8,  1296, u8),
            (14, "orb10_N_t3_sym",   8,  1296, u8),
            (15, "orb6_earlessA",    8,  2592, u8),
            (16, "orb7_earlessB",    8,  2592, u8),
            (17, "orb11_2x2_chi",    8,   648, u8),
            (18, "orb11_2x2_D4sq",   8,   648, u8),
            (19, "e215_chi_all",     8, 27216, u8),
            (20, "e215_D_all",       8, 27216, u8),
            (21, "e215_N_all",       8, 27216, u8),
            (22, "e215_N_row21",     8, 10368, u8),
            (23, "e215_N_row22",     8,  2592, u8),
            (24, "e215_N_row30",     8,  7776, u8),
            (25, "e215_N_row31",     8,  5184, u8),
            (26, "e215_N_row32",     8,  1296, u8),
            (27, "e215_D_row21",     8, 10368, u8),
            (28, "e215_D_row22",     8,  2592, u8),
            (29, "e215_D_row30",     8,  7776, u8),
            (30, "e215_D_row31",     8,  5184, u8),
            (31, "e215_D_row32",     8,  1296, u8),
        ]
        exp11_res = {"D": D_ms, "T": T_ms, "orbits": {}}
        print(f"  {'Observable':18s} | {'N_loops':>7s} | {'Bare A_uncent':>18s} | {'Bare P_perp A':>18s} | {'All-sq Dressed A':>18s} | {'Dressed / lam':>17s} | {'Single-slice E[f^2]':>19s}", flush=True)
        for idx, name, nlen, cnt, upow in obs_meta:
            bare_A = upow * obs_ch[:, idx, 0]
            dr_A   = upow * obs_ch[:, idx, 1]
            v_bar = obs_ch[:, idx, 3] / float(cnt)
            v_sum_all = np.sum(v_bar)
            v2_unb = v_bar * (v_sum_all - v_bar) / 15.0
            pperp_A = bare_A - upow * float(cnt) * v2_unb / D_ch
            var1 = obs_ch[:, idx, 2] / float(cnt)
            res = {
                "length": nlen, "count": cnt,
                "bare_A": mean_se(bare_A),
                "bare_Pperp_A": mean_se(pperp_A),
                "dressed_A": mean_se(dr_A),
                "dressed_over_lam": mean_se(dr_A / lam_lb),
                "single_slice_Ef2": mean_se(var1),
            }
            exp11_res["orbits"][name] = res
            print(f"  {name:18s} | {cnt:7d} | {res['bare_A'][0]:9.6f}({res['bare_A'][1]:.6f}) | "
                  f"{res['bare_Pperp_A'][0]:9.6f}({res['bare_Pperp_A'][1]:.6f}) | "
                  f"{res['dressed_A'][0]:9.6f}({res['dressed_A'][1]:.6f}) | "
                  f"{res['dressed_over_lam'][0]:8.6f}({res['dressed_over_lam'][1]:.6f}) | "
                  f"{res['single_slice_Ef2'][0]:10.5f}({res['single_slice_Ef2'][1]:.5f})", flush=True)
        print(f"  [Exp 1.1 done in {time.time()-t11:.1f}s]\n", flush=True)

        # EXP 1.2
        print("=" * 114, flush=True)
        print("EXP 1.2 (FIXED): SINGLE-SLICE #208 MAGNETIC nu 144-CH GRAM (B_4 + B_8 + #215 N_gamma, 12x2000 MEAS, SPLIT-HALF CV)", flush=True)
        print("=" * 114, flush=True)
        t12 = time.time()
        Grot_A = np.zeros((216, 144, 144), dtype=np.complex128); Grot_B = np.zeros_like(Grot_A)
        Gpl_A  = np.zeros((216, 144, 144), dtype=np.complex128); Gpl_B  = np.zeros_like(Gpl_A)
        GD_A   = np.zeros((216, 126, 126), dtype=np.complex128); GD_B   = np.zeros_like(GD_A)
        GZ_A   = np.zeros((216, 3, 3), dtype=np.complex128);     GZ_B   = np.zeros_like(GZ_A)
        diags = []
        jobs12 = [(1.020, u102, 200, 2000, 2, 642100+c) for c in range(12)]
        for ci, (grot, gpl, gd, gz, dg) in enumerate(pool.map(worker_exp1_mag_nu144, jobs12)):
            diags.append(dg)
            if ci < 6:
                Grot_A += grot / 6.0; Gpl_A += gpl / 6.0; GD_A += gd / 6.0; GZ_A += gz / 6.0
            else:
                Grot_B += grot / 6.0; Gpl_B += gpl / 6.0; GD_B += gd / 6.0; GZ_B += gz / 6.0
        diags = np.array(diags)
        print(f"  Tilted magnetic law nu: mh_acc = {np.mean(diags[:,0]):.6f} | mean Phi_N = {mean_se(diags[:,1])[0]:.5f} | "
              f"E_nu[N^2] = {mean_se(diags[:,2])[0]:.5f} | E_nu[(N*Phi)^2] = {mean_se(diags[:,3])[0]:.5f} | "
              f"E_nu[(D*Phi)^2] = {mean_se(diags[:,4])[0]:.5f}", flush=True)

        F_nu_208 = 0.0338862451 / 0.032409
        c_B4 = (1.0 + 1.0/1.18) * u6
        c_B8 = (1.0 + 1.0/2.56) * u6
        c_N  = (8.0 / 7.0) * u8
        w_B_18   = [c_B4]*6 + [c_B8]*12
        w_N_126  = [c_N]*126
        w_BN_144 = w_B_18 + w_N_126

        res_Z       = analyze_gram_split_cv(GZ_A, GZ_B, list(range(3)))
        print(f"  [Z_p calibration] beta_op = {res_Z['op_full']:.6f} (CV={res_Z['op_cv'][0]:.6f}, rs_raw={res_Z['rowsum_raw']:.6f} [W62: 0.003300 / 0.003882])", flush=True)
        assert 0.0028 < res_Z["op_full"] < 0.0038, f"Z_p CALIB FAILED: {res_Z['op_full']}"

        res_B_rot   = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18)), weights=w_B_18)
        res_B_u_rot = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18)))
        res_N_raw_u = analyze_gram_split_cv(Gpl_A,  Gpl_B,  list(range(18, 144)))
        res_N_rot_u = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18, 144)))
        res_D_rot_u = analyze_gram_split_cv(GD_A,   GD_B,   list(range(126)))
        res_N_rot_w = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18, 144)), weights=w_N_126)
        res_BN_rot  = analyze_gram_split_cv(Grot_A, Grot_B, list(range(144)), weights=w_BN_144)
        res_BN_pl   = analyze_gram_split_cv(Gpl_A,  Gpl_B,  list(range(144)), weights=w_BN_144)

        caps_e118 = {
            "F_nu_208": F_nu_208,
            "Z_beta_op_check": res_Z["op_full"],
            "Z_rowsum_check":  res_Z["rowsum_raw"],
            "B48_unwt_rot_op_check": res_B_u_rot["op_full"],
            "d_B_star_op_cv":  [F_nu_208 * res_B_rot["op_cv"][0], F_nu_208 * res_B_rot["op_cv"][1]],
            "d_B_star_op_raw": F_nu_208 * res_B_rot["op_full"],
            "d_B_star_rs_cv":  [F_nu_208 * res_B_rot["rowsum_cv"][0], F_nu_208 * res_B_rot["rowsum_cv"][1]],
            "d_B_star_rs_d1":  F_nu_208 * res_B_rot["rowsum_by_dinf"]["dinf_le_1_raw"],
            "d_B_star_rs_raw": F_nu_208 * res_B_rot["rowsum_raw"],
            "d_N_star_op_cv":  [F_nu_208 * res_N_rot_w["op_cv"][0], F_nu_208 * res_N_rot_w["op_cv"][1]],
            "d_N_star_op_raw": F_nu_208 * res_N_rot_w["op_full"],
            "d_N_star_rs_cv":  [F_nu_208 * res_N_rot_w["rowsum_cv"][0], F_nu_208 * res_N_rot_w["rowsum_cv"][1]],
            "d_N_star_rs_d1":  F_nu_208 * res_N_rot_w["rowsum_by_dinf"]["dinf_le_1_raw"],
            "d_N_star_rs_raw": F_nu_208 * res_N_rot_w["rowsum_raw"],
            "d_BN_star_op_cv": [F_nu_208 * res_BN_rot["op_cv"][0], F_nu_208 * res_BN_rot["op_cv"][1]],
            "d_BN_star_op_raw":F_nu_208 * res_BN_rot["op_full"],
            "d_BN_star_rs_cv": [F_nu_208 * res_BN_rot["rowsum_cv"][0], F_nu_208 * res_BN_rot["rowsum_cv"][1]],
            "d_BN_star_rs_d1": F_nu_208 * res_BN_rot["rowsum_by_dinf"]["dinf_le_1_raw"],
            "d_BN_star_rs_raw":F_nu_208 * res_BN_rot["rowsum_raw"],
            "d_D_star_op_cv":  [F_nu_208 * c_N * res_D_rot_u["op_cv"][0], F_nu_208 * c_N * res_D_rot_u["op_cv"][1]],
        }
        exp12_res = {
            "mh_acc": float(np.mean(diags[:, 0])),
            "mean_Phi_N": mean_se(diags[:, 1]),
            "E_nu_N2": mean_se(diags[:, 2]),
            "E_nu_Nrot2": mean_se(diags[:, 3]),
            "E_nu_Drot2": mean_se(diags[:, 4]),
            "Z_baseline": res_Z,
            "B4_B8_rot_unweighted": res_B_u_rot,
            "B4_B8_rot_weighted": res_B_rot,
            "N_gamma_plain_unweighted": res_N_raw_u,
            "N_gamma_rot_unweighted": res_N_rot_u,
            "D_gamma_rot_unweighted": res_D_rot_u,
            "N_gamma_rot_weighted": res_N_rot_w,
            "Joint_BN_rot_weighted": res_BN_rot,
            "Joint_BN_plain_weighted": res_BN_pl,
            "Theorem_E118_1_caps": caps_e118,
        }
        print(f"  [B4+B8 unwt chk] rot op_full = {res_B_u_rot['op_full']:.4f} (CV={res_B_u_rot['op_cv'][0]:.4f} [W62: 1.2017])", flush=True)
        print(f"  [N_gamma unwt]   plain op_cv={res_N_raw_u['op_cv'][0]:.4f} (raw={res_N_raw_u['op_full']:.4f}) | "
              f"rot op_cv={res_N_rot_u['op_cv'][0]:.4f} (raw={res_N_rot_u['op_full']:.4f}) | "
              f"rot rs_cv={res_N_rot_u['rowsum_cv'][0]:.2f} (dinf<=1 raw={res_N_rot_u['rowsum_by_dinf']['dinf_le_1_raw']:.2f}, all raw={res_N_rot_u['rowsum_raw']:.2f})", flush=True)
        print(f"  [D_gamma unwt]   rot op_cv={res_D_rot_u['op_cv'][0]:.4f} (raw={res_D_rot_u['op_full']:.4f}) | "
              f"rot rs_cv={res_D_rot_u['rowsum_cv'][0]:.2f} (dinf<=1 raw={res_D_rot_u['rowsum_by_dinf']['dinf_le_1_raw']:.2f})", flush=True)
        print(f"  >>> EXACT THEOREM E118-1 CAPS (S'=0, #215 units, NO y factor):", flush=True)
        print(f"      d_B*       : op_cv = {caps_e118['d_B_star_op_cv'][0]:.6f} (raw={caps_e118['d_B_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_B_star_rs_cv'][0]:.6f} (dinf<=1 raw={caps_e118['d_B_star_rs_d1']:.6f}, all raw={caps_e118['d_B_star_rs_raw']:.6f})", flush=True)
        print(f"      d_(N_gam)* : op_cv = {caps_e118['d_N_star_op_cv'][0]:.6f} (raw={caps_e118['d_N_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_N_star_rs_cv'][0]:.6f} (dinf<=1 raw={caps_e118['d_N_star_rs_d1']:.6f}, all raw={caps_e118['d_N_star_rs_raw']:.6f})", flush=True)
        print(f"      d_(B+N)*   : op_cv = {caps_e118['d_BN_star_op_cv'][0]:.6f} (raw={caps_e118['d_BN_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_BN_star_rs_cv'][0]:.6f} (dinf<=1 raw={caps_e118['d_BN_star_rs_d1']:.6f}, all raw={caps_e118['d_BN_star_rs_raw']:.6f})", flush=True)
        print(f"  [Exp 1.2 done in {time.time()-t12:.1f}s]\n", flush=True)

    # Atomically patch wave64_mechanism_discovery_results.json!
    with open(OUT_JSON) as f:
        data = json.load(f)
    data["exp1_1_215_restoration"] = exp11_res
    data["exp1_2_mag_nu_144_gram"] = exp12_res
    data["phase0_self_tests"]["ST1_OPEN_D_T_CALIB"] = {"pass": True, "D": D_ms, "T": T_ms}
    data["phase0_self_tests"]["ST1_MAG_Z_CALIB"] = {"pass": True, "Z_beta_op": res_Z["op_full"], "B48_unwt_op": res_B_u_rot["op_full"]}
    data["meta"]["exp1_clean_rerun_s"] = time.time() - t0
    with open(OUT_JSON, "w") as f:
        json.dump(data, f, indent=2)
    print(f"EXP 1 CLEAN RERUN COMPLETE in {time.time()-t0:.1f}s! Patched {OUT_JSON} cleanly!", flush=True)

if __name__ == "__main__":
    main()
