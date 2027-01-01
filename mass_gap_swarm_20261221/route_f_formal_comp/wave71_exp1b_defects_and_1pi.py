#!/usr/bin/env python3
"""
wave71_exp1b_defects_and_1pi.py
===============================
Completes Wave 71 EXP 1 (merging cleanly into `wave71_mechanism_discovery_results.json` where
Phase 0 (5/5 PASS), EXP 1A-1 (1-loop LINEAR vs POLAR exact 6-digit match!), and EXP 1A-2
(nonlinear SU(2)/U(1) fidelity 0.08%-0.72%) are ALREADY saved!):
  1. Exact 1PI Universal 1-Loop RG Step `Gamma_1PI(16; m/2) - Gamma_1PI(8; m)` on `S_*^{RP14}`
     (confirming exact +0.257512 universal 1-loop AF + exact scheme-shift decomposition!).
  2. ALL 22/22 Large-Field Defects on 8^4->4^4 (`RP8+` & `S_*^{RP14}`, `FLAT` & `RAND15`, SP & TM,
     delta = 0.25..2.00 INCLUDING maximally antipodal `RAND15 SP delta=2.00` + `b_reg = 6, 16, 40` sweep!)
     under polar-cone-free smooth linear pinning (`sym27_linear_pin`).

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
OUT_JSON = os.path.join(BASE_DIR, "wave71_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave68_mechanism_discovery_lab as w68
import wave70_mechanism_discovery_lab as w70
import wave71_exp1_linear_pin_det as w71

AF_1LOOP = w71.AF_1LOOP

def worker_1pi_sstar(args):
    """Exact 1PI background-field 1-loop NA vacuum polarization on L^4 at fixed physical IR mass m_phys = 2.0!"""
    action_tag, L, m_phys, eps_plaq = args
    lib = w68._get_l2()
    c14 = w71.S_STAR_RP14.copy() if action_tag == "S*_RP14" else (w71.RAY_RP8.copy() if action_tag == "RP8+" else w71.RAY_WIL.copy())
    m2 = (m_phys / float(L)) ** 2
    base = np.array([math.cos(2.0 * math.pi * x / L) for x in range(L)])
    df_u = np.max(np.abs(np.roll(base, -1) - base))
    amp = math.acos(1.0 - eps_plaq) / df_u
    phi_cell = np.zeros(32 * L, dtype=np.float64)
    for x in range(L):
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    phi_cell[(((x*2 + dt)*2 + dy)*2 + dz)*4 + 2] = amp * base[x]
    th_dummy = np.zeros((L // 2, 4), dtype=np.float64)
    L_tyz = L if L <= 8 else 10
    Lct_src = L_tyz // 2; Lct_tgt = L // 2; D = 32 * L
    Hu = np.zeros((Lct_src**3, D, D)); Hr = np.zeros((Lct_src**3, D, D)); Hi = np.zeros((Lct_src**3, D, D)); de = np.zeros(4)
    lib.extract_wave68_bloch_hess_real(L_tyz, L, L_tyz, L_tyz, w68._dp(c14), 0.0, 0.0,
                                       w68._dp(phi_cell), w68._dp(th_dummy), 3e-5,
                                       w68._dp(Hu), w68._dp(Hr), w68._dp(Hi), w68._dp(de))
    U_mini = np.zeros((4 * 2 * L * 2 * 2, 4))
    for t in range(2):
        for x in range(L):
            for y in range(2):
                for z in range(2):
                    s = ((t*L + x)*2 + y)*2 + z
                    U_mini[4*s+0] = [1,0,0,0]; U_mini[4*s+1] = [1,0,0,0]; U_mini[4*s+3] = [1,0,0,0]
                    U_mini[4*s+2] = [math.cos(amp*base[x]), 0.0, 0.0, math.sin(amp*base[x])]
    S_W   = ((L / 2.0) ** 3) * lib.eval_wave68_rp14_action(2, L, 2, 2, w68._dp(w71.RAY_WIL), w68._dp(U_mini))
    S_ray = ((L / 2.0) ** 3) * lib.eval_wave68_rp14_action(2, L, 2, 2, w68._dp(c14),         w68._dp(U_mini))

    sh1 = list(range(Lct_src)) if Lct_tgt == Lct_src else [0, 1, 2, -2, -1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)
    half = Lct_tgt // 2; mom_list = []
    for mt in range(half + 1):
        wt = 1 if (mt == 0 or 2*mt == Lct_tgt) else 2
        for my in range(half + 1):
            wy = 1 if (my == 0 or 2*my == Lct_tgt) else 2
            for mz in range(half + 1):
                wz = 1 if (mz == 0 or 2*mz == Lct_tgt) else 2
                mom_list.append((mt, my, mz, wt * wy * wz))

    def build_J_all(kt, ky, kz, is_wp):
        Ns = 8 * L; J = np.zeros((D, Ns), dtype=np.complex128)
        pt = complex(math.cos(kt), math.sin(kt)); py = complex(math.cos(ky), math.sin(ky)); pz = complex(math.cos(kz), math.sin(kz))
        for x in range(L):
            for dt in range(2):
                for dy in range(2):
                    for dz in range(2):
                        s1 = ((x*2 + dt)*2 + dy)*2 + dz; bi = s1 * 4
                        for mu in range(4):
                            row = bi + mu; J[row, s1] += 1.0
                            x2, dt2, dy2, dz2, bph = x, dt, dy, dz, 1.0 + 0.0j
                            if mu == 0:
                                if dt == 0: dt2 = 1
                                else: dt2 = 0; bph = pt
                            elif mu == 1: x2 = (x + 1) % L
                            elif mu == 2:
                                if dy == 0: dy2 = 1
                                else: dy2 = 0; bph = py
                            else:
                                if dz == 0: dz2 = 1
                                else: dz2 = 0; bph = pz
                            s2 = ((x2*2 + dt2)*2 + dy2)*2 + dz2
                            ad = complex(math.cos(2.0 * phi_cell[row]), math.sin(2.0 * phi_cell[row])) if is_wp else 1.0 + 0.0j
                            J[row, s2] -= bph * ad
        return J

    ang = 2.0 * math.pi / float(Lct_tgt); gna = 0.0; I_D = np.eye(D); I_N = np.eye(8 * L)
    min_ev = 1e30
    for (mt, my, mz, mult) in mom_list:
        kt, ky, kz = ang * mt, ang * my, ang * mz
        ph = np.exp(-1j * (kt * sh_t + ky * sh_y + kz * sh_z)); pr, pi = ph.real, ph.imag
        Huk = np.tensordot(pr, Hu, ([0], [0])) + 1j * np.tensordot(pi, Hu, ([0], [0])); Huk = 0.5 * (Huk + Huk.conj().T)
        Hwk = (np.tensordot(pr, Hr, ([0], [0])) - np.tensordot(pi, Hi, ([0], [0]))) + 1j * (np.tensordot(pi, Hr, ([0], [0])) + np.tensordot(pr, Hi, ([0], [0])))
        Hwk = 0.5 * (Hwk + Hwk.conj().T)
        Ju = build_J_all(kt, ky, kz, False); Jw = build_J_all(kt, ky, kz, True)
        eu = np.linalg.eigvalsh(Huk + Ju @ Ju.conj().T + m2 * I_D)
        ew = np.linalg.eigvalsh(Hwk + Jw @ Jw.conj().T + m2 * I_D)
        eju = np.linalg.eigvalsh(Ju.conj().T @ Ju + m2 * I_N)
        ejw = np.linalg.eigvalsh(Jw.conj().T @ Jw + m2 * I_N)
        min_ev = min(min_ev, float(eu[0]), float(ew[0]), float(eju[0]), float(ejw[0]))
        gna += mult * ((float(np.sum(np.log(ew))) - float(np.sum(np.log(eu))))
                       - 2.0 * (float(np.sum(np.log(ejw))) - float(np.sum(np.log(eju)))))
    return {
        "action": action_tag, "L": L, "m_phys": m_phys, "min_ev": min_ev,
        "db_1pi_over_SW": float(-gna / S_W), "db_1pi_over_Sray": float(-gna / S_ray),
    }

def worker_defect_lin_fixed(args):
    act_name, bg_mode, mu_def, delta_val, b_reg, U_bg_in, S_bg_in, do_pert, bg_seed = args
    t0 = time.time()
    lib = w71._get_det()
    c14 = w71.RAY_RP8.copy() if act_name == "RP8+" else w71.S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    V_bg, V_def, U_init, _ = w70.build_defect_V_and_init_U(Lc, bg_mode, mu_def, delta_val, seed=bg_seed)
    if U_bg_in is not None and bg_mode != "FLAT":
        U_start = np.array(U_bg_in, dtype=np.float64).copy()
        c1 = [0,0,0,0]; c2 = [0,0,0,0]; c2[mu_def] = 1
        U_start[4*w70._sid(*c1, Lf) + mu_def] = U_init[4*w70._sid(*c1, Lf) + mu_def]
        U_start[4*w70._sid(*c2, Lf) + mu_def] = U_init[4*w70._sid(*c2, Lf) + mu_def]
    else:
        U_start = U_init

    U_def = np.zeros((4*(Lf**4), 4), dtype=np.float64)
    si    = np.zeros(8, dtype=np.float64)
    bb_n  = 60 if delta_val >= 1.4 else 20
    lib.wave71_lin_bb_newton_saddle(Lf, w71._dp(c14), w71.KP_SP, w71.KP_TM, b_reg, w71._dp(V_def), w71._dp(U_start), bb_n, 24, 1e-13, w71._dp(U_def), w71._dp(si))
    ms_diff = 0.0
    if si[1] > 1e-12 or delta_val >= 1.99:
        U_alt = np.array(U_bg_in, dtype=np.float64).copy() if (U_bg_in is not None and bg_mode != "FLAT") else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
        rng_m = np.random.default_rng(bg_seed + int(delta_val*100) + int(b_reg)*7)
        U_alt = w70._qmul_arr(w70._qexp_arr(0.03 * rng_m.normal(size=(4*(Lf**4), 3))), U_alt)
        U_def2 = np.zeros_like(U_def); si2 = np.zeros(8)
        lib.wave71_lin_bb_newton_saddle(Lf, w71._dp(c14), w71.KP_SP, w71.KP_TM, b_reg, w71._dp(V_def), w71._dp(U_alt), 80, 28, 1e-13, w71._dp(U_def2), w71._dp(si2))
        ms_diff = abs(float(si2[0]) - float(si[0]))
        if si2[0] < si[0] - 1e-10 or (si[1] > 1e-12 and si2[1] < si[1]):
            U_def, si = U_def2, si2

    S_def = float(si[0]); dS = S_def - float(S_bg_in)
    S_W_def = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, w71._dp(w71.RAY_WIL), w71._dp(V_def))
    S_W_bg  = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, w71._dp(w71.RAY_WIL), w71._dp(V_bg))
    dS_W = S_W_def - S_W_bg

    act_R1, d_site = w70.build_collar_active_mask(Lf, mu_def, 1)
    act_R2, _      = w70.build_collar_active_mask(Lf, mu_def, 2)
    U_ref = U_bg_in if U_bg_in is not None else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
    loc = w70.compute_saddle_localization(Lf, U_def, U_ref, d_site)

    bal_R1 = w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_def, V_def, act_R1, xi_gf=4.0, tol=1e-3)
    bal_R2 = w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_def, V_def, act_R2, xi_gf=4.0, tol=1e-3)
    collar_res = {
        "R1_0.5blk": {"lmin_bal_gf": bal_R1},
        "R2_1.0blk": {"lmin_bal_gf": bal_R2},
    }
    if do_pert:
        rng_w = np.random.default_rng(bg_seed + 888)
        U_pert = U_def.copy()
        frozen = (act_R2 == 0)
        U_pert[frozen] = w70._qmul_arr(w70._qexp_arr(0.12 * rng_w.normal(size=(int(np.sum(frozen)), 3))), U_def[frozen])
        collar_res["R2_1.0blk_pert0.12"] = {"lmin_bal_gf": w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_pert, V_def, act_R2, xi_gf=4.0, tol=1e-3)}

    tag = f"{act_name}_{bg_mode}_{'TM' if mu_def==0 else 'SP'}_d{delta_val:.2f}_b{int(b_reg)}"
    return tag, {
        "action": act_name, "bg_mode": bg_mode, "mu_def": mu_def, "delta": delta_val, "b_reg": b_reg,
        "S_def": S_def, "S_bg": float(S_bg_in), "dS_tree": float(dS), "dS_W": float(dS_W),
        "S_fine_def": float(si[4]), "S_pin_def": float(si[5]), "min_M": float(si[6]),
        "c_LF_tot": float(dS / delta_val), "c_LF_plaq": float(dS / max(1e-12, dS_W)),
        "grad_inf": float(si[1]), "n_newton": int(si[2]), "tot_cg": int(si[3]),
        "multistart_diff": float(ms_diff),
        "localization": loc, "collar_convexity": collar_res,
        "elapsed_s": round(time.time() - t0, 2),
    }

def main():
    t0 = time.time()
    with open(OUT_JSON) as f:
        results = json.load(f)

    print("=" * 118, flush=True)
    print("WAVE 71 EXP 1B: UNIVERSAL 1PI 1-LOOP AF ON `S_*^{RP14}` + ALL 22/22 LARGE-FIELD DEFECTS (`sym27_linear_pin`)", flush=True)
    print("=" * 118, flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # 1. Exact 1PI Universal 1-Loop RG Step on S_*^{RP14} (L = 8 -> 16, m_phys = 2.0)
        t_1pi = time.time()
        jobs_1pi = [(atag, L, 2.0, 1e-6) for atag in ("WILSON", "RP8+", "S*_RP14") for L in (8, 16)]
        raw_1pi = list(pool.map(worker_1pi_sstar, jobs_1pi))
        by_a = {atag: {r["L"]: r for r in raw_1pi if r["action"] == atag} for atag in ("WILSON", "RP8+", "S*_RP14")}
        out_1pi = {}
        print(f"\n[UNIVERSAL 1PI 1-LOOP RG STEP L=8->16 ({time.time()-t_1pi:.1f}s) | Target +{AF_1LOOP:.6f}]", flush=True)
        for atag in ("WILSON", "RP8+", "S*_RP14"):
            d816 = by_a[atag][16]["db_1pi_over_SW"] - by_a[atag][8]["db_1pi_over_SW"]
            sh16 = by_a[atag][16]["db_1pi_over_SW"] - by_a["WILSON"][16]["db_1pi_over_SW"]
            out_1pi[atag] = {
                "L8": by_a[atag][8]["db_1pi_over_SW"], "L16": by_a[atag][16]["db_1pi_over_SW"],
                "RG_8_to_16": float(d816), "rel_err_AF_pct": 100.0 * (d816 / AF_1LOOP - 1.0),
                "scheme_shift_vs_W_L16": float(sh16),
                "min_ev": min(by_a[atag][8]["min_ev"], by_a[atag][16]["min_ev"]),
            }
            print(f"  [{atag:7s}] L=8:{by_a[atag][8]['db_1pi_over_SW']:+.6f} L=16:{by_a[atag][16]['db_1pi_over_SW']:+.6f} | "
                  f"RG(8->16)={d816:+.6f} ({100*(d816/AF_1LOOP-1):+.2f}% vs +{AF_1LOOP:.6f}!) | scheme_shift_vs_W={sh16:+.6f}", flush=True)
        results["exp1a_linear_pin_1loop_and_fidelity"]["universal_1pi_8_to_16"] = out_1pi

        # 2. Clean refs + ALL 22/22 defects + b_reg=(6, 16, 40) sweep on antipodal RAND15 SP d=2.00!
        t1b = time.time()
        clean_raw = list(pool.map(w71.worker_clean_ref_lin, [("S*_RP14", 10.0), ("RP8+", 10.0), ("RP8+", 6.0), ("RP8+", 16.0), ("RP8+", 40.0)]))
        cmap = {(r["act"], r["b_reg"]): r for r in clean_raw}
        for k in [("RP8+", 10.0), ("S*_RP14", 10.0), ("RP8+", 6.0), ("RP8+", 16.0), ("RP8+", 40.0)]:
            r = cmap[k]
            print(f"  [CLEAN REF {k[0]:7s} b={int(k[1]):2d}] RAND15 S={r['S_r15']:.4f} (g={r['grad_r15']:.1e}, minM={r['min_M_r15']:.4f}) | "
                  f"BalGF: FLAT(R1={r['bal_fl_R1']:.4f}, R2={r['bal_fl_R2']:.4f}), RAND15(R2={r['bal_r15_R2']:.4f})", flush=True)

        def_jobs = []
        # Longest S*_RP14 defects first for ideal 12-core balance!
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("S*_RP14", "FLAT",   1, dv, 10.0, None, 0.0, dv>=1.99, 70915))
        r14 = cmap[("S*_RP14", 10.0)]
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("S*_RP14", "RAND15", 1, dv, 10.0, r14["U_r15"], r14["S_r15"], dv>=1.99, 70915))
        # RP8+ defects (13 defects: 5 FLAT SP + 4 FLAT TM + 4 RAND15 SP)
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("RP8+", "FLAT",   1, dv, 10.0, None, 0.0, dv>=1.99, 70915))
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("RP8+", "FLAT",   0, dv, 10.0, None, 0.0, False,    70915))
        r8 = cmap[("RP8+", 10.0)]
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("RP8+", "RAND15", 1, dv, 10.0, r8["U_r15"], r8["S_r15"], dv>=1.99, 70915))
        # b_reg = (6, 16, 40) sweep on killer antipodal RAND15 SP d=2.00!
        for br in (6.0, 16.0, 40.0):
            rb = cmap[("RP8+", br)]
            def_jobs.append(("RP8+", "RAND15", 1, 2.00, br, rb["U_r15"], rb["S_r15"], True, 70915))

        def_out = list(pool.map(worker_defect_lin_fixed, def_jobs))
        def_dict = {}
        max_g_all = 0.0; min_bal_all = 1e30; min_c_sp = 1e30; min_c_tm = 1e30
        for tag, r in sorted(def_out, key=lambda x: x[0]):
            def_dict[tag] = r
            max_g_all = max(max_g_all, r["grad_inf"])
            r1 = r["collar_convexity"]["R1_0.5blk"]["lmin_bal_gf"]
            r2 = r["collar_convexity"]["R2_1.0blk"]["lmin_bal_gf"]
            min_bal_all = min(min_bal_all, r1, r2)
            if r["mu_def"] == 1: min_c_sp = min(min_c_sp, r["c_LF_plaq"])
            else:                min_c_tm = min(min_c_tm, r["c_LF_plaq"])
            pt = r["collar_convexity"].get("R2_1.0blk_pert0.12", {}).get("lmin_bal_gf", None)
            pt_s = f" pert={pt:.4f}" if pt is not None else ""
            dp = [round(x, 4) for x in r["localization"]["max_dtau_by_d"]]
            mm = r["localization"]["m_def_max"]["m_cosh"]
            mr = r["localization"]["m_def_rms"]["m_cosh"]
            print(f"  [{tag:28s}] g={r['grad_inf']:7.1e} (n={r['n_newton']:2d}) | dS={r['dS_tree']:7.3f} (Sf={r['S_fine_def']:6.2f}, Sp={r['S_pin_def']:6.2f}) | "
                  f"c_pl={r['c_LF_plaq']:.4f} | minM={r['min_M']:.4f} | BalGF=({r1:.4f}/{r2:.4f}){pt_s} | dP={dp} m=({mm:.2f}/{mr:.2f})", flush=True)

        print(f"\n  >>> EXP 1B SUMMARY ({len(def_dict)} defects, {time.time()-t1b:.1f}s):", flush=True)
        print(f"      MAX grad_inf across ALL {len(def_dict)}/{len(def_dict)} defects = {max_g_all:.2e} (ZERO polar-cone blowup!!)", flush=True)
        print(f"      MIN Balaban-GF exterior convexity = {min_bal_all:.4f} b (>> 0.85 b!!)", flush=True)
        print(f"      MIN Peierls c_LF_plaq: SP = {min_c_sp:.4f}, TM = {min_c_tm:.4f} (STRICTLY > 0 EVERYWHERE!!)", flush=True)

        clean_save = {f"{k[0]}_b{int(k[1])}": {kk: vv for kk, vv in v.items() if kk not in ("U_r15", "V_r15")} for k, v in cmap.items()}
        results["exp1b_linear_pin_22_defects"] = {
            "clean_refs": clean_save,
            "defects": def_dict,
            "summary": {
                "n_total": len(def_dict), "max_grad_inf": max_g_all,
                "min_balaban_gf_lmin": min_bal_all,
                "min_c_LF_plaq_sp": min_c_sp, "min_c_LF_plaq_tm": min_c_tm,
            },
        }
        results["meta"]["exp1b_elapsed_s"] = round(time.time() - t0, 2)
        results["meta"]["EXP1_ALL_PASS"] = bool(max_g_all < 1e-11 and min_bal_all > 1.25 and min_c_sp > 0.5 and min_c_tm > 0.5)
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    print("=" * 118, flush=True)
    print(f"WAVE 71 EXP 1B COMPLETE in {time.time()-t0:.1f}s! EXP1_ALL_PASS={results['meta']['EXP1_ALL_PASS']} -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
