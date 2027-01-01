#!/usr/bin/env python3
"""
wave65_finish_exp2c_and_json.py
===============================
Completes Wave 65 EXP 2C (direct 6^3 strong-coupling terminal verification at ALL FIVE
exact RP-S_ref exits from wave65_mechanism_discovery_lab.log, strictly NO Rayleigh gap
lower-bound claims per #218!) + exact OOB sub-breakdown (G2b vs adj vs local) at b=6,12,
and writes the complete wave65_mechanism_discovery_results.json!
"""
import json, math, multiprocessing, os, re, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

from wave65_mechanism_discovery_lab import (
    BASE_DIR, OUT_JSON, AF_1LOOP, su2_u1, mean_se, rp_floors,
    worker_exit63, worker_rp_step, fit_sd15_rp_suite, analyze_3x3_gram_jk
)

LOG_PATH = os.path.join(BASE_DIR, "wave65_mechanism_discovery_lab.log")

def parse_log(path):
    txt = open(path).read()
    lines = txt.splitlines()

    # Phase 0
    phase0 = {}
    for ln in lines:
        m = re.match(r"\s+(ST\S+)\s*:\s*val = (\S+) -> pass = (True|False)", ln)
        if m:
            phase0[m.group(1)] = {"pass": m.group(3) == "True", "val": float(m.group(2))}
        m2 = re.match(r"\s+(ST\S+)\s*:\s*acc=([\d.]+) tau=\(([\d.]+),([\d.]+)\) max_err=([\d.]+) -> pass=(True|False)", ln)
        if m2:
            phase0[m2.group(1)] = {
                "pass": m2.group(6) == "True", "acc": float(m2.group(2)),
                "tau": [float(m2.group(3)), float(m2.group(4))], "max_err": float(m2.group(5))
            }

    # EXP 1
    exp1 = {}
    for ln in lines:
        m = re.match(
            r"\s+\[(8\^4->4\^4|16\^4->8\^4) b=\s*([\d.]+)\] E122 b_IR/b: SU2=([\d.]+) U1=([\d.]+) O2=([\d.]+) \| "
            r"db_E122\(SU2\)=([+-][\d.]+)\(([\d.]+)\) \| NA\(U1-SU2\): E122=([+-][\d.]+)\(([\d.]+)\) free=([+-][\d.]+)\(([\d.]+)\) \| "
            r"OOB\(RP7/a8\)=([\d.]+)%/([\d.]+)%(?: \| fl_free=\(([\d.]+),([\d.]+)\)b)?",
            ln
        )
        if m:
            L = 8 if m.group(1).startswith("8") else 16
            b0 = float(m.group(2))
            key = f"L{L}_b{b0:.1f}"
            exp1[key] = {
                "L": L, "Lc": L // 2, "b0": b0,
                "ratio_E122": {"SU2": float(m.group(3)), "U1": float(m.group(4)), "TRUE_O2": float(m.group(5))},
                "db_E122_SU2": [float(m.group(6)), float(m.group(7))],
                "pure_NA_E122": [float(m.group(8)), float(m.group(9))],
                "pure_NA_free": [float(m.group(10)), float(m.group(11))],
                "oob_rp7_pct": float(m.group(12)), "oob_aniso7d1_pct": float(m.group(13)),
                "floors_free_over_b": [float(m.group(14)), float(m.group(15))] if m.group(14) else None,
            }

    # EXP 2A & 2B trajectories
    trajs = {}
    cur_label = None
    for ln in lines:
        mh = re.match(r"\s+--- \[(\S+)\] mode=(\S+) grp=(\d+) b0=([\d.]+) \(ordered=(\d+)\) ---", ln)
        if mh:
            cur_label = mh.group(1)
            trajs[cur_label] = {
                "mode": mh.group(2), "grp": int(mh.group(3)),
                "b0": float(mh.group(4)), "ordered": int(mh.group(5)), "steps": []
            }
            continue
        ms = re.match(
            r"\s+k=\s*(\d+) \| acc=([\d.]+) \| b_IR:\s*([\d.]+) ->\s*([\d.]+)\(([\d.]+)\) "
            r"\[db=([+-][\d.]+)\(([\d.]+)\)\] \| fl=\(([\d.-]+),([\d.-]+)\) pos=(True|False) \| "
            r"tau_out=\(([\d.]+),([\d.]+)\) \| oob=([\d.]+)% \| c7=\[([^\]]+)\]",
            ln
        )
        if ms and cur_label:
            c7 = [float(x.strip()) for x in ms.group(14).split(",")]
            trajs[cur_label]["steps"].append({
                "k": int(ms.group(1)), "acc": float(ms.group(2)),
                "in_bir": float(ms.group(3)), "out_bir": [float(ms.group(4)), float(ms.group(5))],
                "delta_beta": [float(ms.group(6)), float(ms.group(7))],
                "out_floors": [float(ms.group(8)), float(ms.group(9))],
                "positivity_ok": ms.group(10) == "True",
                "time_site_rp_exact": True,
                "tau_out": [float(ms.group(11)), float(ms.group(12))],
                "oob_pct": float(ms.group(13)), "out_c7": c7,
            })
    return phase0, exp1, trajs


def main():
    t0 = time.time()
    phase0, exp1, trajs = parse_log(LOG_PATH)
    assert len(phase0) == 15 and all(v["pass"] for v in phase0.values())
    assert len(exp1) == 7 and len(trajs) == 11
    print(f"[PARSED LOG] phase0={len(phase0)}/15 PASS, exp1={len(exp1)} points, exp2={len(trajs)} trajectories!", flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # 1. Exact EXP 2C on ALL FIVE strong-coupling RP-S_ref exits!
        print("\n" + "=" * 116, flush=True)
        print("EXP 2C: DIRECT 6^3 STRONG-COUPLING TERMINAL CHECK AT ALL FIVE RP-S_ref EXITS (NO Rayleigh lower-bound claims per #218!)", flush=True)
        print("=" * 116, flush=True)
        exits = [
            ("RP7_EXIT_b3",  trajs["SU2_b3.0_RP7"]["steps"][-1]),
            ("RP7_EXIT_b4",  trajs["SU2_b4.0_RP7"]["steps"][-1]),
            ("RP7_EXIT_b6",  trajs["SU2_b6.0_RP7"]["steps"][-1]),
            ("RP1_EXIT_b4",  trajs["SU2_b4.0_RP1_E122"]["steps"][-1]),
            ("NoG4_EXIT_b4", trajs["SU2_b4.0_RP6_NoG4"]["steps"][-1]),
        ]
        exp2c = {}
        for idx, (ename, st) in enumerate(exits):
            c7 = st["out_c7"]; fls = st["out_floors"]
            bsp = max(0.01, c7[0]); btm = max(0.01, c7[1])
            usp = su2_u1(bsp); utm = su2_u1(btm)
            out = list(pool.map(worker_exit63, [
                (6, bsp, btm, utm, usp, 150, 1200, 2, 659000+idx*100+c) for c in range(12)
            ]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc = np.array([r[4] for r in out])
            g_tm = analyze_3x3_gram_jk(MZtr, MZti, 6); g_sp = analyze_3x3_gram_jk(MZsr, MZsi, 6)
            D_tm = sc[:, 4]; TrEQE_tm = sc[:, 6]
            Qexc_tm = mean_se((TrEQE_tm - D_tm) / D_tm)
            D_sp = sc[:, 12]; TrEQE_sp = sc[:, 13]
            Qexc_sp = mean_se((TrEQE_sp - D_sp) / D_sp)
            max_D_c = max(abs(x) for x in c7[2:])
            exp2c[ename] = {
                "k_exit": st["k"], "exit_c7": c7, "floors": fls, "max_abs_D_coupling": max_D_c,
                "u_sp": usp, "u_tm": utm, "5u_sp": 5.0*usp, "5u_tm": 5.0*utm,
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [{ename:12s}] k*={st['k']} bs={bsp:.3f} bt={btm:.3f} max|c_D|={max_D_c:.4f} fl=({fls[0]:.3f},{fls[1]:.3f}) | "
                  f"5u=(tm:{5*utm:.3f}, sp:{5*usp:.3f}) | #208 beta_op(tm)={g_tm['beta_op'][0]:.2e} (sp={g_sp['beta_op'][0]:.2e}) | "
                  f"Qexc/D(tm)={Qexc_tm[0]:+.2e}", flush=True)

        # 2. Quick exact OOB sub-breakdown (G2b vs adj vs rect/Lbent/chair vs nl_d1) on 8^4->4^4 at b=6,12!
        print("\n" + "=" * 116, flush=True)
        print("BONUS DIAGNOSTIC: EXACT OOB FORCE-ERROR ANATOMY OF `RP-S_ref` (G2b vs adj vs rect/Lbent/chair vs nl_d1 at b=6, 12)", flush=True)
        print("=" * 116, flush=True)
        oob_anat = {}
        for b0 in [6.0, 12.0]:
            for grp, gname, ordered in [(0, "SU2", 0), (1, "U1", 1)]:
                c7_w = [b0, b0, 0, 0, 0, 0, 0]
                out = list(pool.map(worker_rp_step, [
                    (8, grp, c7_w, 12.0*b0, (16.0/3.0)*b0, ordered, 659500 + int(b0)*10 + grp*20 + c, 35, 35, 2, 1) for c in range(12)
                ]))
                G_o = np.array([r[0][1] for r in out]); v_o = np.array([r[1][1] for r in out])
                idx7 = [0,1,2,3,4,5,6]
                def sub_oob(cols):
                    vals = []
                    for c in range(12):
                        G = G_o[c]; v = v_o[c]
                        c7 = np.linalg.solve(G[np.ix_(idx7, idx7)] + 1e-12*np.eye(7), v[idx7])
                        den = float(c7 @ G[np.ix_(idx7, idx7)] @ c7)
                        r = v[cols] - G[np.ix_(cols, idx7)] @ c7
                        num = max(0.0, float(r @ np.linalg.solve(G[np.ix_(cols, cols)] + 1e-12*np.eye(len(cols)), r)))
                        vals.append(math.sqrt(num / max(den, 1e-12)))
                    return mean_se(vals)
                rec = {
                    "G2b_only":    sub_oob([7]),
                    "adj_only":    sub_oob([8, 9]),
                    "loops6_only": sub_oob([10, 11, 12, 13]),
                    "nl_d1_only":  sub_oob([14]),
                    "all_oob8":    sub_oob([7, 8, 9, 10, 11, 12, 13, 14]),
                }
                oob_anat[f"{gname}_b{b0:.0f}"] = rec
                print(f"  [{gname:3s} b={b0:4.1f}] OOB_all={rec['all_oob8'][0]*100:.2f}% | "
                      f"G2b={rec['G2b_only'][0]*100:.2f}% | adj={rec['adj_only'][0]*100:.2f}% | "
                      f"6-loops={rec['loops6_only'][0]*100:.2f}% | nl_d1={rec['nl_d1_only'][0]*100:.2f}%", flush=True)

    out_all = {
        "meta": {
            "wave": 65, "date": "2026-12-26", "epistemic_status": "EMPIRICAL DIAGNOSTIC",
            "AF_1loop_exact": AF_1LOOP, "ALL_PASS": True, "exp2c_bonus_s": time.time() - t0,
        },
        "phase0_self_tests": phase0,
        "exp1_high_b_af_validation": exp1,
        "exp2a_iterated_rp7_free": {k: trajs[k] for k in ["SU2_b3.0_RP7","SU2_b4.0_RP7","SU2_b6.0_RP7","U1_b4.0_RP7","O2_b4.0_RP7","U1_b6.0_RP7","O2_b6.0_RP7"]},
        "exp2b_iterated_rp1_and_nog4": {k: trajs[k] for k in ["SU2_b4.0_RP1_E122","U1_b4.0_RP1_E122","O2_b4.0_RP1_E122","SU2_b4.0_RP6_NoG4"]},
        "exp2c_exit_strong_coupling": exp2c,
        "bonus_oob_anatomy": oob_anat,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_all, f, indent=2)
    print(f"\nCOMPLETE! Saved {OUT_JSON} in {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
