#!/usr/bin/env python3
"""35-second exact peak extension for 1-Slice-RP SU2_RP_SpDBW2 (b in [1.32..2.00]) on 4^4 and 6^4,
merging cleanly into wave34_binary_cube_spiw6_oneill3_results.json and re-fitting exact jackknife Padé poles!"""
from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import wave34_binary_cube_spiw6_oneill3_lab as lab

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
OUT_JSON = DIR / "wave34_binary_cube_spiw6_oneill3_results.json"


def main() -> None:
    t0 = time.time()
    results = json.loads(OUT_JSON.read_text())
    b_full = [0.76, 0.85, 0.95, 1.10, 1.25, 1.35, 1.45, 1.55, 1.70, 1.85, 2.05]
    with ThreadPoolExecutor(max_workers=12) as pool:
        for L, nt, nm in ((4, 220, 1400), (6, 220, 900)):
            Np = 6.0 * (L ** 4)
            pts = []
            chi_pl_c = np.zeros((12, len(b_full)), dtype=np.float64)
            b2_chi_c = np.zeros((12, len(b_full)), dtype=np.float64)
            for bi, bval in enumerate(b_full):
                def _job(ci):
                    out_E = np.zeros(nm, dtype=np.float64)
                    diag = np.zeros(4, dtype=np.float64)
                    lab.lib33.run_linear_energy_chain(
                        2, L, float(bval), -1.4088, 0,
                        nt, nm, 2, ctypes.c_uint64(3491000 + L * 10000 + bi * 100 + ci),
                        out_E.ctypes.data_as(lab.c_dbl_p), diag.ctypes.data_as(lab.c_dbl_p),
                    )
                    return out_E, diag
                res = list(pool.map(_job, range(12)))
                E_ch = np.array([x[0] for x in res])
                diags = np.array([x[1] for x in res])
                chi_full = float(np.var(E_ch.ravel())) / Np
                for c in range(12):
                    cv_loo = float(np.var(np.delete(E_ch, c, axis=0).ravel())) / Np
                    chi_pl_c[c, bi] = cv_loo
                    b2_chi_c[c, bi] = (bval ** 2) * cv_loo
                chi_se = float(math.sqrt(11.0 / 12.0 * np.sum((chi_pl_c[:, bi] - chi_full) ** 2)))
                pts.append({
                    "b": bval,
                    "mean_plaq": float(np.mean(diags[:, 0])),
                    "acc_rate": float(np.mean(diags[:, 2])),
                    "chi_pl": chi_full, "chi_pl_se": chi_se,
                    "b2_chi_pl": (bval ** 2) * chi_full,
                    "b2_chi_pl_se": (bval ** 2) * chi_se,
                })
                lab.log(f"  [SpDBW2 {L}^4 b={bval:.2f}] <P>={pts[-1]['mean_plaq']:.4f} "
                        f"chi={chi_full:.4f}+-{chi_se:.4f} b2*chi={pts[-1]['b2_chi_pl']:.4f}+-{pts[-1]['b2_chi_pl_se']:.4f}")

            bs = np.array(b_full, dtype=np.float64)
            b2_chis = np.array([p["b2_chi_pl"] for p in pts], dtype=np.float64)
            raw_chis = np.array([p["chi_pl"] for p in pts], dtype=np.float64)
            pade_b2 = lab.fit_lorentzian_pade_pole(bs, b2_chis)
            pade_raw = lab.fit_lorentzian_pade_pole(bs, raw_chis)
            for pade_obj, mat_loo in ((pade_b2, b2_chi_c), (pade_raw, chi_pl_c)):
                if pade_obj is not None:
                    jbs, jys = [], []
                    for c in range(12):
                        pc = lab.fit_lorentzian_pade_pole(bs, mat_loo[c])
                        if pc is not None:
                            jbs.append(pc["b_pade"]); jys.append(pc["y_pade"])
                    if len(jbs) == 12:
                        pade_obj["b_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jbs) - pade_obj["b_pade"]) ** 2)))
                        pade_obj["y_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jys) - pade_obj["y_pade"]) ** 2)))
                        pade_obj["y_over_hAF_se"] = pade_obj["y_pade_se"] / lab.H_AF
            pk_i = int(np.argmax(b2_chis))
            rec = {
                "L": L, "action": "SU2_RP_SpDBW2", "model_id": 2, "param1": -1.4088,
                "b_peak_grid": b_full[pk_i],
                "b2_chi_peak": float(b2_chis[pk_i]),
                "b2_chi_peak_se": float(pts[pk_i]["b2_chi_pl_se"]),
                "chi_peak": float(np.max(raw_chis)),
                "pade_b2_chi": pade_b2,
                "pade_raw_chi": pade_raw,
                "points": pts,
            }
            results["exp_b"][f"L{L}"]["SU2_RP_SpDBW2"] = rec
            pb = pade_b2
            lab.log(f"  => [{L}^4 SpDBW2 PEAK RESOLVED] pk b2*chi={rec['b2_chi_peak']:.4f}+-{rec['b2_chi_peak_se']:.4f} @ b={rec['b_peak_grid']:.2f} | "
                    f"Padé(b2*chi): z={pb['b_pade']:.4f}+-{pb['b_pade_se']:.4f} + i({pb['y_pade']:.4f}+-{pb['y_pade_se']:.4f}) "
                    f"[{pb['y_pade_over_hAF']:.3f}+-{pb['y_over_hAF_se']:.3f} h_AF, y/b={pb['y_pade_over_b']:.3f}, rmse={pb['rmse_rel']:.3f}]")

    results["exp_b"]["spdbw2_extend_elapsed_s"] = round(time.time() - t0, 2)
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(results, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)
    lab.log(f"SpDBW2 EXTENSION COMPLETE in {results['exp_b']['spdbw2_extend_elapsed_s']:.1f}s!")


if __name__ == "__main__":
    main()
