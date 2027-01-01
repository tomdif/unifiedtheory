#!/usr/bin/env python3
"""
wave81_polish_exp3b_u6.py
Fine-grid P=12, u=6 quadrature polish for Wave 81 EXP 3B (#329 Selected-Hole Decay Rate).
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""
import json, math, multiprocessing, os, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
os.chdir(BASE_DIR)
import wave81_exp3_332area_and_exp4_pinned6link as w81


def main():
    t0 = time.time()
    b_fine = [2.00, 2.20, 2.32, 2.38, 2.42, 2.46, 2.50, 2.58, 2.68, 2.78, 2.89, 3.00]
    dB6 = np.zeros((len(b_fine), 12))
    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for bi, bv in enumerate(b_fine):
            jb = [(6, 12, 0, bv, 35, 80, 2, 819900 + bi * 31 + c) for c in range(12)]
            dB6[bi] = 72.0 * np.array(list(pool.map(w81.worker_2cut, jb)))[:, 2]
            print(f"  b={bv:.2f}: dB6/db = {np.mean(dB6[bi]):+.5f} +- {np.std(dB6[bi], ddof=1)/math.sqrt(12):.5f}", flush=True)

    B6 = np.zeros_like(dB6)
    for i in range(1, len(b_fine)):
        B6[i] = B6[i - 1] + 0.5 * (b_fine[i] - b_fine[i - 1]) * (dB6[i - 1] + dB6[i])

    for bc in (2.50, 3.00):
        idx = b_fine.index(bc)
        print(f"FINE b={bc:.2f}: b(6;12) = {np.mean(B6[idx]):+.6f} +- {np.std(B6[idx], ddof=1)/math.sqrt(12):.6f}", flush=True)

    out_path = os.path.join(BASE_DIR, "wave81_results.json")
    with open(out_path) as f:
        d = json.load(f)

    for bc in (2.50, 3.00):
        bk = f"b_{bc:.2f}"
        idx = b_fine.index(bc)
        su6_fine = [float(np.mean(B6[idx])), float(np.std(B6[idx], ddof=1) / math.sqrt(12))]
        row = d["exp3_332_area_and_329_hole"]["selected_hole_P12"][bk]["SU2"]
        if "b_u6_coarse_orig" not in row:
            row["b_u6_coarse_orig"] = row["b246"][2]
            row["m46_coarse_orig"] = row["m46"]
        row["b246"][2] = su6_fine
        row["b_u6_fine_grid"] = b_fine
        row["dB6_fine_mean"] = [float(np.mean(dB6[i])) for i in range(len(b_fine))]
        row["dB6_fine_se"] = [float(np.std(dB6[i], ddof=1) / math.sqrt(12)) for i in range(len(b_fine))]
        su4_val = row["b246"][1][0]
        row["m46"] = 0.5 * math.log(su4_val / su6_fine[0]) if su6_fine[0] > 5e-4 else None
        m46_s = f"{row['m46']:.3f}" if row["m46"] is not None else ">1.3(zero)"
        print(f"UPDATED {bk}: su4={su4_val:+.6f}, su6_coarse={row['b_u6_coarse_orig'][0]:+.6f}({row['b_u6_coarse_orig'][1]:.6f}) -> "
              f"su6_fine={su6_fine[0]:+.6f}({su6_fine[1]:.6f}), m46={m46_s}", flush=True)

    with open(out_path, "w") as f:
        json.dump(d, f, indent=2)
    print(f"DONE in {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
