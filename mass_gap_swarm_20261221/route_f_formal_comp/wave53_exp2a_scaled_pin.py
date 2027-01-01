#!/usr/bin/env python3
"""Wave 53 Exp 2A Exact OpenAI #174 Scaled-Pin (kappa = 20*b and kappa = 26*b) Supplement."""
import json
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

sys.path.insert(0, "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
import wave53_mechanism_discovery_lab as w53


def main():
    t0 = time.time()
    with open(w53.OUT_JSON) as f:
        D = json.load(f)

    calib_curves = {0: [], 1: [], 2: []}
    for cr in D["exp2a_af_ape2_cascade"]["calib_curves"]:
        calib_curves[cr["grp"]].append(cr)

    jobs = []
    idx = 0
    for b in [3.00, 4.00, 6.00]:
        for grp in [0, 1, 2]:
            for pin_mode, kp in [("pin20b", 20.0 * b), ("pin26b", 26.0 * b)]:
                idx += 1
                n_csr = 2 if grp == 1 else 16
                jobs.append((grp, b, pin_mode, kp, 64, n_csr, 140, 6, 3, 5390000 + 100 * idx))

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as ex:
        rows = list(ex.map(w53.worker_exp2a_point, jobs))

    for r in rows:
        grp = r["grp"]
        be = [w53.invert_plaq_to_beff(grp, pf, calib_curves) for pf in r["P_fund"]]
        be_se = []
        for j in range(3):
            p = r["P_fund"][j]; s = r["P_fund_se"][j]
            b_hi = w53.invert_plaq_to_beff(grp, min(0.99999, p + s), calib_curves)
            b_lo = w53.invert_plaq_to_beff(grp, max(0.0, p - s), calib_curves)
            be_se.append(0.5 * abs(b_hi - b_lo))
        r["b_eff"] = be
        r["b_eff_se"] = be_se
        r["db_01"] = be[0] - be[1]
        r["db_12"] = be[1] - be[2]
        r["b_times_l4"] = [be[j] * r["lam4_0"][j] for j in range(3)]
        r["b_times_l3"] = [be[j] * r["lam3_0"][j] for j in range(3)]
        print(
            f"  {r['group']:9s} b={r['b']:4.2f} {r['pin_mode']:6s} (kap={r['kappa_pin']:5.1f}) | "
            f"beff: {be[0]:5.2f}({be_se[0]:.2f})->{be[1]:5.2f}({be_se[1]:.2f})->{be[2]:5.2f}({be_se[2]:.2f}) "
            f"db=({r['db_01']:+.3f},{r['db_12']:+.3f}) | "
            f"l4: {r['lam4_0'][0]:.3f}->{r['lam4_0'][1]:.3f}->{r['lam4_0'][2]:.3f} "
            f"(b*l4: {r['b_times_l4'][0]:.2f}->{r['b_times_l4'][1]:.2f}->{r['b_times_l4'][2]:.2f}) | "
            f"l3: {r['lam3_0'][0]:.3f}->{r['lam3_0'][1]:.3f}->{r['lam3_0'][2]:.3f}",
            flush=True,
        )

    D["exp2a_af_ape2_cascade"]["rows_scaled_pin"] = rows
    D["exp2a_af_ape2_cascade"]["elapsed_s_scaled_pin"] = time.time() - t0
    with open(w53.OUT_JSON, "w") as f:
        json.dump(D, f, indent=2)
    print(f"[Scaled pin20b/pin26b DONE in {time.time() - t0:.1f}s and merged into JSON!]", flush=True)


if __name__ == "__main__":
    main()
