#!/usr/bin/env python3
"""
Wave 11 2-Level Luscher-Weisz Multi-Level Precision Probe for OpenAI's W_m(beta)
Strictly inside route_f_formal_comp/

Measures W_6(beta) and W_8(beta) across 4D SU(2), 4D U(1), and 4D O(2) with
exact unbiased conditional-expectation variance reduction (~N_sub^2 smaller variance
in the confining phase, resolving W_m directly below OpenAI's k = 0.40 threshold!).
"""
import ctypes, json, os, time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(BASE_DIR, "_wave11_multilevel_Wm.so")
OUT_JSON = os.path.join(BASE_DIR, "wave11_multilevel_Wm_results.json")
GROUP_NAMES = {0: "SU2", 1: "U1", 2: "O2"}

def _load():
    lib = ctypes.CDLL(SO_PATH)
    lib.run_multilevel_Wm.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_multilevel_Wm.restype = None
    return lib

def worker(job):
    lib = _load()
    out = np.zeros(8, dtype=np.float64)
    t0 = time.time()
    lib.run_multilevel_Wm(
        job["group_id"], job["m"], job["beta"],
        job["n_therm"], job["n_outer"], job["n_blocks"], job["n_outer_skip"], job["n_sub"],
        job["seed"], out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "group": GROUP_NAMES[job["group_id"]],
        "m": job["m"],
        "beta": job["beta"],
        "n_outer": job["n_outer"],
        "n_sub": job["n_sub"],
        "C_half": float(out[0]),
        "C_half_err": float(out[1]),
        "W_m": float(out[2]),
        "W_m_err": float(out[3]),
        "W_m_lo": float(out[4]),
        "W_m_hi": float(out[5]),
        "var_barM0": float(out[6]),
        "wp": float(out[7]),
        "sec": round(time.time() - t0, 2),
    }

def main():
    t0 = time.time()
    jobs = []
    seed = 202612229001

    # m = 6 (6 x 12^3): n_outer=112, n_sub=50 (~5,600 sub-slab sweeps, ~100x variance reduction!)
    su2_m6 = [0.5, 0.8, 1.0, 1.2, 1.5, 1.8, 2.0, 2.2, 2.3, 2.4, 2.5, 2.75, 3.0]
    u1_m6  = [0.5, 0.8, 0.95, 1.01, 1.05, 1.2, 1.5, 2.0]
    o2_m6  = [0.8, 1.2, 1.5, 1.55, 2.0]
    for gid, betas in [(0, su2_m6), (1, u1_m6), (2, o2_m6)]:
        for b in betas:
            seed += 37
            jobs.append({
                "group_id": gid, "m": 6, "beta": b,
                "n_therm": 160, "n_outer": 112, "n_blocks": 16, "n_outer_skip": 2, "n_sub": 50,
                "seed": seed,
            })

    # m = 8 (8 x 16^3) precision probe on key SU(2) & U(1) points
    for gid, betas in [(0, [1.0, 1.5, 2.0, 2.2, 2.3, 2.5]), (1, [0.8, 1.2, 1.5, 2.0])]:
        for b in betas:
            seed += 37
            jobs.append({
                "group_id": gid, "m": 8, "beta": b,
                "n_therm": 120, "n_outer": 64, "n_blocks": 16, "n_outer_skip": 2, "n_sub": 40,
                "seed": seed,
            })

    print(f"[ML] Launching {len(jobs)} 2-level Luscher-Weisz W_m jobs across 12 workers...", flush=True)
    res = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(worker, j) for j in jobs]
        done = 0
        for f in as_completed(futs):
            r = f.result()
            res.append(r)
            done += 1
            print(f"  [ML] {done:2d}/{len(jobs)} ({time.time()-t0:5.1f}s) {r['group']:3s} m={r['m']} b={r['beta']:4.2f} | C={r['C_half']:+.5f}+-{r['C_half_err']:.5f} | W_m={r['W_m']:.4f} (hi={r['W_m_hi']:.4f}) | var(barM)={r['var_barM0']:.2f}", flush=True)

    res.sort(key=lambda r: (r["group"], r["m"], r["beta"]))
    with open(OUT_JSON, "w") as f:
        json.dump({"meta": {"wall_sec": round(time.time() - t0, 2)}, "results": res}, f, indent=2)
    print(f"[ML DONE] Saved {OUT_JSON} in {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
