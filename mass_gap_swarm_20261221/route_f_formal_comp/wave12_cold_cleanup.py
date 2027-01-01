#!/usr/bin/env python3
"""
Fast 12-core Cold-Start Equilibrium Pass for Wave 12 Exp 2B & 2C
Eliminates hot-start metastable 2pi Dirac-flux sheets (E = 2pi^2 = 19.74) and
Z_2 Alice-string sheets (E ~ 2 L^2) in Coulomb-phase 4D U(1) and 4D O(2)!
"""
import ctypes, json, math, pathlib, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

BASE_DIR = pathlib.Path(__file__).resolve().parent
LIB_PATH = BASE_DIR / "_wave12_chasm_lab_kernel.so"
MAIN_JSON = BASE_DIR / "wave12_chasm_mc_results.json"
OUT_JSON = BASE_DIR / "wave12_cold_cleanup_results.json"

GROUP_NAMES = {0: "SU2", 1: "U1", 2: "O2"}


def load_lib():
    lib = ctypes.CDLL(str(LIB_PATH))
    lib.run_sym27_rg_flow.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_thooft_twist_energy.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    return lib


def worker_2B(job):
    gid, L_fine, beta, do_block, n_therm, n_meas, n_skip, n_or, n_blocks, seed = job
    lib = load_lib()
    out = np.zeros(16, dtype=np.float64)
    lib.run_sym27_rg_flow(
        gid, L_fine, float(beta), do_block,
        n_therm, n_meas, n_skip, n_or, n_blocks, ctypes.c_uint64(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "group": GROUP_NAMES[gid], "gid": gid, "L_fine": L_fine, "beta": beta,
        "fine_plaq": float(out[0]), "fine_plaq_err": float(out[1]),
        "fine_b_sd": float(out[2]), "fine_b_sd_err": float(out[3]),
        "blk_plaq":  float(out[4]), "blk_plaq_err":  float(out[5]),
        "blk_rect":  float(out[6]), "blk_rect_err":  float(out[7]),
        "blk_b_sd":  float(out[8]), "blk_b_sd_err":  float(out[9]),
        "B_norm":    float(out[10]), "B_norm_err":   float(out[11]),
        "Re_PB":     float(out[12]), "Re_PB_err":    float(out[13]),
        "fine_rect": float(out[14]), "fine_rect_err": float(out[15]),
    }


def worker_2C(job):
    gid, L, beta, twist_mode, n_therm, n_meas, n_skip, n_or, n_blocks, seed = job
    lib = load_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_thooft_twist_energy(
        gid, L, float(beta), twist_mode,
        n_therm, n_meas, n_skip, n_or, n_blocks, ctypes.c_uint64(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "group": GROUP_NAMES[gid], "gid": gid, "L": L, "beta": beta, "twist": twist_mode & 1,
        "S_mean": float(out[0]), "S_err": float(out[1]),
        "plaq_mean": float(out[2]), "plaq_err": float(out[3]),
    }


def main():
    t0 = time.time()
    # Self-check uniform pi-flux classical energy (0 sweeps, 1 meas -> exact classical S!)
    lib = load_lib()
    for L in [4, 6]:
        o_per = np.zeros(4); o_tw = np.zeros(4)
        lib.run_thooft_twist_energy(1, L, 100.0, 2, 0, 1, 0, 0, 1, 1, o_per.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        lib.run_thooft_twist_energy(1, L, 100.0, 3, 0, 1, 0, 0, 1, 1, o_tw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        dE_cl = o_per[0] - o_tw[0]
        exact_cl = (L ** 4) * (1.0 - math.cos(math.pi / (L * L)))
        print(f"Classical pi-flux check L={L}: dE_cl = {dE_cl:.10f}, exact = {exact_cl:.10f} (err={abs(dE_cl-exact_cl):.2e})", flush=True)
        assert abs(dE_cl - exact_cl) < 1e-9

    # Cold-start 2B-rg for U(1) & O(2) at b >= 1.5 + SU(2) check at b=6.0
    rg_betas = [1.5, 2.0, 2.3, 2.6, 3.0, 4.0, 5.0, 6.0]
    jobs_2B = []
    seed = 90010001
    for gid in [1, 2]:
        for b in rg_betas:
            jobs_2B.append((gid, 8, b, 2, 250, 800, 2, 3, 16, seed)); seed += 1
    jobs_2B.append((0, 8, 6.0, 2, 250, 800, 2, 3, 16, seed)); seed += 1

    # Cold-start 2C for U(1) & O(2) on 4^4 & 6^4 across b in [1.0, 2.6] (and SU(2) check at b=2.6)
    tw_betas = [1.0, 1.2, 1.4, 1.5, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6]
    jobs_2C = []
    for L in [4, 6]:
        nm = 10000 if L == 4 else 4000
        for gid in [1, 2]:
            for b in tw_betas:
                for tm in [2, 3]:
                    jobs_2C.append((gid, L, b, tm, 250, nm, 2, 2, 20, seed)); seed += 1

    print(f"Running cold-start pass: 2B={len(jobs_2B)}, 2C={len(jobs_2C)} on 12 cores...", flush=True)
    with ProcessPoolExecutor(max_workers=12) as ex:
        res_2B = list(ex.map(worker_2B, jobs_2B))
        print(f"  Cold 2B done in {time.time()-t0:.1f}s", flush=True)
        t1 = time.time()
        res_2C = list(ex.map(worker_2C, jobs_2C))
        print(f"  Cold 2C done in {time.time()-t1:.1f}s", flush=True)

    # Combine cold 2C (b >= 1.0) with hot 2C (b < 1.0 from main JSON) for exact Delta F_twist
    main_data = json.loads(MAIN_JSON.read_text())
    hot_tw = {(r["group"], r["L"], r["beta"]): r for r in main_data["exp2C_thooft_twist"]}
    cold_map = {(r["group"], r["L"], r["beta"], r["twist"]): r for r in res_2C}

    all_betas = [0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.5, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6]
    tw_clean = []
    for L in [4, 6]:
        for gname in ["SU2", "O2", "U1"]:
            b_nodes = [0.0]; y_nodes = [0.0]; e_nodes = [0.0]
            for b in all_betas:
                if gname == "SU2" or b < 1.0 or (gname == "O2" and b <= 1.5):
                    # Confined phase: hot start is equilibrium (in O(2), beta_c = 1.504 -> b <= 1.5 is confined!)
                    hr = hot_tw[(gname, L, b)]
                    dE, dE_err = hr["dE_twist"], hr["dE_twist_err"]
                    src = "hot"
                else:
                    rp = cold_map[(gname, L, b, 0)]
                    rt = cold_map[(gname, L, b, 1)]
                    dE = rp["S_mean"] - rt["S_mean"]
                    dE_err = math.sqrt(rp["S_err"] ** 2 + rt["S_err"] ** 2)
                    src = "cold"
                b_nodes.append(b); y_nodes.append(dE); e_nodes.append(dE_err)
                k = len(b_nodes) - 1
                F_val = 0.0
                w_node = [0.0] * (k + 1)
                for j in range(1, k + 1):
                    h = 0.5 * (b_nodes[j] - b_nodes[j - 1])
                    F_val += h * (y_nodes[j - 1] + y_nodes[j])
                    w_node[j - 1] += h; w_node[j] += h
                F_err = math.sqrt(sum((w_node[j] * e_nodes[j]) ** 2 for j in range(1, k + 1)))
                tw_clean.append({
                    "group": gname, "L": L, "beta": b, "src": src,
                    "dE_twist": dE, "dE_twist_err": dE_err,
                    "dF_twist": F_val, "dF_twist_err": F_err,
                })

    OUT_JSON.write_text(json.dumps({"cold_2B": res_2B, "clean_2C": tw_clean}, indent=2))
    print(f"\n=== COLD-START 2B (8^4 -> 4^4 sym27, ZERO frozen sheets!) ===", flush=True)
    for g in ["SU2", "U1", "O2"]:
        for r in [x for x in res_2B if x["group"] == g]:
            print(f"  {g:3s} b={r['beta']:4.1f} | <Re U_p>={r['fine_plaq']:.4f} -> <Re V_p>={r['blk_plaq']:.4f} "
                  f"| b_SD(fine)={r['fine_b_sd']:.3f} | b_eff^SD={r['blk_b_sd']:.3f}+-{r['blk_b_sd_err']:.3f} "
                  f"(ratio={r['blk_b_sd']/r['beta']:.3f}) | <|B|>={r['B_norm']:.4f} <RePB>={r['Re_PB']:.4f}", flush=True)

    print(f"\n=== METASTABILITY-FREE 2C: 't HOOFT Z_2-TWIST FREE ENERGY ===", flush=True)
    for L in [4, 6]:
        print(f"\n--- L={L} ({L}^4) [exact U(1) classical pi-flux dE_cl = {L**4*(1-math.cos(math.pi/L**2)):.4f}] ---", flush=True)
        for b in [0.8, 1.0, 1.2, 1.4, 1.5, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6]:
            line = f"  b={b:4.1f} |"
            for g in ["SU2", "O2", "U1"]:
                r = [x for x in tw_clean if x["L"] == L and x["group"] == g and abs(x["beta"] - b) < 1e-9][0]
                line += f" {g}: dE={r['dE_twist']:+6.2f}+-{r['dE_twist_err']:.2f} dF={r['dF_twist']:6.2f}+-{r['dF_twist_err']:.2f} |"
            print(line, flush=True)


if __name__ == "__main__":
    main()
