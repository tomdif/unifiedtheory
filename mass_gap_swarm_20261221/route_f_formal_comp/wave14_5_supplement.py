#!/usr/bin/env python3
"""
wave14_5_supplement.py

Fast 12-core supplement for Wave 14.5:
  1. [0,3]^4 symmetry-breaking smooth exteriors (MAG_UNIF, NONABELIAN_SHELL) for SU(2), U(1), O(2)
  2. [0,3]^4 high-beta zoom (b = 2.25, 2.50, 2.75) for SU(2) DIRAC_MONOPOLE_SHELL
  3. Saves exact 1-loop asymptotic fits + [0,3]^4 supplement to wave14_5_supplement.json
"""
import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import ctypes, json, math, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import wave14_5_lab as lab

BASE_DIR = os.path.dirname(os.path.abspath(__file__))

def exp_su2(v):
    n = math.sqrt(v[0]*v[0] + v[1]*v[1] + v[2]*v[2])
    if n < 1e-14:
        return np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    s = math.sin(n) / n
    return np.array([math.cos(n), s*v[0], s*v[1], s*v[2]], dtype=np.float64)

def run_shield_custom(args):
    group_name, beta, ext_name, n_therm, n_meas, n_skip, n_blocks, seed = args
    geom = lab.build_box03_geom()
    bdy_links = geom["bdy_links"]
    n_bdy = len(bdy_links)
    lib = lab.load_shield_lib()
    M = 48 if group_name == "U1" else 120
    NG = 288 * 3 if group_name == "SU2" else 288

    if ext_name in ("DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2"):
        W_ext = lab.build_box03_exterior(geom, ext_name, group_name)
    elif ext_name == "MAG_UNIF":
        angles = np.zeros(n_bdy, dtype=np.float64)
        for k, (c, mu) in enumerate(bdy_links):
            if mu == 2:
                angles[k] = 0.5 * c[1]
            elif mu == 3:
                angles[k] = 0.5 * c[2]
        if group_name == "SU2":
            W_ext = np.zeros((n_bdy, 4), dtype=np.float64)
            W_ext[:, 0] = np.cos(angles); W_ext[:, 3] = np.sin(angles)
        elif group_name == "U1":
            W_ext = angles
        else:
            W_ext = (np.zeros(n_bdy, dtype=np.int32), angles)
    elif ext_name == "NONABELIAN_SHELL":
        if group_name == "SU2":
            W_ext = np.zeros((n_bdy, 4), dtype=np.float64)
            for k, (c, mu) in enumerate(bdy_links):
                if mu == 0:
                    W_ext[k] = [1.0, 0.0, 0.0, 0.0]
                else:
                    vec = np.zeros(3); vec[mu - 1] = 0.45
                    W_ext[k] = exp_su2(vec)
        elif group_name == "U1":
            W_ext = np.array([0.45 * (c[(mu+1)%4] - 1.5) for (c, mu) in bdy_links], dtype=np.float64)
        else:
            angles = np.array([0.45 * (c[(mu+1)%4] - 1.5) for (c, mu) in bdy_links], dtype=np.float64)
            W_ext = (np.zeros(n_bdy, dtype=np.int32), angles)
    else:
        raise ValueError(ext_name)

    blk_mF = np.zeros((n_blocks, M), dtype=np.float64)
    blk_mG = np.zeros((n_blocks, NG), dtype=np.float64)
    blk_FG = np.zeros((n_blocks, M, NG), dtype=np.float64)
    blk_Ac = np.zeros((n_blocks, M, M), dtype=np.float64)
    summary = np.zeros(4, dtype=np.float64)
    pe = geom["plaq_e"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    ps = geom["plaq_s"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    ll = geom["loop_len"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    le = geom["loop_e"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    ls = geom["loop_s"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    mF_p = blk_mF.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    mG_p = blk_mG.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    FG_p = blk_FG.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    Ac_p = blk_Ac.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sm_p = summary.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

    if group_name == "SU2":
        rc = lib.box03_measure_su2(pe, ps, ll, le, ls, beta, W_ext.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                   n_therm, n_meas, n_skip, n_blocks, seed, mF_p, mG_p, FG_p, Ac_p, sm_p)
    elif group_name == "U1":
        rc = lib.box03_measure_u1(pe, ps, beta, W_ext.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                  n_therm, n_meas, n_skip, n_blocks, seed, mF_p, mG_p, FG_p, Ac_p, sm_p)
    else:
        Ws, Wth = W_ext
        rc = lib.box03_measure_o2(pe, ps, ll, le, ls, beta,
                                  Ws.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                                  Wth.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                  n_therm, n_meas, n_skip, n_blocks, seed, mF_p, mG_p, FG_p, Ac_p, sm_p)
    assert rc == 0
    M_all, _ = lab.eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac)
    s_full = float(np.linalg.svd(M_all, compute_uv=False)[0])
    cv_vals = []
    for b in range(n_blocks):
        tr = [i for i in range(n_blocks) if i != b]
        M_tr, _ = lab.eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=tr)
        M_te, _ = lab.eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=[b])
        Utr, _, Vttr = np.linalg.svd(M_tr, full_matrices=False)
        cv_vals.append(float(Utr[:, 0] @ (M_te @ Vttr[0, :])))
    s_cv = float(np.mean(cv_vals))
    se_cv = float(np.std(cv_vals, ddof=1) / math.sqrt(n_blocks))
    return {"group": group_name, "beta": beta, "ext": ext_name, "a2_cv": s_cv, "se_cv": se_cv, "a2_raw": s_full, "W_core": float(summary[0])}

def main():
    tasks = []
    sc = 99000
    for grp in ("SU2", "U1", "O2"):
        bs = (1.00, 1.30, 1.50, 1.75, 2.00, 2.25, 2.50) if grp == "SU2" else (1.00, 1.30, 1.50)
        for b in bs:
            for ext in ("MAG_UNIF", "NONABELIAN_SHELL"):
                sc += 1; tasks.append((grp, b, ext, 500, 24000, 2, 8, sc))
    for b in (2.25, 2.50, 2.75):
        sc += 1; tasks.append(("SU2", b, "DIRAC_MONOPOLE_SHELL", 500, 24000, 2, 8, sc))

    t0 = time.time()
    with ProcessPoolExecutor(max_workers=12) as ex:
        supp_res = list(ex.map(run_shield_custom, tasks))
    print(f"Supplement finished in {time.time() - t0:.1f}s ({len(supp_res)} runs)")
    for grp in ("SU2", "U1", "O2"):
        rows = [r for r in supp_res if r["group"] == grp]
        print(f"\n  [{grp} [0,3]^4 Supplement]")
        for r in rows:
            print(f"    b={r['beta']:4.2f} {r['ext']:20s}: a2_cv={r['a2_cv']:.4f}±{r['se_cv']:.4f} (raw={r['a2_raw']:.4f}) | W_core={r['W_core']:.4f}")
    out_p = os.path.join(BASE_DIR, "wave14_5_supplement.json")
    with open(out_p, "w") as f:
        json.dump({"shield_supp": supp_res}, f, indent=2)
    print("Wrote", out_p)

if __name__ == "__main__":
    main()
