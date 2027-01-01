#!/usr/bin/env python3
"""
wave13_2star_and_o2_lab.py

Wave 13.5 Dual 12-Core C-MC Lab:
  Part A: Direct 4D O(2) Zero-Action Twist-Eater (U_0=r, U_1=R_{pi/2}) Confirmation
          on 4^4 and 6^4 at b in {2.0, 2.4, 2.6, 3.0, 4.0}, directly verifying Route C
          Theorem W13-2B's equilibrium prediction Delta E_twist^{O(2)}(b) ~ 3/(2b)
          vs metastable SO(2) pi-flux plateau pi^2/2 = 4.9348!
  Part B: Disjoint-Tiling (alpha_2^{disj}) AND Overlapping Interior-Plaquette
          (alpha_2^{ov}) W2 Contraction Probe on Multi-Star Blocks:
            - B_2STAR: 2 diagonally-adjacent even stars (16 spokes, 1 int plaq, 46 bdy pairs)
            - B_4STAR: 4 even stars of a unit 3-cube (32 spokes, 6 int plaqs, 84 bdy pairs)
          for 4D SU(2) vs 4D U(1) across b in {0.6667, 0.75, 0.82, 0.90, 1.00, 1.15, 1.30},
          plus 12-core Adversarial SA search over Z_2 boundary exteriors + independent
          50/50 split-sample re-validation!

Outputs (strictly inside route_f_formal_comp/):
  - wave13_2star_and_o2_results.json
"""
import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import ctypes
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.linalg import eigh

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(BASE_DIR, "_wave13_2star_and_o2_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave13_2star_and_o2_results.json")

PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
assert len(PAIRS_8) == 24

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        lib.o2_twisteater_confirm.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dp,
        ]
        lib.o2_twisteater_confirm.restype = ctypes.c_int

        sig_blk = [
            ctypes.c_int, ctypes.c_int, c_ip, ctypes.c_int, c_ip,
            c_dp, c_dp, ctypes.c_double, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.block_measure_w2_su2.argtypes = sig_blk
        lib.block_measure_w2_su2.restype = ctypes.c_int
        lib.block_measure_w2_u1.argtypes = sig_blk
        lib.block_measure_w2_u1.restype = ctypes.c_int
        _LIB = lib
    return _LIB


# =============================================================================
# Part A: 4D O(2) Zero-Action Twist-Eater Worker
# =============================================================================
def run_o2_twist_job(args):
    L, beta, init_mode, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    stats = np.zeros(6, dtype=np.float64)
    rc = lib.o2_twisteater_confirm(
        int(L), float(beta), int(init_mode),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        stats.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    assert rc == 0
    mode_names = {0: "untwisted_cold", 1: "twisted_piflux_cold", 2: "twisted_twisteater", 3: "twisted_hot"}
    return {
        "L": L, "beta": round(float(beta), 4), "init_mode": mode_names[init_mode],
        "mean_Sw": round(float(stats[0]), 5), "se_Sw": round(float(stats[1]), 5),
        "mean_alice_dens": round(float(stats[2]), 6), "mean_plaq": round(float(stats[3]), 6),
        "init_Sw": round(float(stats[4]), 8), "init_alice_cnt": round(float(stats[5]), 3),
    }


# =============================================================================
# Part B: Multi-Star Block Geometry Builder (B_2STAR & B_4STAR)
# =============================================================================
def lap_pinv_sqrt(n_nodes, edges):
    L = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    for a, b in edges:
        L[a, a] += 1.0; L[b, b] += 1.0
        L[a, b] -= 1.0; L[b, a] -= 1.0
    ev, U = eigh(L)
    sr = np.where(ev > 1e-9, ev ** -0.5, 0.0)
    return (U * sr[None, :]) @ U.T  # symmetric R with R^T R = L^+


def build_block_geometry(block_name):
    if block_name == "B_2STAR":
        n_stars = 2
        int_plaqs = [(0*8 + 0, 0*8 + 2, 1*8 + 3, 1*8 + 1)]
    elif block_name == "B_4STAR":
        n_stars = 4
        int_plaqs = [
            (0*8 + 0, 0*8 + 2, 1*8 + 3, 1*8 + 1),  # z=0
            (0*8 + 0, 0*8 + 4, 2*8 + 5, 2*8 + 1),  # y=0
            (0*8 + 2, 0*8 + 4, 3*8 + 5, 3*8 + 3),  # x=0
            (1*8 + 3, 1*8 + 4, 2*8 + 5, 2*8 + 2),  # x=1
            (1*8 + 1, 1*8 + 4, 3*8 + 5, 3*8 + 0),  # y=1
            (2*8 + 1, 2*8 + 2, 3*8 + 3, 3*8 + 0),  # z=1
        ]
    else:
        raise ValueError(block_name)

    int_set_by_star = [set() for _ in range(n_stars)]
    for a1, a2, b1, b2 in int_plaqs:
        sA, la1, la2 = a1 // 8, a1 % 8, a2 % 8
        sB, lb1, lb2 = b1 // 8, b1 % 8, b2 % 8
        int_set_by_star[sA].add((min(la1, la2), max(la1, la2)))
        int_set_by_star[sB].add((min(lb1, lb2), max(lb1, lb2)))

    bdy_pairs = []
    Lbdy_sr = np.zeros((n_stars, 8, 8), dtype=np.float64)
    Lint_sr = np.zeros((n_stars, 8, 8), dtype=np.float64)
    for s in range(n_stars):
        b_edges = []
        for (a, b) in PAIRS_8:
            if (a, b) not in int_set_by_star[s]:
                b_edges.append((a, b))
                bdy_pairs.append((8 * s + a, 8 * s + b))
        Lbdy_sr[s] = lap_pinv_sqrt(8, b_edges)
        Lint_sr[s] = lap_pinv_sqrt(8, list(int_set_by_star[s]))

    n_bdy = len(bdy_pairs)
    n_int_pairs = 2 * len(int_plaqs)
    ov_mult = math.sqrt(n_bdy / float(n_int_pairs))  # sqrt(23) for B_2STAR, sqrt(7) for B_4STAR!
    return {
        "name": block_name,
        "n_stars": n_stars,
        "n_bdy": n_bdy,
        "n_int_plaqs": len(int_plaqs),
        "n_int_pairs": n_int_pairs,
        "ov_mult": ov_mult,
        "bdy_pairs": np.array(bdy_pairs, dtype=np.int32),
        "int_plaqs": np.array(int_plaqs, dtype=np.int32),
        "Lbdy_sr": np.ascontiguousarray(Lbdy_sr, dtype=np.float64),
        "Lint_sr": np.ascontiguousarray(Lint_sr, dtype=np.float64),
        "int_set_by_star": int_set_by_star,
    }


def make_block_signs(geom, fam_name):
    n_bdy = geom["n_bdy"]
    bp = geom["bdy_pairs"]
    signs = np.ones(n_bdy, dtype=np.float64)
    if fam_name == "FLAT":
        return signs
    if fam_name == "ANTI0":
        signs[0] = -1.0
        return signs
    if fam_name == "ANTI_ALL":
        signs[:] = -1.0
        return signs
    if fam_name == "STAR_3PLUS3":
        s33 = {(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 7)}
        for q in range(n_bdy):
            a, b = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
            if (min(a, b), max(a, b)) in s33:
                signs[q] = -1.0
        return signs
    if fam_name == "CHAMP_5NEG_EXT":
        # Purely exterior spokes avoiding internal spokes {0,2,4} on star 0!
        # Map (0,2,5,6,7) -> (6,1,3,7,5)? Wait: check valid K_{2,2,2,2} edges avoiding {0,2,4}:
        # Available exterior spokes on star 0: {1, 3, 5, 6, 7} (1=-x, 3=-y, 5=-z, 6=+w, 7=-w)!
        # Put CHAMP_5NEG on {6(deg3), 7(opp to 6? no, put deg3 on 6, opp pair {1,0} avoided -> use {6,7} as opp pair!)
        # Wait: {1, 3, 5, 6, 7}: put 6(deg3) -> (6,1),(6,3),(6,5) AND 7(opp to 6) -> (7,1),(7,3) -> 5 edges completely exterior!
        c5_ext = {(1, 6), (3, 6), (5, 6), (1, 7), (3, 7)}
        for q in range(n_bdy):
            st = int(bp[q, 0]) // 8
            a, b = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
            if st == 0 and (min(a, b), max(a, b)) in c5_ext:
                signs[q] = -1.0
        return signs
    if fam_name == "DOUBLE_WELL_CUT":
        dwc = {(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)}
        for q in range(n_bdy):
            a, b = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
            if (min(a, b), max(a, b)) in dwc:
                signs[q] = -1.0
        return signs
    if fam_name == "INT_STRESS":
        # Put exact 50/50 +/- tug-of-war specifically on boundary edges touching INTERNAL spokes!
        for q in range(n_bdy):
            st = int(bp[q, 0]) // 8
            a, b = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
            int_sp = set()
            for u, v in geom["int_set_by_star"][st]:
                int_sp.add(u); int_sp.add(v)
            if (a in int_sp) ^ (b in int_sp):
                other = b if a in int_sp else a
                if (other & 1) == 1:
                    signs[q] = -1.0
        return signs
    raise ValueError(fam_name)


def pool_blk_mats(bm, bB, bAb, bAi, idxs):
    ms = bm[idxs]
    mu = ms.mean(axis=0)
    dm = ms - mu
    B = bB[idxs].mean(axis=0) + (dm.T @ dm) / len(idxs)
    B = 0.5 * (B + B.T)
    Ab = 0.5 * (bAb[idxs].mean(axis=0) + bAb[idxs].mean(axis=0).T)
    Ai = 0.5 * (bAi[idxs].mean(axis=0) + bAi[idxs].mean(axis=0).T)
    return B, Ab, Ai


def analyze_block_w2(group, geom, beta, signs, bm, bB, bAb, bAi):
    """50/50 split-sample out-of-sample alpha_2^{disj} AND alpha_2^{ov} + block SEs!"""
    nblk = bm.shape[0]
    half = nblk // 2
    idxA = list(range(0, half))
    idxB = list(range(half, nblk))
    d_G = 4 if group == "SU2" else 2
    M_bdy = d_G * geom["n_bdy"]
    M_int = d_G * geom["n_int_pairs"]

    # Tangent projection Ptan on W_bdy (for signs in {+1,-1}, W_q = (s_q, 0, ...) so Ptan kills c=0!)
    keep_tan = np.array([q * d_G + c for q in range(geom["n_bdy"]) for c in range(1, d_G)], dtype=np.int64)

    BA, AbA, AiA = pool_blk_mats(bm, bB, bAb, bAi, idxA)
    BB, AbB, AiB = pool_blk_mats(bm, bB, bAb, bAi, idxB)

    def fit_and_eval(B_tr, A_tr, B_te, A_te, row_sl, col_idx):
        evA, UA = eigh(A_tr)
        keepA = evA > 1e-6 * max(evA[-1], 1e-12)
        Wa = UA[:, keepA] * (evA[keepA] ** -0.5)
        C_tr = B_tr[row_sl, :][:, col_idx]
        u_s, _, _ = np.linalg.svd(Wa.T @ C_tr, full_matrices=False)
        d_opt = Wa @ u_s[:, 0]
        C_te = B_te[row_sl, :][:, col_idx]
        val_te = beta * float(np.linalg.norm(C_te.T @ d_opt)) / math.sqrt(max(float(d_opt @ A_te @ d_opt), 1e-15))
        return d_opt, val_te

    sl_bdy = slice(0, M_bdy)
    sl_int = slice(M_bdy, M_bdy + M_int)

    # 1. Disjoint tiling alpha_2^{disj}
    dA_disj, vAB_disj = fit_and_eval(BA, AbA, BB, AbB, sl_bdy, keep_tan)
    dB_disj, vBA_disj = fit_and_eval(BB, AbB, BA, AbA, sl_bdy, keep_tan)
    a2_disj = 0.5 * (vAB_disj + vBA_disj)
    blk_disj = []
    for i in range(nblk):
        du = dB_disj if i < half else dA_disj
        Ci = bB[i][sl_bdy, :][:, keep_tan]
        blk_disj.append(beta * float(np.linalg.norm(Ci.T @ du)) / math.sqrt(max(float(du @ bAb[i] @ du), 1e-15)))
    a2_disj_se = float(np.std(blk_disj, ddof=1) / math.sqrt(nblk))

    # 2. Overlapping interior-plaquette alpha_2^{ov} = sqrt(n_bdy / n_int_pairs) * alpha_{int <- bdy}
    dA_ov, vAB_ov = fit_and_eval(BA, AiA, BB, AiB, sl_int, keep_tan)
    dB_ov, vBA_ov = fit_and_eval(BB, AiB, BA, AiA, sl_int, keep_tan)
    raw_int = 0.5 * (vAB_ov + vBA_ov)
    a2_ov = geom["ov_mult"] * raw_int
    blk_ov = []
    for i in range(nblk):
        du = dB_ov if i < half else dA_ov
        Ci = bB[i][sl_int, :][:, keep_tan]
        blk_ov.append(geom["ov_mult"] * beta * float(np.linalg.norm(Ci.T @ du)) / math.sqrt(max(float(du @ bAi[i] @ du), 1e-15)))
    a2_ov_se = float(np.std(blk_ov, ddof=1) / math.sqrt(nblk))

    return {
        "a2_disj": round(a2_disj, 5), "a2_disj_se": round(a2_disj_se, 5),
        "a2_ov": round(a2_ov, 5), "a2_ov_se": round(a2_ov_se, 5),
        "a2_int_raw": round(raw_int, 5),
    }


def eval_block_signs(block_name, group, beta, signs, n_therm, n_meas, n_skip, n_blocks, seed):
    geom = build_block_geometry(block_name)
    lib = get_lib()
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)
    d_G = 4 if group == "SU2" else 2
    M_bdy = d_G * geom["n_bdy"]
    M_int = d_G * geom["n_int_pairs"]
    M = M_bdy + M_int

    bm = np.zeros((n_blocks, M), dtype=np.float64)
    bB = np.zeros((n_blocks, M, M), dtype=np.float64)
    bAb = np.zeros((n_blocks, M_bdy, M_bdy), dtype=np.float64)
    bAi = np.zeros((n_blocks, M_int, M_int), dtype=np.float64)
    summ = np.zeros(4, dtype=np.float64)

    if group == "SU2":
        W = np.zeros((geom["n_bdy"], 4), dtype=np.float64)
        W[:, 0] = signs
        rc = lib.block_measure_w2_su2(
            geom["n_stars"], geom["n_bdy"], geom["bdy_pairs"].ctypes.data_as(c_ip),
            geom["n_int_plaqs"], geom["int_plaqs"].ctypes.data_as(c_ip),
            geom["Lbdy_sr"].ctypes.data_as(c_dp), geom["Lint_sr"].ctypes.data_as(c_dp),
            float(beta), W.ctypes.data_as(c_dp),
            int(n_therm), int(n_meas), int(n_skip), int(n_blocks), int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bAb.ctypes.data_as(c_dp), bAi.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
    else:
        W_ang = np.where(signs > 0.0, 0.0, math.pi).astype(np.float64)
        rc = lib.block_measure_w2_u1(
            geom["n_stars"], geom["n_bdy"], geom["bdy_pairs"].ctypes.data_as(c_ip),
            geom["n_int_plaqs"], geom["int_plaqs"].ctypes.data_as(c_ip),
            geom["Lbdy_sr"].ctypes.data_as(c_dp), geom["Lint_sr"].ctypes.data_as(c_dp),
            float(beta), W_ang.ctypes.data_as(c_dp),
            int(n_therm), int(n_meas), int(n_skip), int(n_blocks), int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bAb.ctypes.data_as(c_dp), bAi.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
    assert rc == 0
    res = analyze_block_w2(group, geom, beta, signs, bm, bB, bAb, bAi)
    res["bdy_act"] = round(float(summ[0]), 5)
    res["int_act"] = round(float(summ[1]), 5)
    return res


def run_block_grid_job(args):
    block_name, group, beta, fam_name, signs, n_therm, n_meas, n_skip, n_blocks, seed = args
    res = eval_block_signs(block_name, group, beta, signs, n_therm, n_meas, n_skip, n_blocks, seed)
    res["block"] = block_name
    res["group"] = group
    res["beta"] = round(float(beta), 6)
    res["family"] = fam_name
    return res


def run_block_sa_worker(args):
    block_name, group, beta, obj, start_fam, n_iters, seed = args
    rng = np.random.default_rng(seed)
    geom = build_block_geometry(block_name)
    n_bdy = geom["n_bdy"]
    if start_fam == "RANDOM_Z2":
        s_cur = rng.choice([-1.0, 1.0], size=n_bdy)
    else:
        s_cur = make_block_signs(geom, start_fam).copy()

    def fast_eval(sc, ev_seed):
        n_m = 8000 if block_name == "B_2STAR" else 6000
        m = eval_block_signs(block_name, group, beta, sc, 300, n_m, 2, 4, ev_seed)
        return (m["a2_disj"] if obj == "disj" else m["a2_ov"]), m

    best_sc, best_m = fast_eval(s_cur, seed * 1000 + 1)
    best_s = s_cur.copy()
    cur_sc = best_sc

    for it in range(n_iters):
        s_prop = s_cur.copy()
        k_fl = 1 if rng.random() < 0.7 else 2
        idxs = rng.choice(n_bdy, size=k_fl, replace=False)
        s_prop[idxs] *= -1.0
        sc, m = fast_eval(s_prop, seed * 1000 + it + 2)
        temp = 0.03 * (1.0 - it / max(n_iters, 1)) + 0.003
        if sc > cur_sc or rng.random() < math.exp((sc - cur_sc) / temp):
            s_cur = s_prop; cur_sc = sc
            if sc > best_sc:
                best_sc = sc; best_s = s_prop.copy(); best_m = m

    return {
        "block": block_name, "group": group, "beta": beta, "obj": obj, "start": start_fam,
        "best_score": round(best_sc, 5), "best_signs": best_s.tolist(),
    }


def main():
    t0 = time.time()
    print("=" * 80)
    print("WAVE 13.5: O(2) ZERO-ACTION TWIST-EATER CONFIRMATION + 2-STAR / 4-STAR W2 PROBE")
    print("=" * 80)

    # =========================================================================
    # PART A: 4D O(2) ZERO-ACTION TWIST-EATER DIRECT C-MC CONFIRMATION
    # =========================================================================
    tA = time.time()
    o2_jobs = []
    sd = 30000
    for L, n_m in [(4, 24000), (6, 8000)]:
        for beta in [2.0, 2.4, 2.6, 3.0, 4.0]:
            for mode in [0, 1, 2]:  # untwisted cold, twisted pi-flux cold, twisted twist-eater!
                sd += 1
                o2_jobs.append((L, beta, mode, 1500, n_m, 2, sd))

    print(f"[PART A] Launching {len(o2_jobs)} 4D O(2) torus twist-eater confirmation runs across 12 workers...")
    o2_res = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for r in ex.map(run_o2_twist_job, o2_jobs):
            o2_res.append(r)
    print(f"  Part A done in {time.time() - tA:.1f}s!")

    o2_by = {(r["L"], r["beta"], r["init_mode"]): r for r in o2_res}
    o2_summary = []
    print("\n--- PART A: 4D O(2) ZERO-ACTION TWIST-EATER vs METASTABLE PI-FLUX ---")
    print(f"{'L':>2s} | {'b':>4s} | {'initSw(eat)':>11s} | {'dE_eat (MC)':>14s} | {'3/(2b) pred':>11s} | {'dE_piflux (MC)':>14s} | {'alice(eat)':>10s}")
    for L in [4, 6]:
        for b in [2.0, 2.4, 2.6, 3.0, 4.0]:
            u = o2_by[(L, b, "untwisted_cold")]
            pf = o2_by[(L, b, "twisted_piflux_cold")]
            et = o2_by[(L, b, "twisted_twisteater")]
            assert et["init_Sw"] < 1e-10 and et["init_alice_cnt"] == 0.0, f"Twist-eater not zero-action: {et}"
            dE_et = et["mean_Sw"] - u["mean_Sw"]
            se_et = math.hypot(et["se_Sw"], u["se_Sw"])
            dE_pf = pf["mean_Sw"] - u["mean_Sw"]
            se_pf = math.hypot(pf["se_Sw"], u["se_Sw"])
            pred = 1.5 / b
            o2_summary.append({
                "L": L, "beta": b,
                "init_Sw_twisteater": et["init_Sw"], "init_alice_twisteater": et["init_alice_cnt"],
                "dE_twisteater": round(dE_et, 4), "se_twisteater": round(se_et, 4),
                "pred_3_over_2b": round(pred, 4),
                "dE_piflux": round(dE_pf, 4), "se_piflux": round(se_pf, 4),
                "alice_dens_twisteater": et["mean_alice_dens"],
                "alice_dens_untwisted": u["mean_alice_dens"],
            })
            print(f"{L:2d} | {b:4.1f} | {et['init_Sw']:11.2e} | {dE_et:+6.3f}+/-{se_et:.3f} | {pred:11.4f} | {dE_pf:+6.3f}+/-{se_pf:.3f} | {et['mean_alice_dens']:10.6f}")

    # =========================================================================
    # PART B: B_2STAR & B_4STAR DISJOINT + OVERLAPPING W2 CONTRACTION PROBE
    # =========================================================================
    tB = time.time()
    BETAS = [2.0 / 3.0, 0.75, 0.82, 0.90, 1.00, 1.15, 1.30]
    FAMS = ["FLAT", "ANTI0", "STAR_3PLUS3", "CHAMP_5NEG_EXT", "DOUBLE_WELL_CUT", "INT_STRESS", "ANTI_ALL"]

    # Self-test Haar b -> 0 for B_2STAR and B_4STAR
    g2 = build_block_geometry("B_2STAR")
    g4 = build_block_geometry("B_4STAR")
    h2 = eval_block_signs("B_2STAR", "SU2", 0.001, np.ones(g2["n_bdy"]), 200, 16000, 2, 8, 501)
    print(f"\n[SELF-TEST B_2STAR Haar b=0.001]: a2_disj/b={h2['a2_disj']/0.001:.4f} (1-star exact 0.5345), a2_ov={h2['a2_ov']:.5f} (O(b^2)~0)")

    b_jobs = []
    sd = 60000
    for bname, n_m in [("B_2STAR", 28000), ("B_4STAR", 16000)]:
        geom = build_block_geometry(bname)
        for group in ["SU2", "U1"]:
            for beta in BETAS:
                for fam in FAMS:
                    if group == "U1" and fam not in ("FLAT", "ANTI0", "STAR_3PLUS3", "INT_STRESS"):
                        continue
                    sd += 1
                    signs = make_block_signs(geom, fam)
                    b_jobs.append((bname, group, beta, fam, signs, 1000, n_m, 2, 8, sd))

    print(f"\n[PART B1] Launching {len(b_jobs)} multi-star W2 grid runs (B_2STAR + B_4STAR, SU2 + U1) across 12 workers...")
    blk_grid = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for idx, r in enumerate(ex.map(run_block_grid_job, b_jobs), 1):
            blk_grid.append(r)
            if idx % 40 == 0 or idx == len(b_jobs):
                print(f"  Part B1 progress: {idx}/{len(b_jobs)} ({time.time() - tB:.1f}s)")

    # Print B_2STAR and B_4STAR SU(2) Disjoint AND Overlapping tables!
    bg = {(r["block"], r["group"], r["beta"], r["family"]): r for r in blk_grid}
    for bname in ["B_2STAR", "B_4STAR"]:
        print(f"\n--- {bname} 4D SU(2): DISJOINT alpha_2^{{disj}}  /  OVERLAPPING alpha_2^{{ov}} ---")
        hdr = f"{'b':>6s} | " + " | ".join(f"{f[:10]:>13s}" for f in FAMS)
        print(hdr)
        for b in BETAS:
            br = round(float(b), 6)
            vals = [f"{bg[(bname,'SU2',br,f)]['a2_disj']:.3f}/{bg[(bname,'SU2',br,f)]['a2_ov']:.3f}" for f in FAMS]
            print(f"{b:6.4f} | " + " | ".join(vals))

    # =========================================================================
    # PART B2: ADVERSARIAL SA SEARCH ON B_2STAR & B_4STAR (BOTH disj AND ov!)
    # =========================================================================
    tS = time.time()
    sa_jobs = []
    sd = 80000
    # Focus SA search on SU(2) at b = 0.82 and b = 1.00 for BOTH B_2STAR and B_4STAR, BOTH disj & ov!
    for bname, n_it in [("B_2STAR", 35), ("B_4STAR", 25)]:
        for beta in [0.82, 1.00]:
            for obj, starts in [
                ("disj", ["CHAMP_5NEG_EXT", "STAR_3PLUS3", "RANDOM_Z2"]),
                ("ov",   ["INT_STRESS", "STAR_3PLUS3", "FLAT", "RANDOM_Z2"]),
            ]:
                for st in starts:
                    sd += 1
                    sa_jobs.append((bname, "SU2", beta, obj, st, n_it, sd))

    print(f"\n[PART B2] Launching {len(sa_jobs)} adversarial Z_2 SA chains on B_2STAR & B_4STAR across 12 workers...")
    sa_raw = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for idx, r in enumerate(ex.map(run_block_sa_worker, sa_jobs), 1):
            sa_raw.append(r)
            if idx % 12 == 0 or idx == len(sa_jobs):
                print(f"  Part B2 progress: {idx}/{len(sa_jobs)} ({time.time() - tS:.1f}s)")

    # Independently re-validate the SA champions across b in [0.75, 0.82, 0.90, 1.00, 1.15, 1.30] with N=40,000 / 24,000!
    tV = time.time()
    val_jobs = []
    sd = 90000
    sa_champs = {}
    for bname, n_m in [("B_2STAR", 40000), ("B_4STAR", 24000)]:
        for obj in ["disj", "ov"]:
            cands = [r for r in sa_raw if r["block"] == bname and r["obj"] == obj and abs(r["beta"] - 1.00) < 1e-4]
            best = max(cands, key=lambda r: r["best_score"])
            signs = np.array(best["best_signs"], dtype=np.float64)
            sa_champs[f"{bname}_{obj}"] = {"n_neg": int(np.sum(signs < 0)), "signs": signs.tolist()}
            for beta in [2.0/3.0, 0.75, 0.82, 0.90, 1.00, 1.15, 1.30]:
                sd += 1
                val_jobs.append((bname, "SU2", beta, f"ADV_{obj}", signs, 1500, n_m, 8, 8 if False else 8, sd))

    # Fix tuple n_skip=2, n_blocks=8
    val_jobs = [(j[0], j[1], j[2], j[3], j[4], j[5], j[6], 2, 8, j[9]) for j in val_jobs]
    print(f"[PART B3] Independently re-validating {len(val_jobs)} adversarial SA champions across 12 workers...")
    sa_validated = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for r in ex.map(run_block_grid_job, val_jobs):
            sa_validated.append(r)
    print(f"  Part B3 done in {time.time() - tV:.1f}s!")

    print("\n--- PART B3: INDEPENDENT RE-VALIDATION OF ADVERSARIAL SA CHAMPIONS (SU(2)) ---")
    for bname in ["B_2STAR", "B_4STAR"]:
        for obj in ["disj", "ov"]:
            pts = sorted([r for r in sa_validated if r["block"] == bname and r["family"] == f"ADV_{obj}"], key=lambda x: x["beta"])
            print(f"  {bname} ADV_{obj} (n_neg={sa_champs[f'{bname}_{obj}']['n_neg']}):")
            for r in pts:
                print(f"    b={r['beta']:.4f}: a2_disj={r['a2_disj']:.4f}+/-{r['a2_disj_se']:.4f} | a2_ov={r['a2_ov']:.4f}+/-{r['a2_ov_se']:.4f} (raw={r['a2_int_raw']:.4f})")

    # Compute U(1) comparison summary
    print("\n--- 4D U(1) KT-1 CONTROL ON B_2STAR & B_4STAR (a2_disj / a2_ov) ---")
    for bname in ["B_2STAR", "B_4STAR"]:
        for b in [2.0/3.0, 0.82, 1.00, 1.30]:
            br = round(float(b), 6)
            rfl = bg[(bname, "U1", br, "FLAT")]
            rs3 = bg[(bname, "U1", br, "STAR_3PLUS3")]
            ris = bg[(bname, "U1", br, "INT_STRESS")]
            print(f"  {bname} U(1) b={b:.4f}: FLAT={rfl['a2_disj']:.3f}/{rfl['a2_ov']:.3f} | S33={rs3['a2_disj']:.3f}/{rs3['a2_ov']:.3f} | INT_STR={ris['a2_disj']:.3f}/{ris['a2_ov']:.3f}")

    payload = {
        "meta": {"elapsed_sec": round(time.time() - t0, 2)},
        "partA_o2_twisteater_raw": o2_res,
        "partA_o2_twisteater_summary": o2_summary,
        "partB_grid": blk_grid,
        "partB_sa_champions": sa_champs,
        "partB_sa_validated": sorted(sa_validated, key=lambda r: (r["block"], r["family"], r["beta"])),
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nALL DONE in {time.time() - t0:.1f}s! Wrote {OUT_JSON}")


if __name__ == "__main__":
    main()
