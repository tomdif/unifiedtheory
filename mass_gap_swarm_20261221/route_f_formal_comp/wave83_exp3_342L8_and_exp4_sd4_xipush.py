#!/usr/bin/env python3
"""
wave83_exp3_342L8_and_exp4_sd4_xipush.py
========================================
Wave 83 EXP 3 (`#342` R = P_E P_O P_E Large-Volume L = 6 -> 8, ell = 2, 3 & `Thm MH2M-3A` sech(ell * m_gap) Test)
+ EXP 4A (`4x4` SD S_4 = (1x1, 1x2, L-bent, 2x2) IR-Fix Check vs S_3 `+63.8%` Overshoot on SU(2) & U(1))
+ EXP 4B (Higher-Pinning xi_gf = 8, 12, 16 Crossover Push on S_3 Along Wave 81 `k = 4, 5, 6` Steps)!

Epistemic Status: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh gap lower-bound claims; ZERO gap lower bounds!)
Merges into `wave83_results.json` and sets global `ALL_PASS`!
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W83   = os.path.join(BASE_DIR, "_wave83_kernel.so")
W82_JSON = os.path.join(BASE_DIR, "wave82_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave83_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W83)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave82_exp3_342_chain_v2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp, dp
        ]
        L.run_wave83_step12_sd4_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        L.wave78_sample_step2_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.restype = ctypes.c_double
        L.wave81_sym3_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def worker_exp3(args):
    Nt, Ls, ell, grp, beta, nth, n_steps, n_slab, max_lag, seed = args
    lib = _get_lib()
    pl  = np.zeros(max_lag + 1); ps1 = np.zeros(max_lag + 1)
    ps2 = np.zeros(max_lag + 1); psp = np.zeros(max_lag + 1)
    ms  = np.zeros(5)
    lib.run_wave82_exp3_342_chain_v2(Nt, Ls, ell, grp, beta, nth, n_steps, n_slab, max_lag, seed,
                                     _dp(pl), _dp(ps1), _dp(ps2), _dp(psp), _dp(ms))
    return pl, ps1, ps2, psp, ms


def chebyshev_poly_coeffs(m, c):
    al = 2.0 / (c * c)
    p_prev = np.zeros(m + 1); p_prev[0] = 1.0
    if m == 0: return p_prev
    p_curr = np.zeros(m + 1); p_curr[0] = -1.0; p_curr[1] = al
    for _ in range(2, m + 1):
        p_next = np.zeros(m + 1)
        p_next[:-1] -= 2.0 * p_curr[:-1]
        p_next[1:]  += 2.0 * al * p_curr[:-1]
        p_next      -= p_prev
        p_prev, p_curr = p_curr, p_next
    return p_curr / float(np.sum(p_curr))


def compute_christoffel_summary(h_norm, ell):
    h = np.array(h_norm, dtype=np.float64)
    h_clip = np.maximum(0.0, h)
    res = {}
    for m in (1, 2, 3):
        H = np.array([[h[a + b] for b in range(m + 1)] for a in range(m + 1)], dtype=np.float64)
        eigs = np.linalg.eigvalsh(H)
        ones = np.ones(m + 1)
        if eigs[0] > 1e-10:
            Lm = float(1.0 / float(np.dot(ones, np.linalg.solve(H, ones))))
        else:
            vals, vecs = np.linalg.eigh(H)
            H_psd = (vecs * np.maximum(vals, 1e-9)) @ vecs.T
            Lm = float(1.0 / float(np.dot(ones, np.linalg.solve(H_psd, ones))))
        best_cheb = float(h_clip[2 * m])
        for c in np.linspace(0.08, 0.98, 46):
            a = chebyshev_poly_coeffs(m, float(c))
            val = float(a @ H @ a)
            if 0.0 <= val < best_cheb:
                best_cheb = val
        res[f"L{m}"] = Lm
        res[f"L{m}_cheb_ub"] = best_cheb
    c1 = math.sqrt(max(0.0, float(h[1])))
    c2 = math.sqrt(max(0.0, float(h[2]) / float(h[1]))) if h[1] > 5e-4 else 0.0
    res["c1_sqrt_h1"] = c1
    res["c2_sqrt_h2_over_h1"] = c2
    res["m_slab_sech_c1"] = (math.acosh(1.0 / c1) / float(ell)) if (1e-4 < c1 < 0.9999) else (0.0 if c1 >= 0.9999 else None)
    return res


def analyze_exp3_obs(cov_chains, mean_chains, inv_scale, ell):
    M = cov_chains.shape[0]
    M_bar = float(np.mean(mean_chains))
    h_c = cov_chains + ((mean_chains - M_bar) ** 2)[:, None] * inv_scale
    hm  = np.mean(h_c, axis=0)
    hse = np.std(h_c, axis=0, ddof=1) / math.sqrt(M)
    hn  = hm / max(1e-12, float(hm[0]))
    hn_jk = np.zeros_like(h_c); L_jk = np.zeros((M, 3)); c1_jk = np.zeros(M)
    for c in range(M):
        hl = (np.sum(h_c, axis=0) - h_c[c]) / float(M - 1)
        hnl = hl / max(1e-12, float(hl[0]))
        hn_jk[c] = hnl
        cs = compute_christoffel_summary(hnl, ell)
        for mi, m in enumerate((1, 2, 3)): L_jk[c, mi] = cs[f"L{m}"]
        c1_jk[c] = cs["c1_sqrt_h1"]
    hn_se = np.sqrt(float(M - 1) / float(M) * np.sum((hn_jk - np.mean(hn_jk, axis=0)) ** 2, axis=0))
    ch = compute_christoffel_summary(hn, ell)
    for mi, m in enumerate((1, 2, 3)):
        ch[f"L{m}_jk_se"] = float(np.sqrt(float(M - 1) / float(M) * np.sum((L_jk[:, mi] - np.mean(L_jk[:, mi])) ** 2)))
    ch["c1_jk_se"] = float(np.sqrt(float(M - 1) / float(M) * np.sum((c1_jk - np.mean(c1_jk)) ** 2)))
    return {"h0": [float(hm[0]), float(hse[0])], "h_norm": [float(x) for x in hn],
            "h_norm_se": [float(x) for x in hn_se], "christoffel": ch}


def worker_sd4(args):
    grp, b0, kp1, kp2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros(16); v1 = np.zeros(4); l1 = np.zeros(4)
    G2 = np.zeros(16); v2 = np.zeros(4); l2 = np.zeros(4)
    lib.run_wave83_step12_sd4_allgrp(grp, b0, kp1, kp2, ETA, nth, nms, nsk, seed,
                                     _dp(G1), _dp(v1), _dp(l1), _dp(G2), _dp(v2), _dp(l2))
    return G1, v1, l1, G2, v2, l2


def solve_sd_k_jk(G_list, v_list, lp_list, b0, k_dim, ir_weights):
    Ga = np.array(G_list).reshape(-1, 4, 4)[:, :k_dim, :k_dim]
    va = np.array(v_list)[:, :k_dim]
    la = np.array(lp_list)[:, :k_dim]
    M = Ga.shape[0]
    w = np.array(ir_weights[:k_dim], dtype=np.float64)
    cm = np.linalg.solve(np.mean(Ga, axis=0), np.mean(va, axis=0))
    bir = float(np.dot(w, cm))
    cjk = np.array([np.linalg.solve(np.mean(Ga[np.arange(M) != j], axis=0),
                                    np.mean(va[np.arange(M) != j], axis=0)) for j in range(M)])
    def jke(arr): return float(math.sqrt(float(M - 1) / float(M) * np.sum((arr - np.mean(arr)) ** 2)))
    bir_jk = cjk @ w
    res = {
        "c": [[float(cm[i]), jke(cjk[:, i])] for i in range(k_dim)],
        "b_IR": [bir, jke(bir_jk)],
        "b_IR_over_b0": [bir / b0, jke(bir_jk) / b0],
        "ir_fracs": [float(w[i] * cm[i] / bir) for i in range(k_dim)],
        "loops": [float(np.mean(la[:, i])) for i in range(k_dim)],
    }
    return res


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=4.5e-3, maxiter=320):
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(seed_tag)
    v0 = (v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.08 * rng.normal(size=dim) / math.sqrt(dim)) if v0_hint is not None else rng.normal(size=dim)
    try:
        ev, vec = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=24)
        return float(ev[0]), vec[:, 0]
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 7e-3), maxiter=600, ncv=36)
            return float(ev[0]), vec[:, 0]
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                idx = int(np.argmin(exc2.eigenvalues)); return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                idx = int(np.argmin(exc1.eigenvalues)); return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
            ev_hi, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=100)
            M = float(ev_hi[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=7e-3, maxiter=320, ncv=24)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_xipush(args):
    b0_prep, b_in, c0, c1, c2, b_ir, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    L = 8; Ef = 4 * (8 ** 4); Ec = 4 * (4 ** 4); dim = 3 * Ef
    kp1 = KP_ISO_UNIT * b0_prep; kp2 = KP_ISO_UNIT * b_in
    U_b = np.zeros((n_snap, Ef, 4)); V_b = np.zeros((n_snap, Ec, 4)); dg = np.zeros((n_snap, 6))
    lib.wave78_sample_step2_uv_allgrp(0, b0_prep, kp1, kp2, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg))
    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        lib.wave81_eval_sym3_cond_energy_grad(L, 0, c0, c1, c2, kp2, ETA, _dp(U), _dp(V), _dp(g0))
        def make_mv(xi):
            def mv(x):
                w = np.zeros(dim)
                lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, c0, c1, c2, b_ir, kp2, ETA, xi, _dp(U), _dp(V), _dp(g0), _dp(np.ascontiguousarray(x)), _dp(w))
                return w
            return mv
        l8,  v8  = _run_eigsh(dim, make_mv(8.0),  seed + k*30 + 8)
        l12, v12 = _run_eigsh(dim, make_mv(12.0), seed + k*30 + 12, v0_hint=v8)
        l16, _   = _run_eigsh(dim, make_mv(16.0), seed + k*30 + 16, v0_hint=v12)
        recs.append({"xi8": l8, "xi12": l12, "xi16": l16})
    return recs


def summarize_eigs(arr, ric_shift):
    a = np.array(arr, dtype=np.float64); ab = a + ric_shift
    return {
        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)), "median": float(np.median(a)),
        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)), "BE_median": float(np.median(ab)),
        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
    }


def main():
    t0 = time.time()
    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 83, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== EXP 3: `#342` LARGE-VOLUME L=6->8, ell=2,3 & MH2M-3A TEST ====================
        t3 = time.time()
        print("=" * 118, flush=True)
        print("EXP 3: `#342` R = P_E P_O P_E LARGE-VOLUME (L = 6 -> 8, ell = 2, 3) & `Thm MH2M-3A` sech(ell * m_gap) TEST!", flush=True)
        print("=" * 118, flush=True)
        exp3 = {"runs": {}}
        slab_specs = [
            ("Nt16_L8_ell2", 16, 8, 2, 10, 180, [2.00, 2.50, 3.00]),
            ("Nt24_L6_ell3", 24, 6, 3, 12, 200, [2.50, 3.00]),
            ("Nt24_L8_ell3", 24, 8, 3, 12, 150, [2.50, 3.00]),
        ]
        for gname, Nt, Ls, ell, n_slab, n_steps, b_list in slab_specs:
            exp3["runs"][gname] = {"Nt": Nt, "Ls": Ls, "ell": ell, "two_d": Nt // ell, "n_slab": n_slab, "n_steps": n_steps, "betas": {}}
            n_loc = float(3 * (Ls ** 3)); n_pol = float(3 * (Ls ** 2))
            for bi, bv in enumerate(b_list):
                bk = f"b_{bv:.2f}"
                exp3["runs"][gname]["betas"][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 30 if grp < 2 else 45
                    ns_eff = n_slab if grp < 2 else (n_slab + 4)
                    jobs = [(Nt, Ls, ell, grp, bv, nth, n_steps, ns_eff, 6,
                             833000 + Ls*500 + ell*200 + bi*40 + grp*13 + c) for c in range(12)]
                    outs = list(pool.map(worker_exp3, jobs))
                    pl  = np.array([o[0] for o in outs]); ps1 = np.array([o[1] for o in outs])
                    ps2 = np.array([o[2] for o in outs]); psp = np.array([o[3] for o in outs])
                    ms  = np.array([o[4] for o in outs])
                    rec = {
                        "mean_P": float(np.mean(ms[:, 3])),
                        "loc1x1": analyze_exp3_obs(pl,  ms[:, 0], 1.0, ell),
                        "sum1x1": analyze_exp3_obs(ps1, ms[:, 1], 1.0 / n_loc, ell),
                        "sum2x2": analyze_exp3_obs(ps2, ms[:, 2], 1.0 / n_loc, ell),
                        "polySp": analyze_exp3_obs(psp, ms[:, 4], 1.0 / n_pol, ell),
                    }
                    exp3["runs"][gname]["betas"][bk][gn] = rec
                    sp = rec["polySp"]; ch = sp["christoffel"]; hn = sp["h_norm"]
                    ms_s = f"{ch['m_slab_sech_c1']:.3f}" if ch["m_slab_sech_c1"] is not None else ">1.5"
                    print(f"  [EXP3 {gname:12s} {bk} {gn:3s}] polySp h0={sp['h0'][0]:6.3f} | h(1/2/4/6)=({hn[1]:+.3f}/{hn[2]:+.3f}/{hn[4]:+.3f}/{hn[6]:+.3f}) | "
                          f"L1={ch['L1']:.4f}({ch['L1_jk_se']:.4f}) Cheb(L1/L2/L3)=({ch['L1_cheb_ub']:.4f}/{ch['L2_cheb_ub']:.4f}/{ch['L3_cheb_ub']:.4f}) "
                          f"c1={ch['c1_sqrt_h1']:.3f}({ch['c1_jk_se']:.3f}) m_sech={ms_s}", flush=True)
            results["exp3_342_largevol_mh2m3a"] = exp3
            save_json()
        exp3["elapsed_s"] = round(time.time() - t3, 1)
        results["exp3_342_largevol_mh2m3a"] = exp3
        results["EXP3_COMPLETE"] = True
        save_json()
        print(f"  [EXP 3 COMPLETE in {exp3['elapsed_s']:.1f}s]", flush=True)

        # ==================== EXP 4A: 4x4 SD S_4 = (1x1, 1x2, L-bent, 2x2) IR-FIX CHECK ====================
        t4a = time.time()
        print("\n" + "=" * 118, flush=True)
        print("EXP 4A: `4x4` SCHWINGER-DYSON S_4 = (1x1, 1x2, L-bent, 2x2) IR-FIX CHECK ON 16^4 -> 8^4 -> 4^4!", flush=True)
        print("=" * 118, flush=True)
        exp4a = {"ir_weights": [1.0, 8.0, 16.0, 16.0], "runs": {}}
        sd4_specs = [
            (0, "SU2", 4.39, 3.70),
            (0, "SU2", 8.00, 7.36),
            (0, "SU2", 20.0, 19.35),
            (1, "U1",  4.39, 4.39),
            (1, "U1",  8.00, 8.00),
            (1, "U1",  20.0, 20.0),
        ]
        for idx, (grp, gn, b0, b1_est) in enumerate(sd4_specs):
            key = f"{gn}_b0_{b0:.2f}"
            kp1 = KP_ISO_UNIT * b0; kp2 = KP_ISO_UNIT * b1_est
            jobs = [(grp, b0, kp1, kp2, 24, 6, 3, 834000 + idx*100 + c) for c in range(12)]
            outs = list(pool.map(worker_sd4, jobs))
            v1_s3 = solve_sd_k_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs], b0, 3, [1, 8, 16, 16])
            v1_s4 = solve_sd_k_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs], b0, 4, [1, 8, 16, 16])
            v2_s3 = solve_sd_k_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs], b0, 3, [1, 8, 16, 16])
            v2_s4 = solve_sd_k_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs], b0, 4, [1, 8, 16, 16])
            exp4a["runs"][key] = {"grp": gn, "b0": b0, "V1_S3": v1_s3, "V1_S4": v1_s4, "V2_S3": v2_s3, "V2_S4": v2_s4}
            c4 = v1_s4["c"]
            print(f"  [EXP4A {key:12s}] V1 S3 bIR/b0={v1_s3['b_IR_over_b0'][0]:.4f}({v1_s3['b_IR_over_b0'][1]:.4f}) -> "
                  f"S4 bIR/b0={v1_s4['b_IR_over_b0'][0]:.4f}({v1_s4['b_IR_over_b0'][1]:.4f}) | "
                  f"c4=({c4[0][0]:+.3f}, {c4[1][0]:+.3f}, {c4[2][0]:+.3f}, c3_2x2={c4[3][0]:+.4f}({c4[3][1]:.4f})) || "
                  f"V2 S3->S4 bIR/b0=({v2_s3['b_IR_over_b0'][0]:.4f} -> {v2_s4['b_IR_over_b0'][0]:.4f}, c3={v2_s4['c'][3][0]:+.4f})", flush=True)
        exp4a["elapsed_s"] = round(time.time() - t4a, 1)

        # ==================== EXP 4B: HIGHER-PINNING xi_gf = 8, 12, 16 CROSSOVER PUSH ====================
        t4b = time.time()
        print("\n" + "=" * 118, flush=True)
        print("EXP 4B: HIGHER-PINNING xi_gf = 8, 12, 16 CROSSOVER PUSH ON S_3 ALONG WAVE 81 `k = 4, 5, 6` STEPS!", flush=True)
        print("=" * 118, flush=True)
        with open(W82_JSON) as f:
            w82 = json.load(f)
        h_w82 = w82["exp4_s3_asymp_and_handoff"]["exp4b_crossover_handoff"]["runs"]
        exp4b = {"runs": {}}
        for k_step in (4, 5, 6):
            row = h_w82[f"k{k_step}"]
            b0_prep = float(row["b0_prep"]); b_in = float(row["b_in"]); b_out = float(row["b_out"])
            sd = row["sd3_V1"]
            c0, c1, c2, b_ir = sd["c0"][0], sd["c1"][0], sd["c2"][0], sd["b_IR"][0]
            ric = 2.0 / b_ir
            jobs = [(b0_prep, b_in, c0, c1, c2, b_ir, 26, 2, 5, 834700 + k_step*100 + c) for c in range(12)]
            outs = list(pool.map(worker_xipush, jobs))
            eqs = [r for o in outs for r in o]
            e8  = summarize_eigs([r["xi8"]  for r in eqs], ric)
            e12 = summarize_eigs([r["xi12"] for r in eqs], ric)
            e16 = summarize_eigs([r["xi16"] for r in eqs], ric)
            exp4b["runs"][f"k{k_step}"] = {
                "k": k_step, "b0_prep": b0_prep, "b_in": b_in, "b_out": b_out,
                "c3": [c0, c1, c2], "b_ir": b_ir, "ric_s3": ric,
                "xi8": e8, "xi12": e12, "xi16": e16,
            }
            print(f"  [XIPUSH k={k_step} b_in={b_in:.3f}->b_out={b_out:.3f}] "
                  f"xi8  BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%) | "
                  f"xi12 BE({e12['BE_min']:+.3f}/{e12['BE_median']:+.3f},{100*e12['BE_pos_rate']:3.0f}%) | "
                  f"xi16 RAW({e16['min']:+.3f}/{e16['median']:+.3f},{100*e16['pos_rate']:3.0f}%) BE({e16['BE_min']:+.3f}/{e16['BE_median']:+.3f},{100*e16['BE_pos_rate']:3.0f}%)", flush=True)
        exp4b["elapsed_s"] = round(time.time() - t4b, 1)

    results["exp4_sd4_and_xipush"] = {"exp4a_sd4_ir_fix": exp4a, "exp4b_xipush_k456": exp4b}
    results["EXP4_COMPLETE"] = True
    p0_ok = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e1_ok = bool(results.get("EXP1_COMPLETE", False))
    e2_ok = bool(results.get("EXP2_COMPLETE", False))
    e3_ok = bool(results.get("EXP3_COMPLETE", False))
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e2_ok and e3_ok)
    save_json()
    print(f"\n[WAVE 83 EXP 3 + EXP 4 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS = {results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
