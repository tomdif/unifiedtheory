#!/usr/bin/env python3
"""
wave77_exp2_exp4_fast.py
========================
Wave 77 Phase 0 (4/4 Ironclad Self-Tests) + EXP 2 (#312 0++ Cube Correlator & #293 Electric-Neutral Purity
Deficit 1 - M/L^2) + EXP 4 (Route A `Thm MH1AH-2B(i)` O(1/b^2) Gauge-Invariant Cumulant Scale Running on 4^4 & 6^4)!

Epistemic Status:
  - EXP 4 exact Fourier c_1 & U(1)/O(2) c_{2,log}/c_1 = (1/4)(1 - L^-4): DETERMINISTIC BENCHMARK
  - EXP 2 & EXP 4 MC: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh gap lower-bound claims; ZERO gap lower bounds!)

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
from scipy.sparse.linalg import LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W77   = os.path.join(BASE_DIR, "_wave77_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave77_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W77)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave77_eval_cond_grad_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave77_iso4d_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp, dp
        ]
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.run_wave77_0pp_correlator.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp
        ]
        L.wave77_test_multitwist_and_mask.argtypes = [ctypes.c_int, ctypes.c_int, dp]
        L.run_wave77_o2_alice_mask_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave77_multitwist_ergodic.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave77_wilson_loops_1x1_2x2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        _lib = L
    return _lib


# ==================== EXACT DETERMINISTIC HELPERS ====================
def exact_c1_square_loop(L, R):
    """Exact 4D periodic L^4 U(1)/O(2) 1-loop coefficient c_1(R x R) of -log E[tau(W_{RxR})].
       For SU(2) in our S = b sum (1 - tau_p) normalization, c_1^{SU(2)} == 3 * c_1^{U(1)}!"""
    k1d = 2.0 * np.pi * np.arange(L) / float(L)
    k0, k1, k2, k3 = np.meshgrid(k1d, k1d, k1d, k1d, indexing="ij")
    khat2 = 4.0 * (np.sin(0.5 * k0)**2 + np.sin(0.5 * k1)**2 + np.sin(0.5 * k2)**2 + np.sin(0.5 * k3)**2)
    mask = khat2 > 1e-14
    def dir_fac(k):
        s1 = np.sin(0.5 * k)
        sR = np.sin(0.5 * R * k)
        return np.where(np.abs(s1) > 1e-12, (sR / np.where(np.abs(s1) > 1e-12, s1, 1.0))**2, float(R * R))
    num = 4.0 * (np.sin(0.5 * R * k1)**2) * dir_fac(k0) + 4.0 * (np.sin(0.5 * R * k0)**2) * dir_fac(k1)
    c1_u1 = 0.5 * float(np.sum(num[mask] / khat2[mask])) / float(L ** 4)
    return c1_u1


def exact_1loop_alice_F_mask(L0, Ls, mask, b):
    """Exact 1-loop O(2) Alice-sheet free energy F_Alice(b; mask) for arbitrary 4-bit mask in {1..15}."""
    m = [(mask >> i) & 1 for i in range(4)]
    LL = [L0, Ls, Ls, Ls]
    V = float(L0 * Ls * Ls * Ls)
    kp = [4.0 * np.sin(np.pi * np.arange(LL[i]) / LL[i])**2 for i in range(4)]
    ka = [4.0 * np.sin(np.pi * (np.arange(LL[i]) + 0.5 * m[i]) / LL[i])**2 for i in range(4)]
    k4p = kp[0][:,None,None,None] + kp[1][None,:,None,None] + kp[2][None,None,:,None] + kp[3][None,None,None,:]
    k4a = ka[0][:,None,None,None] + ka[1][None,:,None,None] + ka[2][None,None,:,None] + ka[3][None,None,None,:]
    lp = float(np.sum(np.log(k4p[k4p > 1e-14])))
    la = float(np.sum(np.log(k4a[k4a > 1e-14])))
    return (la - lp) + 0.5 * math.log(V) + 1.5 * math.log(2.0 * math.pi * b) - 2.0 * math.log(2.0)


def build_gsl_3panel_quad(b):
    pts, wts, p2 = [], [], []
    def add_lin(a, c, n, mark_p2):
        x, wt = np.polynomial.legendre.leggauss(n)
        for xi, wi in zip(x, wt):
            pts.append(0.5 * (c - a) * xi + 0.5 * (c + a))
            wts.append(0.5 * (c - a) * wi)
            p2.append(mark_p2)
    def add_log(a, c, n):
        x, wt = np.polynomial.legendre.leggauss(n)
        la, lc = math.log(a), math.log(c)
        for xi, wi in zip(x, wt):
            s = 0.5 * (lc - la) * xi + 0.5 * (lc + la)
            g = math.exp(s)
            pts.append(g); wts.append(0.5 * (lc - la) * wi * g); p2.append(False)
    add_lin(0.0, min(0.25, b), 3, False)
    if b > 0.25: add_lin(0.25, min(0.85, b), 8, True)
    if b > 0.85: add_log(0.85, b, 5 if b <= 7.0 else 9)
    return np.array(pts, dtype=np.float64), np.array(wts, dtype=np.float64), p2


def make_clustered_gl_grid(intervals):
    xs, ws = [], []
    for a, b, n in intervals:
        gx, gw = np.polynomial.legendre.leggauss(n)
        xs.extend(0.5 * (b - a) * gx + 0.5 * (b + a))
        ws.extend(0.5 * (b - a) * gw)
    return np.array(xs, dtype=np.float64), np.array(ws, dtype=np.float64)


# ==================== WORKERS ====================
def worker_0pp(args):
    Lt, Ls, grp, b, nth, nms, nsk, mdt, seed = args
    lib = _get_lib()
    om = np.zeros(3, dtype=np.float64)
    oc = np.zeros(3 * (mdt + 1), dtype=np.float64)
    lib.run_wave77_0pp_correlator(Lt, Ls, grp, b, nth, nms, nsk, mdt, seed, _dp(om), _dp(oc))
    return om, oc.reshape(3, mdt + 1)


def worker_multitwist(args):
    L0, Ls, grp, am, b, al, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_wave77_multitwist_ergodic(L0, Ls, grp, am, b, al, nth, nms, nsk, seed, _dp(out))
    return out


def worker_alice_mask(args):
    L0, Ls, amask, b, g, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_wave77_o2_alice_mask_ti(L0, Ls, amask, b, g, nth, nms, nsk, seed, _dp(out))
    return out


def worker_coupled_db(args):
    Nt_s, Ls, grp, b, nth, nms, nsk, seed = args
    if b <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(Nt_s, Ls, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


def worker_wloops(args):
    L, grp, b, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_wave77_wilson_loops_1x1_2x2(L, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


# ==================== PHASE 0: 4 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    print("\n[PHASE 0 (WAVE 77): 4 IRONCLAD SELF-TESTS (PRECOMP-g0 HESSIAN, MULTI-TWIST+MASK, 2^4 MASK15 1-LOOP, FOURIER c1)]", flush=True)
    lib = _get_lib()
    p0 = {}

    # ST1: Precomputed-g0 Levi-Civita Hessian exact symmetry & exact flat-torus floor across xi_gf in {2,4,6,8,12}!
    L = 4; Ef = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4)
    U_fl = np.zeros((Ef, 4), dtype=np.float64); U_fl[:, 0] = 1.0
    V_fl = np.zeros((Ec, 4), dtype=np.float64); V_fl[:, 0] = 1.0
    flat_floors = {}
    for xi in (2.0, 4.0, 6.0, 8.0, 12.0):
        g0 = np.zeros(Ef, dtype=np.float64)
        def mv(x, _xi=xi):
            v = np.ascontiguousarray(x, dtype=np.float64)
            w = np.zeros(Ef, dtype=np.float64)
            lib.wave77_iso4d_gf_matvec_precomp_g0(L, 2, 10.0, KP_ISO_UNIT*10.0, ETA, _xi, _dp(U_fl), _dp(V_fl), _dp(g0), _dp(v), _dp(w))
            return w
        ev, _ = eigsh(LinearOperator((Ef, Ef), matvec=mv, dtype=np.float64), k=1, which="SA", tol=1e-6, maxiter=400)
        flat_floors[f"xi{int(xi)}"] = float(ev[0])
    # Symmetry check on hot SU(2) 4^4 -> 2^4 using precomputed g0!
    U_h = np.zeros((1, Ef, 4)); V_h = np.zeros((1, Ec, 4)); dg = np.zeros((1, 4))
    lib.wave76_sample_eq_uv_allgrp(L, 0, 3.0, KP_ISO_UNIT*3.0, ETA, 20, 1, 2, 77901, _dp(U_h), _dp(V_h), _dp(dg))
    g0_su = np.zeros(3 * Ef, dtype=np.float64)
    lib.wave77_eval_cond_grad_allgrp(L, 0, 3.0, KP_ISO_UNIT*3.0, ETA, _dp(U_h[0]), _dp(V_h[0]), _dp(g0_su))
    rng = np.random.default_rng(77902)
    x = rng.normal(size=3*Ef); y = rng.normal(size=3*Ef)
    Hx = np.zeros(3*Ef); Hy = np.zeros(3*Ef)
    lib.wave77_iso4d_gf_matvec_precomp_g0(L, 0, 3.0, KP_ISO_UNIT*3.0, ETA, 8.0, _dp(U_h[0]), _dp(V_h[0]), _dp(g0_su), _dp(x), _dp(Hx))
    lib.wave77_iso4d_gf_matvec_precomp_g0(L, 0, 3.0, KP_ISO_UNIT*3.0, ETA, 8.0, _dp(U_h[0]), _dp(V_h[0]), _dp(g0_su), _dp(y), _dp(Hy))
    sym_su = abs(float(np.dot(x, Hy) - np.dot(Hx, y))) / max(1e-12, abs(float(np.dot(x, Hy))))
    st1_ok = (sym_su < 1e-8 and abs(flat_floors["xi4"] - 1.721765) < 1e-4 and flat_floors["xi8"] >= 1.999)
    p0["ST1_PRECOMP_G0_HESS_AND_FLAT_FLOORS"] = {"flat_floors_L4": flat_floors, "hot_sym_SU2_xi8": sym_su, "PASS": bool(st1_ok)}
    print(f"  [ST1_PRECOMP_G0_HESS_AND_FLAT_FLOORS] flat(xi=2/4/6/8/12)=({flat_floors['xi2']:.4f}/{flat_floors['xi4']:.4f}/{flat_floors['xi6']:.4f}/{flat_floors['xi8']:.4f}/{flat_floors['xi12']:.4f}) | hot_sym_SU2={sym_su:.2e} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Exact zero-action multi-twists a in {1, 3, 7} on SU(2) & O(2) + exact 4-axis global toron identity on mask=15!
    o2 = np.zeros(4, dtype=np.float64)
    lib.wave77_test_multitwist_and_mask(4, 4, _dp(o2))
    st2_ok = bool(np.max(o2) < 1e-13)
    p0["ST2_MULTITWIST_AND_MASK15_TORON"] = {
        "max_S_SU2_a137": float(o2[0]), "max_S_O2_3sec_a137": float(o2[1]),
        "max_bulk_toron_diff": float(o2[2]), "max_slice_R2a_diff": float(o2[3]), "PASS": st2_ok,
    }
    print(f"  [ST2_MULTITWIST_AND_MASK15_TORON] SU2_S={o2[0]:.1e} O2_S={o2[1]:.1e} | toron_bulk={o2[2]:.1e} slice_R2a={o2[3]:.1e} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Exact generalized alice_mask = 0b0111 = 7 (3 simultaneous Alice sheets!) on 2^4 at b = 20 vs exact 1-loop formula!
    gsl, wg, p2 = build_gsl_3panel_quad(20.0)
    jobs = [(2, 2, 7, 20.0, float(gsl[i]/20.0), 100 if p2[i] else 70, 2000, 2, 770300 + i*20 + c)
            for i in range(len(gsl)) for c in range(6)]
    outs = np.array(list(pool.map(worker_alice_mask, jobs))).reshape(len(gsl), 6, 4)
    nsl = float(outs[0, 0, 3])
    Fc = np.tensordot(wg * nsl, outs[:, :, 2], axes=([0], [0]))
    Fm, Fse = float(np.mean(Fc)), float(np.std(Fc, ddof=1) / math.sqrt(6))
    Fex = exact_1loop_alice_F_mask(2, 2, 7, 20.0)
    z3 = abs(Fm - Fex) / max(1e-12, Fse); rel3 = abs(Fm - Fex) / abs(Fex)
    st3_ok = (z3 < 3.5 and rel3 < 0.03)
    p0["ST3_GENERAL_ALICE_MASK7_1LOOP"] = {"mask": 7, "n_sl": nsl, "F_mc": [Fm, Fse], "F_1loop": Fex, "z": z3, "rel": rel3, "PASS": bool(st3_ok)}
    print(f"  [ST3_GENERAL_ALICE_MASK7_1LOOP] 2^4 mask=7 b=20: MC={Fm:.5f}({Fse:.5f}) vs 1-loop={Fex:.5f} ({z3:.2f}sig, {100*rel3:.2f}%) -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Exact 4D periodic Fourier c_1(1x1) == (1/4)(1 - L^-4) to < 1e-14 on L = 4, 6!
    c1_4 = exact_c1_square_loop(4, 1); ex_4 = 0.25 * (1.0 - 4.0**(-4))
    c1_6 = exact_c1_square_loop(6, 1); ex_6 = 0.25 * (1.0 - 6.0**(-4))
    c2_4 = exact_c1_square_loop(4, 2); c2_6 = exact_c1_square_loop(6, 2)
    e4 = max(abs(c1_4 - ex_4), abs(c1_6 - ex_6))
    st4_ok = (e4 < 1e-14)
    p0["ST4_EXACT_FOURIER_C1_LOOPS"] = {
        "L4_c1_1x1": c1_4, "L4_c1_2x2": c2_4, "L6_c1_1x1": c1_6, "L6_c1_2x2": c2_6, "max_err": e4, "PASS": bool(st4_ok)
    }
    print(f"  [ST4_EXACT_FOURIER_C1_LOOPS] L4 c1(1x1/2x2)=({c1_4:.8f}/{c2_4:.8f}) L6=({c1_6:.8f}/{c2_6:.8f}) err={e4:.1e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st1_ok and st2_ok and st3_ok and st4_ok)
    print(f"  [PHASE 0 SUMMARY: {sum(1 for k,v in p0.items() if k!='ALL_PASS' and v['PASS'])}/4 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert p0["ALL_PASS"], "Wave 77 Phase 0 FAILED!"
    return p0


# ==================== MAIN ====================
def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 77 — PHASE 0 (4/4) + EXP 2 (#312 0++ CUBE TEST & #293 NEUTRAL PURITY) + EXP 4 (`MH1AH-2B(i)` CUMULANTS)", flush=True)
    print("  EMPIRICAL DIAGNOSTIC + EXACT FOURIER BENCHMARK (ZERO #218 Rayleigh gap lower-bound claims!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {}
    results["meta"] = {
        "wave": 77, "date": "2026-12-26",
        "epistemic_status": "EXP 4 Fourier c_1: DETERMINISTIC BENCHMARK | EXP 1, 2, 3, 4 MC: EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)",
        "lean_status": "PAUSED at 3,453 / 3,453 across 241 audited files",
        "wave76_exp1_algebraic_refinement": "Exact O(2) flat-connection theorem on T^4: temporal twist a in F_2^3\\{0} admits zero-action O(2) solutions iff s in {(1,0,0,0), (0,a), (1,a)} (exact 3 sectors, not 12!), lifting 1-loop F_twist^{O(2)} by +1.11 (+3.55 -> +5.08 on n=1; +3.43 -> +4.93 on n=2) and giving exact #293 neutral purity ratios.",
    }
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        p0 = run_phase0(pool)
        results["phase0"] = p0
        save_json()

        # ==============================================================================
        # EXP 4: ROUTE A `Thm MH1AH-2B(i)` O(1/b^2) GAUGE-INVARIANT CUMULANT SCALE RUNNING
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 4: DIRECT 4D CROSS-CHECK OF ROUTE A `Thm MH1AH-2B(i)` O(1/b^2) CUMULANT SCALE RUNNING (4^4 & 6^4, b=8,12,20)", flush=True)
        print("=" * 118, flush=True)
        t4 = time.time()
        exp4 = {"lattices": {}}
        for L, nms_l in [(4, 24000), (6, 8000)]:
            lkey = f"L{L}"
            c1_1_u1 = exact_c1_square_loop(L, 1)
            c1_2_u1 = exact_c1_square_loop(L, 2)
            exact_u1_rat = 0.25 * (1.0 - float(L) ** (-4))
            exp4["lattices"][lkey] = {
                "L": L, "c1_u1_1x1": c1_1_u1, "c1_u1_2x2": c1_2_u1,
                "exact_u1_o2_c2log_over_c1": exact_u1_rat, "groups": {}
            }
            print(f"\n  === LATTICE {L}^4 (Exact U1/O2 c_2log/c_1 = {exact_u1_rat:.6f} for BOTH 1x1 & 2x2!) ===", flush=True)
            for grp, gn in [(0, "SU2"), (2, "O2"), (1, "U1")]:
                dof = 3.0 if grp == 0 else 1.0
                c1_1 = dof * c1_1_u1; c1_2 = dof * c1_2_u1
                rows = []
                nth = 80 if grp < 2 else 120
                for bi, bv in enumerate((8.0, 12.0, 20.0)):
                    jobs = [(L, grp, bv, nth, nms_l, 2, 774000 + L*10000 + grp*1000 + bi*50 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_wloops, jobs)))  # (12, 4)
                    # Jackknife over 12 independent chains for -log E[W] and R_cum = b^2 * (-log E[W]/c1 - 1/b)!
                    def agg_loop(col, c1_v):
                        vals = outs[:, col]
                        wm = float(np.mean(vals))
                        R_full = (bv * bv) * (-math.log(wm) / c1_v - 1.0 / bv)
                        jk = []
                        tot = float(np.sum(vals))
                        for i in range(12):
                            wi = (tot - vals[i]) / 11.0
                            jk.append((bv * bv) * (-math.log(wi) / c1_v - 1.0 / bv))
                        se = math.sqrt(11.0 / 12.0 * float(np.sum((np.array(jk) - np.mean(jk))**2)))
                        return wm, float(np.std(vals, ddof=1)/math.sqrt(12)), R_full, se, np.array(jk)
                    w1m, w1e, r1m, r1e, jk1 = agg_loop(0, c1_1)
                    w2m, w2e, r2m, r2e, jk2 = agg_loop(1, c1_2)
                    diff_m = r2m - r1m
                    jkd = jk2 - jk1
                    diff_e = math.sqrt(11.0 / 12.0 * float(np.sum((jkd - np.mean(jkd))**2)))
                    rows.append({
                        "b": bv, "W1x1": [w1m, w1e], "W2x2": [w2m, w2e],
                        "R_1x1": [r1m, r1e], "R_2x2": [r2m, r2e],
                        "scale_run_2x2_minus_1x1": [diff_m, diff_e],
                        "z_scale_run": diff_m / max(1e-12, diff_e),
                    })
                # Exact 1/b linear Richardson fit across b in {8, 12, 20} -> extrapolate to b -> infty!
                bs_inv = np.array([1.0/8.0, 1.0/12.0, 1.0/20.0])
                def extrap_inf(key):
                    ys = np.array([r[key][0] for r in rows])
                    es = np.array([r[key][1] for r in rows])
                    # Weighted linear fit y = a + c * (1/b)
                    W = np.diag(1.0 / (es * es + 1e-18))
                    X = np.column_stack([np.ones(3), bs_inv])
                    cov = np.linalg.inv(X.T @ W @ X)
                    beta = cov @ (X.T @ W @ ys)
                    return [float(beta[0]), float(math.sqrt(cov[0, 0]))]
                inf_r1 = extrap_inf("R_1x1"); inf_r2 = extrap_inf("R_2x2"); inf_df = extrap_inf("scale_run_2x2_minus_1x1")
                exp4["lattices"][lkey]["groups"][gn] = {
                    "rows": rows, "extrap_inf_R_1x1": inf_r1, "extrap_inf_R_2x2": inf_r2,
                    "extrap_inf_diff_2x2_minus_1x1": inf_df,
                }
                for r in rows:
                    print(f"    [L={L} {gn:3s} b={r['b']:4.1f}] R(1x1)={r['R_1x1'][0]:+.5f}({r['R_1x1'][1]:.5f}) | "
                          f"R(2x2)={r['R_2x2'][0]:+.5f}({r['R_2x2'][1]:.5f}) | "
                          f"RUN(2x2-1x1)={r['scale_run_2x2_minus_1x1'][0]:+.5f}({r['scale_run_2x2_minus_1x1'][1]:.5f}) [{r['z_scale_run']:+6.1f}sig]", flush=True)
                print(f"      >>> [b->inf EXTRAP L={L} {gn:3s}] c2log/c1(1x1)={inf_r1[0]:+.5f}({inf_r1[1]:.5f}) | "
                      f"(2x2)={inf_r2[0]:+.5f}({inf_r2[1]:.5f}) | RUN={inf_df[0]:+.5f}({inf_df[1]:.5f}) [{inf_df[0]/max(1e-12,inf_df[1]):+6.1f}sig]", flush=True)
            results["exp4_mh1ah_cumulant_running"] = exp4
            save_json()
        print(f"  [EXP 4 done in {time.time()-t4:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 2A: OPENAI `#312` FULLY INVARIANT 0++ CUBE CORRELATOR (L_s = 4 & L_s = 6)
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2A: FIRST 4D BENCHMARK OF OPENAI `#312` FULLY INVARIANT 0++ CUBE CORRELATOR (8x4^3 & 12x6^3)", flush=True)
        print("=" * 118, flush=True)
        t2a = time.time()
        b_grid_2 = [1.02, 1.40, 2.00, 2.25, 2.50]
        exp2a = {"b_grid": b_grid_2, "cubes": {}}
        for Lt, Ls, mdt, nms_0 in [(8, 4, 4, 2400), (12, 6, 4, 900)]:
            ckey = f"Ls{Ls}_{Lt}x{Ls}c3"
            exp2a["cubes"][ckey] = {"Lt": Lt, "Ls": Ls, "max_dt": mdt, "groups": {}}
            print(f"\n  === `#312` 0++ CUBE L_s = {Ls} ({Lt}x{Ls}^3) ===", flush=True)
            for grp, gn in [(0, "SU2"), (2, "O2"), (1, "U1")]:
                rows = []
                nth = 80 if grp < 2 else 120
                for bi, bv in enumerate(b_grid_2):
                    jobs = [(Lt, Ls, grp, bv, nth, nms_0, 2, mdt, 772000 + Ls*10000 + grp*1000 + bi*50 + c) for c in range(12)]
                    outs = list(pool.map(worker_0pp, jobs))
                    ms = np.array([o[0] for o in outs])   # (12, 3)
                    cs = np.array([o[1] for o in outs])   # (12, 3, mdt+1)
                    ch_rec = {}
                    for ch, cname in [(0, "bare"), (1, "ape1"), (2, "ape3")]:
                        # Jackknife normalized connected correlator rho(dt) = C(dt)/C(0) & meff(t->t+1)
                        m_all = float(np.mean(ms[:, ch]))
                        c_all = np.mean(cs[:, ch, :], axis=0) - m_all * m_all
                        rho_all = c_all / max(1e-30, c_all[0])
                        jk_rho = []
                        msum = float(np.sum(ms[:, ch])); csum = np.sum(cs[:, ch, :], axis=0)
                        for i in range(12):
                            mi = (msum - ms[i, ch]) / 11.0
                            ci = (csum - cs[i, ch, :]) / 11.0 - mi * mi
                            jk_rho.append(ci / max(1e-30, ci[0]))
                        jk_rho = np.array(jk_rho)
                        rho_se = np.sqrt(11.0/12.0 * np.sum((jk_rho - np.mean(jk_rho, axis=0))**2, axis=0))
                        # Effective mass at dt = 0->1 and 1->2 (empirical diagnostic only!)
                        me01 = (-math.log(rho_all[1])) if rho_all[1] > 1e-4 else None
                        me12 = (-math.log(rho_all[2] / rho_all[1])) if (rho_all[1] > 1e-4 and rho_all[2] > 1e-4) else None
                        ch_rec[cname] = {
                            "mean_O": m_all, "var_O": float(c_all[0]),
                            "rho": [[float(rho_all[dt]), float(rho_se[dt])] for dt in range(mdt + 1)],
                            "meff_01_diag": me01, "meff_12_diag": me12,
                        }
                    rows.append({"b": bv, "channels": ch_rec})
                    r3 = ch_rec["ape3"]["rho"]; rb = ch_rec["bare"]["rho"]
                    m01 = ch_rec["ape3"]["meff_01_diag"]
                    m01s = f"{m01:.3f}" if m01 is not None else " >9.2"
                    print(f"    [Ls={Ls} {gn:3s} b={bv:4.2f}] APE3 rho(dt=1,2,3,4)=({r3[1][0]:+.4f}({r3[1][1]:.4f}), {r3[2][0]:+.4f}({r3[2][1]:.4f}), "
                          f"{r3[3][0]:+.4f}({r3[3][1]:.4f}), {r3[4][0]:+.4f}({r3[4][1]:.4f})) | meff01={m01s} | bare_dt1={rb[1][0]:+.4f}", flush=True)
                exp2a["cubes"][ckey]["groups"][gn] = rows
            results["exp2a_312_0pp_correlator"] = exp2a
            save_json()
        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 2B: `#293 §5` ELECTRIC-NEUTRAL PURITY DEFICIT F_{s=2}^0(b) = 1 - Z^0(4;4^3)/Z^0(2;4^3)^2
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2B: DIRECT 4D MEASUREMENT OF OPENAI `#293` ELECTRIC-NEUTRAL PURITY DEFICIT F_{s=2}^0(b) ON L_s = 4", flush=True)
        print("=" * 118, flush=True)
        t2b = time.time()
        # Step 1: High-resolution dense CRN D_B(L=4) across b in [0, 2.50] (dense across O(2) b_c = 1.39!)
        b_dense = [
            0.00, 0.50, 0.90, 0.99, 1.02, 1.08, 1.22, 1.28, 1.32, 1.35, 1.37, 1.385, 1.40, 1.415, 1.43,
            1.46, 1.50, 1.60, 1.75, 1.88, 1.95, 2.00, 2.12, 2.25, 2.38, 2.50
        ]
        V6_4 = float(6 * (4 ** 4))
        DB4 = {}
        for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
            dD = np.zeros((len(b_dense), 12), dtype=np.float64)
            nth = 60 if grp < 2 else 90
            nms = 1200 if grp < 2 else 1400
            for bi, bv in enumerate(b_dense):
                jobs = [(2, 4, grp, bv, nth, nms, 2, 773000 + grp*10000 + bi*50 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_coupled_db, jobs)))
                dD[bi] = V6_4 * outs[:, 2]
            D_c = np.zeros_like(dD)
            for i in range(1, len(b_dense)):
                D_c[i] = D_c[i-1] + 0.5 * (b_dense[i] - b_dense[i-1]) * (dD[i-1] + dD[i])
            DB4[gn] = {bc: [float(np.mean(D_c[b_dense.index(bc)])), float(np.std(D_c[b_dense.index(bc)], ddof=1)/math.sqrt(12))]
                       for bc in b_grid_2}
            print(f"  [DENSE D_B(L=4) {gn:3s}] " + " | ".join(f"b={bc:.2f}: {DB4[gn][bc][0]:+.3f}({DB4[gn][bc][1]:.3f})" for bc in b_grid_2), flush=True)

        # Step 2: Measure temporal multi-twist free energies F_1, F_2, F_3 on BOTH T=2 (2x4^3) AND T=4 (4x4^3)!
        al_su, wt_su = make_clustered_gl_grid([(-1.0, 1.0, 12)])
        al_u1, wt_u1 = make_clustered_gl_grid([(-1.0, -0.35, 4), (-0.35, 0.05, 8), (0.05, 1.0, 4)])
        exp2b = {"L_s": 4, "s": 2, "b_grid": b_grid_2, "D_B_L4_dense": DB4, "rows": {}}

        for bi, bv in enumerate(b_grid_2):
            bkey = f"b_{bv:.2f}"
            exp2b["rows"][bkey] = {"b": bv}
            # (a) SU(2) and U(1) direct ergodic multi-twist TI for a_mask in {1 (|a|=1), 3 (|a|=2), 7 (|a|=3)}!
            u1_F_cache = {}  # (T, |a|) -> F_u1
            for grp, gn in [(0, "SU2"), (1, "U1")]:
                al_g, wt_g = (al_su, wt_su) if grp == 0 else (al_u1, wt_u1)
                R0_T = {}
                F_tab = {}
                for T in (2, 4):
                    Fs = {}
                    for am, an in [(1, 1), (3, 2), (7, 3)]:
                        area = float(an * 16)
                        jobs = [(T, 4, grp, am, bv, float(al), 50, 350, 2,
                                 775000 + grp*100000 + bi*10000 + T*1000 + am*100 + i*10 + c)
                                for i, al in enumerate(al_g) for c in range(6)]
                        outs = np.array(list(pool.map(worker_multitwist, jobs))).reshape(len(al_g), 6, 4)
                        Fc = bv * area * np.tensordot(wt_g, outs[:, :, 0], axes=([0], [0]))
                        Fs[an] = [float(np.mean(Fc)), float(np.std(Fc, ddof=1)/math.sqrt(6)), Fc]
                        if grp == 1: u1_F_cache[(T, an)] = float(np.mean(Fc))
                    R0_c = (1.0 + 3.0*np.exp(-Fs[1][2]) + 3.0*np.exp(-Fs[2][2]) + np.exp(-Fs[3][2])) / 8.0
                    R0_T[T] = [float(np.mean(R0_c)), float(np.std(R0_c, ddof=1)/math.sqrt(6))]
                    F_tab[f"T{T}"] = {f"F_a{an}": [Fs[an][0], Fs[an][1]] for an in (1, 2, 3)}
                db_m, db_e = DB4[gn][bv]
                ratio = math.exp(-db_m) * (R0_T[4][0] / max(1e-30, R0_T[2][0] ** 2))
                # Propagate relative error cleanly
                rel_e = math.hypot(db_e, math.hypot(R0_T[4][1]/max(1e-12, R0_T[4][0]), 2.0*R0_T[2][1]/max(1e-12, R0_T[2][0])))
                F0_def = 1.0 - ratio
                F0_se  = abs(ratio) * rel_e
                exp2b["rows"][bkey][gn] = {
                    "F_twists": F_tab, "R0_T2": R0_T[2], "R0_T4": R0_T[4],
                    "D_B_L4": [db_m, db_e], "purity_ratio_M_over_L2": [ratio, F0_se],
                    "neutral_purity_deficit_F0": [F0_def, F0_se],
                }

            # (b) TRUE O(2): Exact 16-sector Alice-sheet decomposition (exact 3 flat sectors per a + U(1) periodic!)
            # At b = 1.02 (deep confined phase < b_c^{O(2)} = 1.39), single-link HB mixes all 16 sectors freely => direct TI!
            if bv < 1.30:
                R0_T = {}; F_tab = {}
                for T in (2, 4):
                    Fs = {}
                    for am, an in [(1, 1), (3, 2), (7, 3)]:
                        area = float(an * 16)
                        jobs = [(T, 4, 2, am, bv, float(al), 60, 400, 2,
                                 776000 + bi*10000 + T*1000 + am*100 + i*10 + c)
                                for i, al in enumerate(al_su) for c in range(6)]
                        outs = np.array(list(pool.map(worker_multitwist, jobs))).reshape(len(al_su), 6, 4)
                        Fc = bv * area * np.tensordot(wt_su, outs[:, :, 0], axes=([0], [0]))
                        Fs[an] = [float(np.mean(Fc)), float(np.std(Fc, ddof=1)/math.sqrt(6)), Fc]
                    R0_c = (1.0 + 3.0*np.exp(-Fs[1][2]) + 3.0*np.exp(-Fs[2][2]) + np.exp(-Fs[3][2])) / 8.0
                    R0_T[T] = [float(np.mean(R0_c)), float(np.std(R0_c, ddof=1)/math.sqrt(6))]
                    F_tab[f"T{T}"] = {f"F_a{an}": [Fs[an][0], Fs[an][1]] for an in (1, 2, 3)}
                o2_mode = "direct_confined_ergodic"
            else:
                gsl, wg, p2 = build_gsl_3panel_quad(bv)
                R0_T = {}; F_tab = {}
                for T in (2, 4):
                    # Measure all 7 distinct Alice-mask orbits on T x 4^3!
                    al_masks = [1, 2, 6, 14, 3, 7, 15]
                    F_al_c = {}
                    for amk in al_masks:
                        jobs = [(T, 4, amk, bv, float(gsl[i]/bv), 65 if p2[i] else 45, 240 if p2[i] else 180, 2,
                                 777000 + bi*20000 + T*4000 + amk*200 + i*10 + c)
                                for i in range(len(gsl)) for c in range(6)]
                        outs = np.array(list(pool.map(worker_alice_mask, jobs))).reshape(len(gsl), 6, 4)
                        nsl = float(outs[0, 0, 3])
                        F_al_c[amk] = np.tensordot(wg * nsl, outs[:, :, 2], axes=([0], [0]))  # (6,)
                    w_m = {m: np.exp(-F_al_c[m]) for m in al_masks}
                    Zper = 1.0 + w_m[1] + 3.0*w_m[2] + 3.0*w_m[6] + w_m[14] + 3.0*w_m[3] + 3.0*w_m[7] + w_m[15]
                    # Exact 3 flat Alice sectors per twist orbit |a|=1,2,3 + periodic U(1) flux!
                    r1 = (w_m[1] + w_m[2]  + w_m[3]  + math.exp(-u1_F_cache[(T, 1)])) / Zper
                    r2 = (w_m[1] + w_m[6]  + w_m[7]  + math.exp(-u1_F_cache[(T, 2)])) / Zper
                    r3 = (w_m[1] + w_m[14] + w_m[15] + math.exp(-u1_F_cache[(T, 3)])) / Zper
                    R0_c = (1.0 + 3.0*r1 + 3.0*r2 + r3) / 8.0
                    R0_T[T] = [float(np.mean(R0_c)), float(np.std(R0_c, ddof=1)/math.sqrt(6))]
                    F_tab[f"T{T}"] = {
                        "F_a1": [float(np.mean(-np.log(r1))), float(np.std(-np.log(r1), ddof=1)/math.sqrt(6))],
                        "F_a2": [float(np.mean(-np.log(r2))), float(np.std(-np.log(r2), ddof=1)/math.sqrt(6))],
                        "F_a3": [float(np.mean(-np.log(r3))), float(np.std(-np.log(r3), ddof=1)/math.sqrt(6))],
                    }
                o2_mode = "exact_16sec_3flat_Alice"
            db_m, db_e = DB4["O2"][bv]
            ratio = math.exp(-db_m) * (R0_T[4][0] / max(1e-30, R0_T[2][0] ** 2))
            rel_e = math.hypot(db_e, math.hypot(R0_T[4][1]/max(1e-12, R0_T[4][0]), 2.0*R0_T[2][1]/max(1e-12, R0_T[2][0])))
            F0_def = 1.0 - ratio; F0_se = abs(ratio) * rel_e
            exp2b["rows"][bkey]["O2"] = {
                "mode": o2_mode, "F_twists": F_tab, "R0_T2": R0_T[2], "R0_T4": R0_T[4],
                "D_B_L4": [db_m, db_e], "purity_ratio_M_over_L2": [ratio, F0_se],
                "neutral_purity_deficit_F0": [F0_def, F0_se],
            }
            su, o2r, u1r = exp2b["rows"][bkey]["SU2"], exp2b["rows"][bkey]["O2"], exp2b["rows"][bkey]["U1"]
            print(f"  [EXP2B #293 b={bv:4.2f}] "
                  f"SU2: R0(T2/T4)=({su['R0_T2'][0]:.3f}/{su['R0_T4'][0]:.3f}) F0_def={su['neutral_purity_deficit_F0'][0]:+.4f}({su['neutral_purity_deficit_F0'][1]:.4f}) | "
                  f"O2: R0=({o2r['R0_T2'][0]:.3f}/{o2r['R0_T4'][0]:.3f}) F0_def={o2r['neutral_purity_deficit_F0'][0]:+.4f}({o2r['neutral_purity_deficit_F0'][1]:.4f}) | "
                  f"U1: R0=({u1r['R0_T2'][0]:.3f}/{u1r['R0_T4'][0]:.3f}) F0_def={u1r['neutral_purity_deficit_F0'][0]:+.4f}", flush=True)
            results["exp2b_293_neutral_purity"] = exp2b
            save_json()
        print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)

    results["EXP2_AND_EXP4_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 77 PHASE 0 + EXP 2 + EXP 4 COMPLETE in {time.time()-t_all:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
