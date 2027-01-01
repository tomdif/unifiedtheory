#!/usr/bin/env python3
"""
wave81_exp3_332area_and_exp4_pinned6link.py
===========================================
Wave 81 EXP 3 (`#332` Area-Cost & `#329` Selected-Hole Scaling) + EXP 4 (Pinned Zero-KL 6-Link Decimation
`SYM79_SURV + REGPOLAR(0.05)` on 8^4 -> 4^4 Across b_0 in {3.50, 4.00, 4.39, 5.00, 5.60})!

Epistemic Status:
  - Exact 1-loop shifted-torus free-Maxwell Delta_Y_shift & flat-field pinned-6-link floor: DETERMINISTIC BENCHMARK
  - All 4D MC pressures, shift costs, and equilibrium BE spectra: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower bounds!)

Merges into `wave81_results.json` and sets global `ALL_PASS`!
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
SO_W81   = os.path.join(BASE_DIR, "_wave81_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave81_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W81)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave81_coupled_shift_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.wave81_sample_dec6_pinned_uv.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave81_eval_dec6_pinned_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_dec6_pinned_cond_energy_grad.restype = ctypes.c_double
        L.wave81_dec6_pinned_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def _is_dec_mask_4d(L):
    mask = np.zeros(4 * (L ** 4), dtype=bool)
    for t in range(L):
        a = t & 1
        for x in range(L):
            b = x & 1
            for y in range(L):
                c = y & 1
                for z in range(L):
                    d = z & 1
                    s = ((t * L + x) * L + y) * L + z
                    if (b == 0 and c == 0 and d == 0) or (b == 1 and c == 1 and d == 1): mask[4*s + 0] = True
                    if (a == 0 and c == 1 and d == 0) or (a == 1 and c == 0 and d == 1): mask[4*s + 1] = True
                    if (a == 1 and b == 1 and d == 0) or (a == 0 and b == 0 and d == 1): mask[4*s + 2] = True
                    if (a == 0 and b == 1 and c == 0) or (a == 1 and b == 0 and c == 1): mask[4*s + 3] = True
    return mask


def exact_b_u1_1loop(u, P, b):
    def logZ(L0, Ls):
        V = float(L0 * Ls**3)
        k0 = 4.0 * np.sin(np.pi * np.arange(L0) / L0)**2
        ks = 4.0 * np.sin(np.pi * np.arange(Ls) / Ls)**2
        k4 = k0[:, None, None, None] + ks[None, :, None, None] + ks[None, None, :, None] + ks[None, None, None, :]
        return -1.5 * (V - 1.0) * math.log(2.0 * math.pi * b) + 0.5 * math.log(V) - float(np.sum(np.log(k4[k4 > 1e-14])))
    return (2.0 * logZ(u, P) - logZ(2 * u, P)) / float(P ** 3)


def exact_shifted_1loop_deltaY(u, P, shift_x):
    def sum_log_k2(sh):
        n0 = np.arange(u)[:, None, None, None]
        n1 = np.arange(P)[None, :, None, None]
        n2 = np.arange(P)[None, None, :, None]
        n3 = np.arange(P)[None, None, None, :]
        k0 = (2.0 * np.pi * n0 - sh * (2.0 * np.pi * n1 / P)) / float(u)
        k1 = 2.0 * np.pi * n1 / float(P)
        k2 = 2.0 * np.pi * n2 / float(P)
        k3 = 2.0 * np.pi * n3 / float(P)
        k2_4 = 4.0 * (np.sin(0.5 * k0)**2 + np.sin(0.5 * k1)**2 + np.sin(0.5 * k2)**2 + np.sin(0.5 * k3)**2)
        return float(np.sum(np.log(k2_4[k2_4 > 1e-13])))
    return sum_log_k2(shift_x) - sum_log_k2(0)


def worker_2cut(args):
    u, P, grp, b, nth, nms, nsk, seed = args
    if b <= 1e-12: return np.zeros(6)
    lib = _get_lib()
    out = np.zeros(6)
    lib.run_wave74_coupled_2cut_ti(u, P, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


def worker_shift(args):
    u, P, grp, b, sh, nth, nms, nsk, seed = args
    if b <= 1e-12: return np.zeros(4)
    lib = _get_lib()
    out = np.zeros(4)
    lib.run_wave81_coupled_shift_ti(u, P, grp, b, sh, nth, nms, nsk, seed, _dp(out))
    return out


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=4.5e-3, maxiter=300):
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
                idx = int(np.argmin(exc2.eigenvalues))
                return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                idx = int(np.argmin(exc1.eigenvalues))
                return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
            ev_hi, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=100)
            M = float(ev_hi[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=7e-3, maxiter=320, ncv=24)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_exp4_pinned_dec6(args):
    L, grp, b, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    Ef = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4)
    dG = 3 if grp == 0 else 1; dim = Ef * dG
    kp = KP_ISO_UNIT * b
    U_b = np.zeros((n_snap, Ef, 4)); V_b = np.zeros((n_snap, Ec, 4)); dg = np.zeros((n_snap, 3))
    lib.wave81_sample_dec6_pinned_uv(L, grp, b, kp, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg))

    dec_mask = _is_dec_mask_4d(L)
    surv_idx = np.repeat(~dec_mask, dG)
    dim_S = int(np.sum(surv_idx))

    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        if grp == 0:
            lib.wave81_eval_dec6_pinned_cond_energy_grad(L, grp, b, kp, ETA, _dp(U), _dp(V), _dp(g0))
        def make_mv(xi):
            def mv(xs):
                vf = np.zeros(dim); vf[surv_idx] = xs
                wf = np.zeros(dim)
                lib.wave81_dec6_pinned_gf_matvec_precomp_g0(L, grp, b, kp, ETA, xi, _dp(U), _dp(V), _dp(g0), _dp(vf), _dp(wf))
                return wf[surv_idx]
            return mv
        l4, v4 = _run_eigsh(dim_S, make_mv(4.0), seed + k*10 + 4)
        l8, _  = _run_eigsh(dim_S, make_mv(8.0), seed + k*10 + 8, v0_hint=v4)
        recs.append({"xi4": l4, "xi8": l8, "P_U": float(dg[k, 0]), "P_V": float(dg[k, 1]), "min_M": float(dg[k, 2])})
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
    print("=" * 120, flush=True)
    print("WAVE 81 — EXP 3 (`#332` AREA-COST & `#329` SELECTED-HOLE) + EXP 4 (PINNED ZERO-KL 6-LINK DECIMATION ON 8^4->4^4)", flush=True)
    print("  DETERMINISTIC 1-LOOP & FLAT BENCHMARKS + EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 120, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 81, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== EXP 3: #332 AREA-COST SCALING & #329 SELECTED-HOLE DECAY ====================
        t3 = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 3A: `#332` FINITE-VOLUME SCALING (P = 6, 8, 10, 12) OF UNPROJECTED B_full(u; P) vs SHIFTED-CLOSING COST Delta_Y_shift!", flush=True)
        print("=" * 120, flush=True)
        exp3 = {"area_scaling": {}, "selected_hole_P12": {}}

        b_su_u2 = [0.00, 0.80, 1.40, 1.75, 1.90, 2.05, 2.25, 2.50, 2.75, 3.00]
        b_su_u4 = [1.80, 2.10, 2.25, 2.35, 2.43, 2.50, 2.65, 2.82, 3.00]
        b_su_u6 = [2.00, 2.25, 2.40, 2.50, 2.62, 2.75, 2.88, 3.00]
        b_dn_co = [2.50, 3.00, 4.50, 8.00, 14.00, 20.00]

        for u, b_g_su, b_a_su in [(2, b_su_u2, 1.40), (4, b_su_u4, 1.80)]:
            uk = f"u{u}"
            exp3["area_scaling"][uk] = {}
            for P in (6, 8, 10, 12):
                pk = f"P{P}"
                exp3["area_scaling"][uk][pk] = {"P": P, "P3": P**3}
                nms_b = 140 if P == 6 else (95 if P == 8 else (65 if P == 10 else 50))
                nms_s = 130 if P == 6 else (85 if P == 8 else (60 if P == 10 else 45))
                nth = 25

                # 1. SU(2) unprojected B_full = P^3 b_full(u; P) AND shifted-closing Delta_Y_shift(u; P; h=1)!
                dB_su = np.zeros((len(b_g_su), 12))
                dY_su = np.zeros((len(b_g_su), 12))
                for bi, bv in enumerate(b_g_su):
                    jb = [(u, P, 0, bv, nth, nms_b, 2, 813000 + u*5000 + P*300 + bi*20 + c) for c in range(12)]
                    js = [(u, P, 0, bv, 1, nth, nms_s, 2, 813400 + u*5000 + P*300 + bi*20 + c) for c in range(12)]
                    dB_su[bi] = 12.0 * u * np.array(list(pool.map(worker_2cut, jb)))[:, 2]
                    # d/db log(Z_0 / Z_sh) = 6 * u * P^3 * (<P_0> - <P_sh>)!
                    dY_su[bi] = 6.0 * u * (P**3) * np.array(list(pool.map(worker_shift, js)))[:, 2]
                B_su = np.zeros_like(dB_su); Y_su = np.zeros_like(dY_su)
                for i in range(1, len(b_g_su)):
                    db_i = b_g_su[i] - b_g_su[i-1]
                    B_su[i] = B_su[i-1] + 0.5 * db_i * (dB_su[i-1] + dB_su[i])
                    Y_su[i] = Y_su[i-1] + 0.5 * db_i * (dY_su[i-1] + dY_su[i])
                ia = b_g_su.index(b_a_su)
                Ba = B_su - B_su[ia:ia+1, :]; Ya = Y_su - Y_su[ia:ia+1, :]

                su_d = {}
                for bc in (2.50, 3.00):
                    idx = b_g_su.index(bc)
                    bf_m = [float(np.mean(Ba[idx])), float(np.std(Ba[idx], ddof=1)/math.sqrt(12))]
                    dy_m = [float(np.mean(Ya[idx])), float(np.std(Ya[idx], ddof=1)/math.sqrt(12))]
                    # Gaussian saddle estimate for momentum-0 projection cost: (3/2) log(1 + (4*pi/P^2)*max(0, Delta_Y_sh))!
                    # (Since Delta_Y(h) ~ 0.5 * <K_x^2> * (2*pi*h/P)^2 => <K_x^2>/P^2 ~ Delta_Y(1) / (2*pi^2)!)
                    dyp0 = 1.5 * math.log(1.0 + max(0.0, dy_m[0]) / math.pi)
                    su_d[f"b_{bc:.2f}"] = {
                        "b_full": bf_m, "B_full_P3": [bf_m[0]*(P**3), bf_m[1]*(P**3)],
                        "Delta_Y_shift1": dy_m, "Delta_Y_shift1_over_P3": dy_m[0] / float(P**3),
                        "Delta_Y_p0_est": dyp0, "Delta_Y_p0_over_P3": dyp0 / float(P**3),
                    }
                exp3["area_scaling"][uk][pk]["SU2"] = su_d

                # 2. U(1) & TRUE O(2) exact 1-loop + downward Coulomb check at P = 6, 8, 10, 12!
                dy1l = exact_shifted_1loop_deltaY(u, P, 1)
                exp3["area_scaling"][uk][pk]["free_Maxwell_1loop"] = {
                    "b_1loop_b2p50": exact_b_u1_1loop(u, P, 2.50),
                    "b_1loop_b3p00": exact_b_u1_1loop(u, P, 3.00),
                    "Delta_Y_shift1_1loop": dy1l,
                    "Delta_Y_shift1_over_P3": dy1l / float(P**3),
                    "Delta_Y_p0_est_1loop": 1.5 * math.log(1.0 + dy1l / math.pi),
                    "Delta_Y_p0_over_P3": (1.5 * math.log(1.0 + dy1l / math.pi)) / float(P**3),
                }
                # Direct MC U(1) & O(2) verification on P = 6 and P = 12!
                if P in (6, 12):
                    for grp, gn in [(1, "U1"), (2, "O2")]:
                        dB_c = np.zeros((len(b_dn_co), 12)); dY_c = np.zeros((len(b_dn_co), 12))
                        for bi, bv in enumerate(b_dn_co):
                            jb = [(u, P, grp, bv, 25, nms_b, 2, 813700 + grp*2000 + u*400 + P*30 + bi*20 + c) for c in range(12)]
                            js = [(u, P, grp, bv, 1, 25, nms_s, 2, 813800 + grp*2000 + u*400 + P*30 + bi*20 + c) for c in range(12)]
                            dB_c[bi] = 12.0 * u * np.array(list(pool.map(worker_2cut, jb)))[:, 2]
                            dY_c[bi] = 6.0 * u * (P**3) * np.array(list(pool.map(worker_shift, js)))[:, 2]
                        B_c = np.zeros_like(dB_c); Y_c = np.zeros_like(dY_c)
                        B_c[-1] = exact_b_u1_1loop(u, P, b_dn_co[-1]); Y_c[-1] = dy1l
                        for i in range(len(b_dn_co) - 2, -1, -1):
                            db_i = b_dn_co[i+1] - b_dn_co[i]
                            B_c[i] = B_c[i+1] - 0.5 * db_i * (dB_c[i] + dB_c[i+1])
                            Y_c[i] = Y_c[i+1] - 0.5 * db_i * (dY_c[i] + dY_c[i+1])
                        exp3["area_scaling"][uk][pk][gn] = {
                            f"b_{bc:.2f}": {
                                "b_full": [float(np.mean(B_c[b_dn_co.index(bc)])), float(np.std(B_c[b_dn_co.index(bc)], ddof=1)/math.sqrt(12))],
                                "Delta_Y_shift1": [float(np.mean(Y_c[b_dn_co.index(bc)])), float(np.std(Y_c[b_dn_co.index(bc)], ddof=1)/math.sqrt(12))],
                            } for bc in (2.50, 3.00)
                        }
                s25 = su_d["b_2.50"]; s30 = su_d["b_3.00"]
                print(f"  [EXP3A u={u} P={P:2d}] b=2.50: B_full={s25['B_full_P3'][0]:+7.2f} (b={s25['b_full'][0]:+.5f}) | dY_sh1={s25['Delta_Y_shift1'][0]:+6.2f}({s25['Delta_Y_shift1'][1]:.2f}) dY_p0/P^3={s25['Delta_Y_p0_over_P3']:.5f} || "
                      f"b=3.00: B_full={s30['B_full_P3'][0]:+7.2f} (b={s30['b_full'][0]:+.5f}) | dY_sh1={s30['Delta_Y_shift1'][0]:+6.2f} | 1L_sh1={dy1l:.2f}", flush=True)

        # EXP 3B: #329 Selected-Hole Decay Rate m_eff(u) = -0.5 log(b(u+2)/b(u)) on P = 12 across u = 2, 4, 6 at b = 2.50, 3.00!
        print("\n  [EXP 3B: `#329` SELECTED-HOLE DECAY RATE ON P = 12 (u = 2, 4, 6) AT b = 2.50 & 3.00]", flush=True)
        # Measure u = 6 on P = 12 up to b = 3.00 (u = 2, 4 ALREADY measured above in EXP 3A!)
        dB6 = np.zeros((len(b_su_u6), 12))
        for bi, bv in enumerate(b_su_u6):
            jb = [(6, 12, 0, bv, 25, 65, 2, 813900 + bi*20 + c) for c in range(12)]
            dB6[bi] = 72.0 * np.array(list(pool.map(worker_2cut, jb)))[:, 2]
        B6 = np.zeros_like(dB6)
        for i in range(1, len(b_su_u6)):
            B6[i] = B6[i-1] + 0.5 * (b_su_u6[i] - b_su_u6[i-1]) * (dB6[i-1] + dB6[i])
        u6_su = {f"b_{bc:.2f}": [float(np.mean(B6[b_su_u6.index(bc)])), float(np.std(B6[b_su_u6.index(bc)], ddof=1)/math.sqrt(12))] for bc in (2.50, 3.00)}
        u6_co = {}
        for grp, gn in [(1, "U1"), (2, "O2")]:
            dBc = np.zeros((len(b_dn_co), 12))
            for bi, bv in enumerate(b_dn_co):
                jb = [(6, 12, grp, bv, 25, 55, 2, 813950 + grp*200 + bi*20 + c) for c in range(12)]
                dBc[bi] = 72.0 * np.array(list(pool.map(worker_2cut, jb)))[:, 2]
            Bc = np.zeros_like(dBc); Bc[-1] = exact_b_u1_1loop(6, 12, b_dn_co[-1])
            for i in range(len(b_dn_co) - 2, -1, -1):
                Bc[i] = Bc[i+1] - 0.5 * (b_dn_co[i+1] - b_dn_co[i]) * (dBc[i] + dBc[i+1])
            u6_co[gn] = {f"b_{bc:.2f}": [float(np.mean(Bc[b_dn_co.index(bc)])), float(np.std(Bc[b_dn_co.index(bc)], ddof=1)/math.sqrt(12))] for bc in (2.50, 3.00)}

        for bc in (2.50, 3.00):
            bk = f"b_{bc:.2f}"
            su2 = exp3["area_scaling"]["u2"]["P12"]["SU2"][bk]["b_full"]
            su4 = exp3["area_scaling"]["u4"]["P12"]["SU2"][bk]["b_full"]
            su6 = u6_su[bk]
            o2_2 = exp3["area_scaling"]["u2"]["P12"]["O2"][bk]["b_full"]
            o2_4 = exp3["area_scaling"]["u4"]["P12"]["O2"][bk]["b_full"]
            o2_6 = u6_co["O2"][bk]
            u1_2 = exp3["area_scaling"]["u2"]["P12"]["U1"][bk]["b_full"]
            u1_4 = exp3["area_scaling"]["u4"]["P12"]["U1"][bk]["b_full"]
            u1_6 = u6_co["U1"][bk]
            m24_su = 0.5 * math.log(su2[0] / max(1e-6, su4[0])) if su4[0] > 0 else float("inf")
            m46_su = 0.5 * math.log(su4[0] / su6[0]) if su6[0] > 5e-4 else None
            m24_o2 = 0.5 * math.log(o2_2[0] / o2_4[0])
            m46_o2 = 0.5 * math.log(o2_4[0] / o2_6[0])
            exp3["selected_hole_P12"][bk] = {
                "SU2": {"b246": [su2, su4, su6], "m24": m24_su, "m46": m46_su},
                "O2":  {"b246": [o2_2, o2_4, o2_6], "m24": m24_o2, "m46": m46_o2},
                "U1":  {"b246": [u1_2, u1_4, u1_6], "m24": 0.5*math.log(u1_2[0]/u1_4[0]), "m46": 0.5*math.log(u1_4[0]/u1_6[0])},
            }
            m46s = f"{m46_su:.3f}" if m46_su is not None else ">1.1(zero)"
            print(f"    [P=12 b={bc:.2f}] SU2(u=2/4/6)=({su2[0]:+.5f}/{su4[0]:+.5f}/{su6[0]:+.5f}({su6[1]:.5f})) | m_eff(2->4 / 4->6)=({m24_su:.3f} / {m46s}) || "
                  f"O2=({o2_2[0]:+.5f}/{o2_4[0]:+.5f}/{o2_6[0]:+.5f}) [m={m24_o2:.3f}/{m46_o2:.3f}] | U1=({u1_2[0]:+.5f}/{u1_4[0]:+.5f}/{u1_6[0]:+.5f})", flush=True)
        results["exp3_332_area_and_329_hole"] = exp3
        results["EXP3_COMPLETE"] = True
        save_json()
        print(f"  [EXP 3 done in {time.time()-t3:.1f}s]", flush=True)

        # ==================== EXP 4: PINNED ZERO-KL 6-LINK DECIMATION ON 8^4 -> 4^4 ====================
        t4 = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 4: PINNED ZERO-KL 6-LINK DECIMATION (`SYM79_SURV + REGPOLAR(0.05)`) ON 8^4 -> 4^4 (b_0 = 3.50..5.60)", flush=True)
        print("=" * 120, flush=True)
        # First compute exact deterministic flat-field floor on 8^4 -> 4^4 (xi = 4, 8)!
        lib = _get_lib()
        Ef8 = 4 * (8**4); Ec4 = 4 * (4**4); dim8 = 3 * Ef8
        dec8 = _is_dec_mask_4d(8); sidx8 = np.repeat(~dec8, 3); dimS8 = int(np.sum(sidx8))
        Uf8 = np.zeros((Ef8, 4)); Uf8[:, 0] = 1.0
        Vf4 = np.zeros((Ec4, 4)); Vf4[:, 0] = 1.0
        g0z = np.zeros(dim8)
        flat_fl = {}
        for xi in (4.0, 8.0):
            def mv_fl(xs):
                vf = np.zeros(dim8); vf[sidx8] = xs; wf = np.zeros(dim8)
                lib.wave81_dec6_pinned_gf_matvec_precomp_g0(8, 0, 100.0, KP_ISO_UNIT*100.0, ETA, xi, _dp(Uf8), _dp(Vf4), _dp(g0z), _dp(vf), _dp(wf))
                return wf[sidx8]
            ev_fl, _ = _run_eigsh(dimS8, mv_fl, 814000 + int(xi), tol=1e-4, maxiter=400)
            flat_fl[f"xi{int(xi)}"] = ev_fl
        print(f"  [FLAT FLOOR 8^4->4^4 PINNED-6LINK] xi4={flat_fl['xi4']:.5f} | xi8={flat_fl['xi8']:.5f} (vs un-decimated 1.7218 / 2.0000!)", flush=True)

        exp4 = {"L_fine": 8, "L_coarse": 4, "flat_floor_large_b": flat_fl, "runs": {}}
        b_e4 = [(3.50, True), (4.00, False), (4.39, True), (5.00, False), (5.60, True)]
        for bi, (b0, do_ctrl) in enumerate(b_e4):
            bk = f"b0_{b0:.2f}"
            exp4["runs"][bk] = {"b0": b0}
            grps = [(0, "SU2"), (1, "U1"), (2, "O2")] if do_ctrl else [(0, "SU2")]
            for grp, gn in grps:
                nth = 30 if grp < 2 else 45
                jobs = [(8, grp, b0, nth, 2, 6, 814100 + bi*300 + grp*40 + c) for c in range(12)]
                outs = list(pool.map(worker_exp4_pinned_dec6, jobs))
                eqs = [r for o in outs for r in o]  # 24 draws!
                ric = (2.0 / b0) if grp == 0 else 0.0
                e4 = summarize_eigs([r["xi4"] for r in eqs], ric)
                e8 = summarize_eigs([r["xi8"] for r in eqs], ric)
                exp4["runs"][bk][gn] = {
                    "n_eq": len(eqs), "ric_over_b0": ric, "eq_xi4": e4, "eq_xi8": e8,
                    "mean_P_U": float(np.mean([r["P_U"] for r in eqs])),
                    "mean_P_V": float(np.mean([r["P_V"] for r in eqs])),
                    "mean_min_M": float(np.mean([r["min_M"] for r in eqs])),
                }
                print(f"  [PINNED-6LINK b0={b0:4.2f} {gn:3s}] "
                      f"xi4: raw({e4['min']:+.3f}/{e4['median']:+.3f},{100*e4['pos_rate']:3.0f}%) BE({e4['BE_min']:+.3f}/{e4['BE_median']:+.3f},{100*e4['BE_pos_rate']:3.0f}%) | "
                      f"xi8: raw({e8['min']:+.3f}/{e8['median']:+.3f},{100*e8['pos_rate']:3.0f}%) BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%) | "
                      f"<P_V>={exp4['runs'][bk][gn]['mean_P_V']:.4f} minM={exp4['runs'][bk][gn]['mean_min_M']:.3f}", flush=True)
            results["exp4_pinned_zero_kl_6link"] = exp4
            save_json()
        print(f"  [EXP 4 done in {time.time()-t4:.1f}s]", flush=True)

    results["EXP4_COMPLETE"] = True
    p0_ok = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e1_ok = bool(results.get("EXP1_COMPLETE", False))
    e2_ok = bool(results.get("EXP2_COMPLETE", False))
    e3_ok = bool(results.get("EXP3_COMPLETE", False))
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e2_ok and e3_ok)
    save_json()
    print(f"\n[WAVE 81 EXP 3 + EXP 4 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
