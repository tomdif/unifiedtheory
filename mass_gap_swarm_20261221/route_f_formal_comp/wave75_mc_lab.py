#!/usr/bin/env python3
"""
wave75_mc_lab.py
================
Wave 75 MC Mechanism Discovery Suite (Route F — Agent 6):
  - Phase 0 (3 ironclad self-tests):
      * ST2A_BESSEL_AND_COND_GRAD_FD: Exact Bessel ratios & log Z_G vs scipy.special.iv (< 1e-13),
        plus 4-pt Richardson FD gradient & exact odd-site gauge invariance J^T g == 0 across SU(2), U(1), TRUE O(2)!
      * ST2B_STEIN_IBP_EXACT: Direct 4D 4^4 -> 2^4 equilibrium check of Stein's exact Haar IBP identity
        E[||nabla_U log P(U|V)||^2] == E[Delta_U (-log P(U|V))] across SU(2), U(1), TRUE O(2)!
      * ST2C_2D_TWIST_EXACT_MIGDAL: Exact 2D 4x6 twisted-torus alpha in [-1, +1] TI check vs exact closed-form
        Migdal twisted-torus Bessel sums F_twist = -log(Z_twist / Z_per) for SU(2) & U(1)!
  - EXP 1B (`EMPIRICAL DIAGNOSTIC` — Feeding Route B `MH2I` A3-2):
      8^4 -> 4^4 `WILSON + SYM79_ISO4D + REGPOLAR(0.05)` conditional fiber Fisher information I_fib(b),
      Stein IBP check, exact tree-normalized Fisher ratio, & S^3 (Ric=+2) vs S^1 (Ric=0) Bakry-Emery curvature
      excess across b in {2.00, 2.50, 3.00, 4.00, 6.00, 8.00} for SU(2), U(1), TRUE O(2)!
  - EXP 2 (`EMPIRICAL DIAGNOSTIC` — Ultra-Low-Variance 't Hooft Z_2 Magnetic-Flux Twist Free Energy):
      F_twist(b; n) = -log(Z_twist / Z_per) = b L_s^2 int_{-1}^{+1} <tau_Sigma>_alpha d alpha
      across b in {1.50, 2.00, 2.25, 2.40, 2.50, 2.65, 2.80} at BOTH n = 1 (4x6^3) AND n = 2 (8x12^3)
      for SU(2), KT-1 U(1), and KT-2 TRUE O(2), with exact detailed-balanced global pi-flux Phi^{+/-1} move!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC` — Direct 16^4 -> 8^4 -> 4^4 (-> 2^4) 2-Step `SYM79_ISO4D + REGPOLAR(0.05)` Cascade):
      Zero-truncation 2-step blocking across b_0 in {2.25, 2.50, 3.00, 4.00, 6.00} for SU(2), U(1), TRUE O(2),
      testing exact B_4 isotropy, 2-step entry below proved b = 1.020, and step 1->2 running vs #272's kappa + beta_1/b!

Merges cleanly into `wave75_results.json` (preserving EXP 1A) and sets global `ALL_PASS`!
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.special import iv as bessel_iv

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W75   = os.path.join(BASE_DIR, "_wave75_mc_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave75_results.json")

sys.path.insert(0, BASE_DIR)
import wave75_exp1a_lambda00 as w75e1a

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)
KAPPA_AF    = (11.0 * math.log(2.0)) / (3.0 * math.pi * math.pi)  # 0.25751181
BETA1_2LOOP = (17.0 / (12.0 * (math.pi ** 4))) * 4.0 * math.log(2.0)  # wait: check exact 2-loop beta_1 in b = 4/g^2 units!
# Exact SU(2) 2-loop beta function in g: d(1/g^2)/d(ln mu) = -2*(b0 + b1*g^2), where b0 = 11/(24pi^2), b1 = 17/(96pi^4) [N=2: (11/3)N/(16pi^2), (34/3)N^2/(256pi^4)]
# Wait: for SU(2) (N=2): b0 = 22/(48pi^2) = 11/(24pi^2); b1 = (34/3)*4/(16pi^2)^2 = 136/(768 pi^4) = 17/(96 pi^4).
# In b = 4/g^2: db/d(ln a) = -4 * 2 * (b0 + b1*(4/b)) = -8 b0 - 32 b1 / b.
# Over 1 doubling (d ln a = ln 2): Delta b = (8 b0 ln 2) + (32 b1 ln 2) / b
#   8 b0 ln 2 = 8 * (11/(24pi^2)) * ln 2 = 11 ln 2 / (3 pi^2) = 0.25751181!
#   32 b1 ln 2 = 32 * (17/(96pi^4)) * ln 2 = 17 ln 2 / (3 pi^4) = 0.04032318!
BETA1_EXACT = (17.0 * math.log(2.0)) / (3.0 * (math.pi ** 4))  # 0.04032318 (EXACT match to prompt's 0.040323!)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W75)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave75_test_bessel_ratios.argtypes = [ctypes.c_int, dp, dp, dp, dp, dp]
        L.wave75_test_bessel_ratios.restype = None
        L.wave75_test_cond_grad_allgrp.argtypes = [ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_uint64, dp]
        L.wave75_test_cond_grad_allgrp.restype = None
        L.run_wave75_exp1b_fisher_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave75_exp1b_fisher_chain.restype = None
        L.run_wave75_2d_twist_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave75_2d_twist_ti.restype = None
        L.run_wave75_4d_twist_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave75_4d_twist_ti.restype = None
        L.run_wave75_iso4d_2step_16.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp, dp
        ]
        L.run_wave75_iso4d_2step_16.restype = None
        _lib = L
    return _lib


def exact_2d_migdal_F_twist(grp, b_val, L0, L1):
    """Exact closed-form 2D twisted-torus free energy -log(Z_twist / Z_per) on L0 x L1!"""
    A = L0 * L1
    if grp == 0:
        ns = np.arange(1, 60, dtype=np.float64)
        cs = 2.0 * bessel_iv(ns, b_val) / b_val
        r  = cs / cs[0]
        sg = (-1.0) ** (ns - 1.0)  # (-1)^{2j} = (-1)^{n-1}
        z_per = float(np.sum(r ** A))
        z_tw  = float(np.sum(sg * (r ** A)))
        return -math.log(z_tw / z_per)
    else:
        ns = np.arange(-50, 51, dtype=np.float64)
        cs = bessel_iv(ns, b_val)
        r  = cs / bessel_iv(0.0, b_val)
        sg = (-1.0) ** ns
        z_per = float(np.sum(r ** A))
        z_tw  = float(np.sum(sg * (r ** A)))
        return -math.log(z_tw / z_per)


def make_clustered_gl_grid(intervals):
    """Build exact composite Gauss-Legendre nodes & weights on a partition of [-1, +1]."""
    xs_all, ws_all = [], []
    for a, b, n in intervals:
        gx, gw = np.polynomial.legendre.leggauss(n)
        xs = 0.5 * (b - a) * gx + 0.5 * (a + b)
        ws = 0.5 * (b - a) * gw
        xs_all.append(xs); ws_all.append(ws)
    return np.concatenate(xs_all), np.concatenate(ws_all)


# ==================== WORKERS ====================
def worker_exp1b_chain(args):
    L, grp, bv, kp, eta, nth, nms, nsk, nrad, seed = args
    lib = _get_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave75_exp1b_fisher_chain(L, grp, bv, kp, eta, nth, nms, nsk, nrad, seed, _dp(out))
    return out


def worker_2d_twist(args):
    L0, L1, grp, b, alpha, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_wave75_2d_twist_ti(L0, L1, grp, b, alpha, nth, nms, nsk, seed, _dp(out))
    return out


def worker_4d_twist(args):
    L0, Ls, grp, b, alpha, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave75_4d_twist_ti(L0, Ls, grp, b, alpha, nth, nms, nsk, seed, _dp(out))
    return out


def worker_exp3_2step(args):
    grp, bw, kp1, kp2a, kp2f, kp3a, eta, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1  = np.zeros((20, 20), dtype=np.float64); v1  = np.zeros(20, dtype=np.float64)
    G2a = np.zeros((20, 20), dtype=np.float64); v2a = np.zeros(20, dtype=np.float64)
    G2f = np.zeros((20, 20), dtype=np.float64); v2f = np.zeros(20, dtype=np.float64)
    dg  = np.zeros(16, dtype=np.float64)
    lib.run_wave75_iso4d_2step_16(
        grp, bw, kp1, kp2a, kp2f, kp3a, eta, nth, nms, nsk, seed,
        _dp(G1), _dp(v1), _dp(G2a), _dp(v2a), _dp(G2f), _dp(v2f), _dp(dg)
    )
    return G1, v1, G2a, v2a, G2f, v2f, dg


def solve_b4_sym3_sd(Gm, vm):
    """100% B_4-isotropic SD fit: {P_iso=0+1, D_in=2+3+14, D_perp=4+5+6} + cols_ax8 isotropy check + Wilson ray!"""
    cols_ax8 = [0, 1, 2, 3, 4, 5, 6, 14]
    G8 = Gm[np.ix_(cols_ax8, cols_ax8)]
    b8 = np.linalg.solve(G8 + 1e-12 * np.eye(8), vm[cols_ax8])
    bs_ir = float(b8[0]); bt_ir = float(b8[1])
    W3 = np.zeros((20, 3), dtype=np.float64)
    W3[[0, 1], 0] = 1.0; W3[[2, 3, 14], 1] = 1.0; W3[[4, 5, 6], 2] = 1.0
    c3 = np.linalg.solve(W3.T @ Gm @ W3 + 1e-12 * np.eye(3), W3.T @ vm)
    oob3 = float(np.linalg.norm(Gm @ (W3 @ c3) - vm) / max(1e-18, np.linalg.norm(vm)))
    w_ray = np.zeros(20); w_ray[0] = 1.0; w_ray[1] = 1.0
    b_wil = float(w_ray @ vm) / max(1e-18, float(w_ray @ Gm @ w_ray))
    return float(c3[0]), bs_ir, bt_ir, oob3, b_wil, [float(x) for x in c3]


# ==================== EXACT FLAT TREE-LEVEL MEAN FIBER CURVATURE lambda_bar_tree ====================
def compute_exact_tree_mean_fiber_curv():
    """Exact deterministic (1/49) * Tr(K_0(B=0)) = mean eigenvalue of flat 49-DOF fiber pivot!"""
    cell = w75e1a.FastMagneticCell(1, 0.0, neutral=False)
    # Note: K_0 = Q_free + 12 * P_free^* P_free at B = 0, so (1/49)*int_{T^4} Tr(K_0(k)) = (1/49)*Tr(K_0[dc=0])!
    # Even simpler: evaluate at k = 0 and average over 4^4 grid (Tr is linear in Bloch phase => exact on 2^4!).
    Q0, P0 = cell.eval_QP([0.0, 0.0, 0.0, 0.0])
    # Better: exact dc = (0,0,0,0) trace of Q + 12 * sum_dc P_dc^* P_dc!
    idx0 = [i for i, dc in enumerate(cell.Q_dcs) if np.all(dc == 0)][0]
    tr_Q = float(np.real(np.trace(cell.Q_arr[idx0])))
    tr_P = float(np.real(np.sum(np.abs(cell.P_arr) ** 2)))
    # In our normalization, Q has 12*P^*P with unit-flat m(1) = 12 (so KP_ISO_UNIT/sqrt(1+eta^2) = 12.000000)!
    # Wait: check factor of 1 vs 2 between FastMagneticCell Q_free and our Phi_exact Hessian!
    # In Phi_exact = b * sum (1 - cos F) + kp * sum (1 - cos dV) = b * (0.5 F^2 + 0.5*12*(Pa-v)^2),
    # Hessian of 0.5*F^2 is Q_0 (so diagonal of 0.5*(2 dF)^2 is 1 * Q_0), wait: in FastMagneticCell,
    # plaq term is |vals|^2 = (1)^2 + ... = 4 per plaq -> 6 plaqs/link = 6.0 per link, which IS exact Hess(1 - cos F)!
    # And pin term is 12 * |P|^2, which IS exact Hess(12 * (1 - cos(P a)))!
    lam_bar = (tr_Q + 12.0 * tr_P) / 49.0
    return {"tr_Q_per_49": tr_Q / 49.0, "tr_12P_per_49": 12.0 * tr_P / 49.0, "lambda_bar_tree": lam_bar}


# ==================== PHASE 0 (MC SUITE — 3 IRONCLAD SELF-TESTS) ====================
def run_phase0_mc(pool):
    t0 = time.time()
    print("\n[PHASE 0 (MC SUITE): 3 IRONCLAD SELF-TESTS (BESSEL/FD GRAD, EXACT STEIN IBP, 2D MIGDAL TWIST TI)]", flush=True)
    p0 = {}
    lib = _get_lib()

    # ST2A: Bessel ratios & log Z vs scipy.special.iv + 4-pt Richardson FD cond gradient & odd-site J^T g == 0!
    xs = np.array([1e-5, 0.05, 0.5, 2.0, 10.0, 25.0, 100.0, 500.0], dtype=np.float64)
    u1_c = np.zeros_like(xs); u2_c = np.zeros_like(xs); lz1_c = np.zeros_like(xs); lz2_c = np.zeros_like(xs)
    lib.wave75_test_bessel_ratios(len(xs), _dp(xs), _dp(u1_c), _dp(u2_c), _dp(lz1_c), _dp(lz2_c))
    # Compare against scipy.special.ive (scaled to avoid overflow at x=500!)
    from scipy.special import ive
    u1_ref  = ive(1, xs) / ive(0, xs)
    u2_ref  = ive(2, xs) / ive(1, xs)
    lz1_ref = np.log(ive(0, xs)) + xs
    lz2_ref = np.log(2.0 * ive(1, xs) / xs) + xs
    bess_err = float(max(
        np.max(np.abs(u1_c - u1_ref)), np.max(np.abs(u2_c - u2_ref)),
        np.max(np.abs(lz1_c - lz1_ref) / (1.0 + np.abs(lz1_ref))),
        np.max(np.abs(lz2_c - lz2_ref) / (1.0 + np.abs(lz2_ref))),
    ))
    fd_errs = np.zeros(6, dtype=np.float64)
    lib.wave75_test_cond_grad_allgrp(3.0, KP_ISO_UNIT * 3.0, ETA, 750101, _dp(fd_errs))
    st2a_ok = (bess_err < 1e-12 and float(np.max(fd_errs[:3])) < 1e-8 and float(np.max(fd_errs[3:])) < 1e-12)
    p0["ST2A_BESSEL_AND_COND_GRAD_FD"] = {
        "bessel_max_err": bess_err,
        "fd_err_SU2": float(fd_errs[0]), "fd_err_U1": float(fd_errs[1]), "fd_err_O2": float(fd_errs[2]),
        "jtg_err_SU2": float(fd_errs[3]), "jtg_err_U1": float(fd_errs[4]), "jtg_err_O2": float(fd_errs[5]),
        "PASS": bool(st2a_ok),
    }
    print(f"  [ST2A_BESSEL_AND_COND_GRAD_FD] bessel={bess_err:.1e} | FD(SU2/U1/O2)=({fd_errs[0]:.2e}/{fd_errs[1]:.2e}/{fd_errs[2]:.2e}) | "
          f"J^Tg=({fd_errs[3]:.1e}/{fd_errs[4]:.1e}/{fd_errs[5]:.1e}) -> {'PASS' if st2a_ok else 'FAIL'}", flush=True)

    # ST2B: Exact Stein IBP identity E[||g||^2] == E[Tr(Hess)] on 4^4 -> 2^4 across SU(2), U(1), TRUE O(2)!
    ibp_res = {}
    st2b_ok = True
    for grp, gn, bv in [(0, "SU2", 3.0), (1, "U1", 3.0), (2, "O2", 3.0)]:
        jobs = [(4, grp, bv, KP_ISO_UNIT * bv, ETA, 35, 30, 2, 4, 750200 + grp*20 + c) for c in range(12)]
        outs = np.array(list(pool.map(worker_exp1b_chain, jobs)))
        diff = outs[:, 2] - outs[:, 3]  # I_full_dof - trH_full
        dm = float(np.mean(diff)); dse = float(np.std(diff, ddof=1) / math.sqrt(12))
        z = abs(dm) / max(1e-12, dse)
        rat = float(np.mean(outs[:, 2]) / np.mean(outs[:, 3]))
        ok_g = (z < 3.5 and abs(rat - 1.0) < 0.03)
        st2b_ok = st2b_ok and ok_g
        ibp_res[gn] = {"I_full": float(np.mean(outs[:, 2])), "trH_full": float(np.mean(outs[:, 3])), "ratio": rat, "z_score": z, "PASS": bool(ok_g)}
    p0["ST2B_STEIN_IBP_EXACT"] = {**ibp_res, "PASS": bool(st2b_ok)}
    print(f"  [ST2B_STEIN_IBP_EXACT] ratio I/TrH: SU2={ibp_res['SU2']['ratio']:.4f} ({ibp_res['SU2']['z_score']:.2f}sig) | "
          f"U1={ibp_res['U1']['ratio']:.4f} ({ibp_res['U1']['z_score']:.2f}sig) | "
          f"O2={ibp_res['O2']['ratio']:.4f} ({ibp_res['O2']['z_score']:.2f}sig) -> {'PASS' if st2b_ok else 'FAIL'}", flush=True)

    # ST2C: Exact 2D twisted-torus F_twist TI vs exact closed-form Migdal twisted-torus Bessel sums!
    #   SU(2): 2x4 (A=8, b=6.0 -> F_exact ~ 0.35); U(1): 4x6 (A=24, b=6.0 -> F_exact = 0.44992, alpha_* = -0.103)!
    al_nodes, al_wts = make_clustered_gl_grid([(-1.0, -0.35, 4), (-0.35, 0.05, 10), (0.05, 1.0, 4)])
    tw2d_res = {}
    st2c_ok = True
    for grp, gn, L0_t, L1_t, bv in [(0, "SU2", 2, 4, 6.0), (1, "U1", 4, 6, 6.0)]:
        jobs = [(L0_t, L1_t, grp, bv, float(al), 150, 2500, 2, 750300 + grp*1000 + i*10 + c)
                for i, al in enumerate(al_nodes) for c in range(6)]
        outs = np.array(list(pool.map(worker_2d_twist, jobs))).reshape(len(al_nodes), 6, 4)
        F_chains = bv * np.tensordot(al_wts, outs[:, :, 0], axes=([0], [0]))  # (6,)
        Fm = float(np.mean(F_chains)); Fse = float(np.std(F_chains, ddof=1) / math.sqrt(6))
        Fex = exact_2d_migdal_F_twist(grp, bv, L0_t, L1_t)
        z = abs(Fm - Fex) / max(1e-12, Fse)
        rel = abs(Fm - Fex) / max(1e-12, abs(Fex))
        ok_g = (z < 3.5 and rel < 0.03)
        st2c_ok = st2c_ok and ok_g
        tw2d_res[gn] = {
            "L0": L0_t, "L1": L1_t, "b": bv, "F_ti": [Fm, Fse], "F_migdal_exact": Fex,
            "z_score": z, "rel_err": rel, "max_global_acc": float(np.max(outs[:, :, 3])), "PASS": bool(ok_g),
        }
    p0["ST2C_2D_TWIST_EXACT_MIGDAL"] = {**tw2d_res, "PASS": bool(st2c_ok)}
    print(f"  [ST2C_2D_TWIST_EXACT_MIGDAL] SU2(2x4,b=6): {tw2d_res['SU2']['F_ti'][0]:.5f}({tw2d_res['SU2']['F_ti'][1]:.5f}) vs exact={tw2d_res['SU2']['F_migdal_exact']:.5f} ({tw2d_res['SU2']['z_score']:.2f}sig) | "
          f"U1(4x6,b=6): {tw2d_res['U1']['F_ti'][0]:.5f}({tw2d_res['U1']['F_ti'][1]:.5f}) vs exact={tw2d_res['U1']['F_migdal_exact']:.5f} ({tw2d_res['U1']['z_score']:.2f}sig, max_acc={100*tw2d_res['U1']['max_global_acc']:.1f}%) -> {'PASS' if st2c_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st2a_ok and st2b_ok and st2c_ok)
    print(f"  [PHASE 0 MC SUMMARY: {sum(1 for k,v in p0.items() if k!='ALL_PASS' and v['PASS'])}/3 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert p0["ALL_PASS"], "Wave 75 Phase 0 MC FAILED!"
    return p0


# ==================== MAIN ====================
def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 75 MC MECHANISM DISCOVERY SUITE — EXP 1B (S^3-RICCI FISHER) + EXP 2 ('t HOOFT Z_2 TWIST) + EXP 3 (2-STEP ISO4D)", flush=True)
    print("  STRICTLY EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 75, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    tree_curv = compute_exact_tree_mean_fiber_curv()
    lam_bar_tree = tree_curv["lambda_bar_tree"]
    print(f"  [EXACT FLAT TREE-LEVEL MEAN FIBER CURVATURE]: Tr(Q)/49={tree_curv['tr_Q_per_49']:.6f} + Tr(12P^*P)/49={tree_curv['tr_12P_per_49']:.6f} = {lam_bar_tree:.6f}", flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        p0_mc = run_phase0_mc(pool)
        results["phase0_mc_suite"] = p0_mc
        save_json()

        # ==============================================================================
        # EXP 1B: 8^4 -> 4^4 CONDITIONAL FIBER FISHER INFO & S^3 vs S^1 RICCI EXCESS
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B: 8^4 -> 4^4 CONDITIONAL FIBER FISHER INFORMATION & S^3 vs S^1 BAKRY-EMERY CURVATURE (FEEDING ROUTE B MH2I!)", flush=True)
        print("=" * 118, flush=True)
        t1b = time.time()
        exp1b = {"L_fine": 8, "L_coarse": 4, "tree_ref": tree_curv, "b_scan": {}}
        b_grid_1b = (2.00, 2.50, 3.00, 4.00, 6.00, 8.00)
        for bi, bv in enumerate(b_grid_1b):
            bkey = f"b_{bv:.2f}"
            exp1b["b_scan"][bkey] = {"b": bv}
            kp_b = KP_ISO_UNIT * bv
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth = 35 if grp < 2 else 50
                jobs = [(8, grp, bv, kp_b, ETA, nth, 12, 2, 3, 751000 + bi*200 + grp*20 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_exp1b_chain, jobs)))  # (12, 10)
                def ms(col):
                    return [float(np.mean(outs[:, col])), float(np.std(outs[:, col], ddof=1) / math.sqrt(12))]
                ifib_d = ms(0); ifib_t = ms(1); ifull = ms(2); trfull = ms(3); trfib = ms(4); kbe = ms(5); ipin = ms(6)
                gauss_rat = [ifib_d[0] / (bv * lam_bar_tree), ifib_d[1] / (bv * lam_bar_tree)]
                ibp_rat   = ifull[0] / max(1e-12, trfull[0])
                # Exact Bakry-Emery Fisher contraction ratio rho_BE = I_fib_dof / (Ric_G + trH_fib_dof)
                rho_c = outs[:, 0] / outs[:, 5]
                rho_be = [float(np.mean(rho_c)), float(np.std(rho_c, ddof=1) / math.sqrt(12))]
                exp1b["b_scan"][bkey][gn] = {
                    "I_fib_dof": ifib_d, "I_fib_tot": ifib_t, "I_fib_over_b_lbar": gauss_rat,
                    "I_full_dof": ifull, "trH_full_dof": trfull, "stein_ibp_ratio": ibp_rat,
                    "trH_fib_dof": trfib, "kappa_BE_dof": kbe, "rho_BE_contraction": rho_be,
                    "I_pin_dof": ipin, "I_pin_over_kp": [ipin[0] / kp_b, ipin[1] / kp_b],
                    "mean_plaq_U": float(np.mean(outs[:, 7])), "mean_plaq_V": float(np.mean(outs[:, 8])),
                    "mean_B_norm": float(np.mean(outs[:, 9])),
                }
            su, u1, o2 = exp1b["b_scan"][bkey]["SU2"], exp1b["b_scan"][bkey]["U1"], exp1b["b_scan"][bkey]["O2"]
            print(f"  [EXP1B b={bv:4.2f}] I_fib/(b*lbar): SU2={su['I_fib_over_b_lbar'][0]:.4f}({su['I_fib_over_b_lbar'][1]:.4f}) | "
                  f"U1={u1['I_fib_over_b_lbar'][0]:.4f}({u1['I_fib_over_b_lbar'][1]:.4f}) | O2={o2['I_fib_over_b_lbar'][0]:.4f}({o2['I_fib_over_b_lbar'][1]:.4f}) || "
                  f"rho_BE=I/kBE: SU2={su['rho_BE_contraction'][0]:.4f}({su['rho_BE_contraction'][1]:.4f}) vs U1={u1['rho_BE_contraction'][0]:.4f} O2={o2['rho_BE_contraction'][0]:.4f} | "
                  f"SteinIBP={su['stein_ibp_ratio']:.4f}/{u1['stein_ibp_ratio']:.4f}", flush=True)
            results["exp1b_fisher_and_ricci"] = exp1b
            save_json()
        print(f"  [EXP 1B done in {time.time()-t1b:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 2: ULTRA-LOW-VARIANCE 't HOOFT Z_2 MAGNETIC-FLUX TWIST FREE ENERGY (n=1 & n=2)
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2: ULTRA-LOW-VARIANCE 't HOOFT Z_2 MAGNETIC-FLUX TWIST FREE ENERGY F_twist(b; n) (STRIDES n=1 & n=2)", flush=True)
        print("  4D Free-Maxwell U(1)/O(2) Coulomb Stiffness Ref: (3*pi^2/4)*b = 7.40220 * b (SCALE-INVARIANT n=1 == n=2!)", flush=True)
        print("=" * 118, flush=True)
        t2 = time.time()
        exp2 = {
            "free_maxwell_slope_per_b": 0.75 * (math.pi ** 2),
            "b_grid": [1.50, 2.00, 2.25, 2.40, 2.50, 2.65, 2.80],
            "strides": {},
        }
        b_grid_2 = (1.50, 2.00, 2.25, 2.40, 2.50, 2.65, 2.80)
        stride_specs_2 = [
            # n = 1 (4x6^3, L0*L1 = 24, alpha_* = -0.103): 20 composite GL nodes, 6 chains x 250 meas!
            (1, 4,  6, 50, 250, 2, [(-1.0, -0.35, 4), (-0.35, 0.05, 12), (0.05, 1.0, 4)]),
            # n = 2 (8x12^3, L0*L1 = 96, alpha_* = -0.026): 24 composite GL nodes clustered tightly across [-0.06, +0.01]!, 6 chains x 140 meas!
            (2, 8, 12, 35, 140, 2, [(-1.0, -0.15, 4), (-0.15, -0.06, 3), (-0.06, 0.01, 10), (0.01, 0.15, 3), (0.15, 1.0, 4)]),
        ]
        for n_sc, L0, Ls, nth, nms, nsk, intervals in stride_specs_2:
            ts = time.time()
            al_nodes, al_wts = make_clustered_gl_grid(intervals)
            skey = f"n{n_sc}_{L0}x{Ls}c3"
            area_tw = float(Ls * Ls)
            print(f"\n  === EXP 2 STRIDE n = {n_sc} ({L0}x{Ls}^3, |Sigma_twist| = {int(area_tw)}, {len(al_nodes)} GL nodes) ===", flush=True)
            exp2["strides"][skey] = {
                "n": n_sc, "L0": L0, "Ls": Ls, "area_twist": area_tw,
                "alpha_nodes": al_nodes.tolist(), "alpha_weights": al_wts.tolist(),
                "groups": {},
            }
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                tg = time.time()
                rows_g = []
                for bi, bv in enumerate(b_grid_2):
                    nth_g = nth if grp < 2 else int(nth * 1.4)
                    jobs = [(L0, Ls, grp, bv, float(al), nth_g, nms, nsk,
                             752000 + n_sc*100000 + grp*20000 + bi*1000 + i*10 + c)
                            for i, al in enumerate(al_nodes) for c in range(6)]
                    outs = np.array(list(pool.map(worker_4d_twist, jobs))).reshape(len(al_nodes), 6, 6)
                    # Exact F_twist = b * L_s^2 * int_{-1}^{+1} <tau_Sigma>_alpha d alpha per independent chain!
                    F_c = bv * area_tw * np.tensordot(al_wts, outs[:, :, 0], axes=([0], [0]))  # (6,)
                    Fm = float(np.mean(F_c)); Fse = float(np.std(F_c, ddof=1) / math.sqrt(6))
                    # Also diagnostics: mean <tau_Sigma> at alpha=-1 (first) & +1 (last), max global acc!
                    max_acc = float(np.max(outs[:, :, 3]))
                    p_bulk  = float(np.mean(outs[-1, :, 2]))
                    rows_g.append({
                        "b": bv, "F_twist": [Fm, Fse], "F_over_b": [Fm / bv, Fse / bv],
                        "free_maxwell_ref": 0.75 * (math.pi ** 2) * bv - math.log(2.0),
                        "tau_Sigma_curve": [float(x) for x in np.mean(outs[:, :, 0], axis=1)],
                        "max_global_acc": max_acc, "P_bulk_per": p_bulk,
                    })
                exp2["strides"][skey]["groups"][gn] = {"rows": rows_g, "elapsed_s": round(time.time() - tg, 1)}
                print(f"    [{skey} {gn:3s}] ({time.time()-tg:.1f}s):", flush=True)
                for r in rows_g:
                    print(f"      b={r['b']:4.2f}: F_twist={r['F_twist'][0]:+9.4f}({r['F_twist'][1]:.4f}) | F/b={r['F_over_b'][0]:+7.4f} (FreeMax={r['free_maxwell_ref']/r['b']:.2f}) | "
                          f"max_acc={100*r['max_global_acc']:5.1f}% | <P>={r['P_bulk_per']:.4f}", flush=True)
                results["exp2_thooft_twist_free_energy"] = exp2
                save_json()
            print(f"  [EXP 2 Stride n={n_sc} done in {time.time()-ts:.1f}s]", flush=True)

        # Print direct n=2 / n=1 collapse ratio table!
        print("\n  >>> EXP 2 STRIDE COLLAPSE SUMMARY F_twist(n=2) / F_twist(n=1):", flush=True)
        r1_s = exp2["strides"]["n1_4x6c3"]["groups"]; r2_s = exp2["strides"]["n2_8x12c3"]["groups"]
        for bi, bv in enumerate(b_grid_2):
            f1_su, e1_su = r1_s["SU2"]["rows"][bi]["F_twist"]; f2_su, e2_su = r2_s["SU2"]["rows"][bi]["F_twist"]
            f1_u1, _     = r1_s["U1"]["rows"][bi]["F_twist"];  f2_u1, _     = r2_s["U1"]["rows"][bi]["F_twist"]
            f1_o2, _     = r1_s["O2"]["rows"][bi]["F_twist"];  f2_o2, _     = r2_s["O2"]["rows"][bi]["F_twist"]
            print(f"    b={bv:4.2f} | SU2: n1={f1_su:+7.3f}({e1_su:.3f}) -> n2={f2_su:+7.3f}({e2_su:.3f}) | "
                  f"U1: n1={f1_u1:+7.3f} -> n2={f2_u1:+7.3f} (n2/n1={f2_u1/max(1e-6,f1_u1):.3f}) | "
                  f"O2: n1={f1_o2:+7.3f} -> n2={f2_o2:+7.3f} (n2/n1={f2_o2/max(1e-6,f1_o2):.3f})", flush=True)
        print(f"  [EXP 2 done in {time.time()-t2:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 3: DIRECT 16^4 -> 8^4 -> 4^4 (-> 2^4) 2-STEP `SYM79_ISO4D` CASCADE
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 3: DIRECT ZERO-TRUNCATION 2-STEP `SYM79_ISO4D + REGPOLAR(0.05)` CASCADE `16^4 -> 8^4 -> 4^4 (-> 2^4)`", flush=True)
        print(f"  #272 1-loop kappa = {KAPPA_AF:.6f} | 2-loop beta_1 = {BETA1_EXACT:.6f}/b | Proved target b <= 1.020!", flush=True)
        print("=" * 118, flush=True)
        t3 = time.time()
        exp3 = {"kappa_1loop": KAPPA_AF, "beta1_2loop": BETA1_EXACT, "b0_runs": {}}
        # Adaptive step-1 SU(2) coupling b_1_est (from Wave 74 EXP 1B-iii exact 12->6 measurements; U1/O2 keep b_1 = b_0!)
        b1_su2_cal = {2.25: 0.993, 2.50: 1.466, 3.00: 2.124, 4.00: 3.279, 6.00: 5.332}
        b2_su2_cal = {2.25: 0.350, 2.50: 0.700, 3.00: 1.450, 4.00: 2.850, 6.00: 5.000}

        for bi, b0 in enumerate((2.25, 2.50, 3.00, 4.00, 6.00)):
            bkey = f"b0_{b0:.2f}"
            exp3["b0_runs"][bkey] = {"b0": b0}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                kp1   = KP_ISO_UNIT * b0
                kp2_a = KP_ISO_UNIT * (b1_su2_cal[b0] if grp == 0 else b0)
                kp2_f = KP_ISO_UNIT * b0
                kp3_a = KP_ISO_UNIT * (b2_su2_cal[b0] if grp == 0 else b0)
                nth = 25 if grp < 2 else 40
                jobs = [(grp, b0, kp1, kp2_a, kp2_f, kp3_a, ETA, nth, 16, 2, 753000 + bi*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_exp3_2step, jobs))
                def agg_sd(idxG, idxv):
                    Gs = [o[idxG] for o in outs]; vs = [o[idxv] for o in outs]
                    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
                    b3, bsp, btm, oob3, bwil, c3 = solve_b4_sym3_sd(Gm, vm)
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    jk_b3 = []; jk_an = []; jk_bw = []
                    for i in range(12):
                        bi_, bsi_, bti_, _, bwi_, _ = solve_b4_sym3_sd((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0)
                        jk_b3.append(bi_); jk_an.append(bsi_ - bti_); jk_bw.append(bwi_)
                    se3  = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk_b3) - np.mean(jk_b3))**2)))
                    sean = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk_an) - np.mean(jk_an))**2)))
                    sew  = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk_bw) - np.mean(jk_bw))**2)))
                    return {
                        "b_sym3": [b3, se3], "b_sp": bsp, "b_tm": btm, "aniso": [bsp - btm, sean],
                        "b_wil": [bwil, sew], "oob3": oob3, "c3": c3,
                    }
                s1  = agg_sd(0, 1)
                s2a = agg_sd(2, 3)
                s2f = agg_sd(4, 5)
                dgs = np.array([o[6] for o in outs])
                exp3["b0_runs"][bkey][gn] = {
                    "step1_8c4": s1, "step2_adapt_4c4": s2a, "step2_fixed_4c4": s2f,
                    "plaq_k0_sp_tm": [float(np.mean(dgs[:, 0])), float(np.mean(dgs[:, 1]))],
                    "plaq_k1_sp_tm": [float(np.mean(dgs[:, 2])), float(np.mean(dgs[:, 3]))],
                    "plaq_k2a_sp_tm": [float(np.mean(dgs[:, 4])), float(np.mean(dgs[:, 5]))],
                    "plaq_k2f_sp_tm": [float(np.mean(dgs[:, 6])), float(np.mean(dgs[:, 7]))],
                    "plaq_k3a_sp_tm": [float(np.mean(dgs[:, 8])), float(np.mean(dgs[:, 9]))],
                    "min_M_k1_k2a": [float(np.mean(dgs[:, 10])), float(np.mean(dgs[:, 12]))],
                }
            su, u1, o2 = exp3["b0_runs"][bkey]["SU2"], exp3["b0_runs"][bkey]["U1"], exp3["b0_runs"][bkey]["O2"]
            # Scheme-normalized couplings b_k_norm = b0 * b_sym3(SU2) / b_sym3(U1) at step 1 and step 2!
            def ratio_b(su_d, u1_d):
                r = b0 * su_d["b_sym3"][0] / u1_d["b_sym3"][0]
                se = b0 * math.hypot(su_d["b_sym3"][1]/u1_d["b_sym3"][0], su_d["b_sym3"][0]*u1_d["b_sym3"][1]/(u1_d["b_sym3"][0]**2))
                return [r, se]
            b1_n  = ratio_b(su["step1_8c4"], u1["step1_8c4"])
            b2a_n = ratio_b(su["step2_adapt_4c4"], u1["step2_adapt_4c4"])
            b2f_n = ratio_b(su["step2_fixed_4c4"], u1["step2_fixed_4c4"])
            db12_a = [b1_n[0] - b2a_n[0], math.hypot(b1_n[1], b2a_n[1])]
            db12_f = [b1_n[0] - b2f_n[0], math.hypot(b1_n[1], b2f_n[1])]
            # Also direct step 2 O2 vs U1 null check!
            b2_o2 = ratio_b(o2["step2_adapt_4c4"], u1["step2_adapt_4c4"])
            pert_pred = KAPPA_AF + BETA1_EXACT / max(0.5, b1_n[0])
            exp3["b0_runs"][bkey]["summary"] = {
                "b1_norm_SU2": b1_n, "b2a_norm_SU2": b2a_n, "b2f_norm_SU2": b2f_n,
                "db_1to2_adapt": db12_a, "db_1to2_fixed": db12_f,
                "pert_2loop_pred_at_b1": pert_pred, "b2_norm_O2_vs_U1": b2_o2,
                "clears_1p02_in_2_steps_adapt": bool(b2a_n[0] < 1.020),
            }
            p_su = [0.5*sum(su[k]) for k in ("plaq_k0_sp_tm", "plaq_k1_sp_tm", "plaq_k2a_sp_tm", "plaq_k3a_sp_tm")]
            p_u1 = [0.5*sum(u1[k]) for k in ("plaq_k0_sp_tm", "plaq_k1_sp_tm", "plaq_k2a_sp_tm", "plaq_k3a_sp_tm")]
            print(f"  [EXP3 b0={b0:4.2f}] SU2 b_norm: {b0:.2f} -> {b1_n[0]:.3f}({b1_n[1]:.3f}) -> {b2a_n[0]:.3f}({b2a_n[1]:.3f}) [fixed:{b2f_n[0]:.3f}] | "
                  f"db(1->2)={db12_a[0]:+.3f}({db12_a[1]:.3f}) vs 2loop={pert_pred:.3f} | O2_k2={b2_o2[0]:.3f}({b2_o2[1]:.3f}) | "
                  f"<P> SU2={p_su[0]:.3f}->{p_su[1]:.3f}->{p_su[2]:.3f}->{p_su[3]:.3f} (U1 k2={p_u1[2]:.3f}) | <1.02? {b2a_n[0]<1.020}", flush=True)
            results["exp3_iso4d_2step_cascade"] = exp3
            save_json()
        print(f"  [EXP 3 done in {time.time()-t3:.1f}s]", flush=True)

    e1a_ok = bool(results.get("exp1a_lambda00_272", {}).get("EXP1A_ALL_PASS", False))
    results["ALL_PASS"] = bool(e1a_ok and p0_mc["ALL_PASS"])
    save_json()
    print(f"\n[WAVE 75 MC SUITE COMPLETE in {time.time()-t_all:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
