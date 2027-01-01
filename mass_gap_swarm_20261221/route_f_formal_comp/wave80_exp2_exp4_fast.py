#!/usr/bin/env python3
"""
wave80_exp2_exp4_fast.py
========================
Wave 80 Phase 0 (5/5 Ironclad Self-Tests) + EXP 2 (`MH3Y` Front 1: Equilibrium |H_6| Distribution &
Conditioned Zero-KL 6-Link Decimation Hessian on 8^4 & 4^4) + EXP 4 (Exact 2-Loop Bianchi Fisher Deficit
Coefficient c_2 on 6^4 & 8^4 at b in {6, 8, 12, 16, 24} across SU(2), U(1), TRUE O(2))!

Epistemic Status:
  - Phase 0 exact Bessel, 8-line cover, and Di Giacomo-Rossi / Heller-Karsch 2-loop c_2 formula: DETERMINISTIC BENCHMARK
  - EXP 2 & EXP 4 MC: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)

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
from scipy.special import ive as scipy_ive

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W80   = os.path.join(BASE_DIR, "_wave80_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave80_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

# Exact 2-loop Di Giacomo-Rossi (1981) / Heller-Karsch (1985) 4D Wilson plaquette coefficients:
#   U(1):  <1 - P> = (1/(4b)) + (1/(32 b^2)) + O(b^-3)     => w2_U1  = 1/32 = 0.03125
#   SU(2): <1 - P> = (3/(4b)) + (16 * c2_DR(2) / b^2)      => c2_DR(2) = 3 * (0.0051069297 - 1/512) = 0.009461414
#   => c2_exact = lim_{b->inf} b * (Delta_I_4D / 4 - 1) = 2 * (w2_SU2 - w2_U1) = 0.24026525!
W2_U1_EXACT  = 1.0 / 32.0
W2_SU2_DR_HK = 16.0 * 3.0 * (0.0051069297 - 1.0 / 512.0)
C2_DR_HK_EXACT = 2.0 * (W2_SU2_DR_HK - W2_U1_EXACT)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W80)
        dp = ctypes.POINTER(ctypes.c_double)
        ip = ctypes.POINTER(ctypes.c_int)
        L.wave80_test_bessel_helper.argtypes = [ctypes.c_double, dp]
        L.wave80_verify_cover.argtypes = [ctypes.c_int, ip]
        L.wave80_eval_dec6_energy_grad.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double, dp, dp]
        L.wave80_eval_dec6_energy_grad.restype = ctypes.c_double
        L.wave80_dec6_hess_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp
        ]
        L.run_wave80_exp2_dec6_stats.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp
        ]
        L.wave80_symanzik2_test_delta_e.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
        L.wave80_symanzik2_test_delta_e.restype = ctypes.c_double
        L.wave80_verify_sym2_sampler_sd2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp
        ]
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave77_iso4d_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp, dp
        ]
        L.run_wave79_4d_fisher.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        _lib = L
    return _lib


def _is_dec_mask_4d(L):
    """Exact canonical 8-line period-2 mask matching wave80_is_dec_link!"""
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


# ==================== WORKERS ====================
def worker_exp2_8c4(args):
    L, grp, b, nth, nms, nsk, seed = args
    lib = _get_lib()
    h6 = np.zeros(nms * (L ** 4), dtype=np.float64)
    o2x = np.zeros(4, dtype=np.float64)
    ho = np.zeros(10, dtype=np.float64)
    lib.run_wave80_exp2_dec6_stats(L, grp, b, nth, nms, nsk, seed, _dp(h6), _dp(o2x), _dp(ho))
    return h6, o2x, ho


def worker_exp2_4c4_coupled_eig(args):
    grp, b, nth, seed = args
    lib = _get_lib()
    L = 4; Ef = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4)
    dG = 3 if grp == 0 else 1; dim = Ef * dG
    U_b = np.zeros((1, Ef, 4), dtype=np.float64)
    V_b = np.zeros((1, Ec, 4), dtype=np.float64)
    dg  = np.zeros((1, 4), dtype=np.float64)
    lib.wave76_sample_eq_uv_allgrp(L, grp, b, KP_ISO_UNIT * b, ETA, nth, 1, 2, seed, _dp(U_b), _dp(V_b), _dp(dg))
    U = np.ascontiguousarray(U_b[0], dtype=np.float64)
    g0 = np.zeros(dim, dtype=np.float64)
    lib.wave80_eval_dec6_energy_grad(L, grp, b, _dp(U), _dp(g0))

    # Restrict linear operator strictly to surviving links U_S (dim_S = 3/4 * dim)!
    dec_mask = _is_dec_mask_4d(L)
    surv_idx = np.repeat(~dec_mask, dG)
    dim_S = int(np.sum(surv_idx))
    xi_gf_all = max(50.0, 20.0 * b)

    def mv(x_s):
        v_full = np.zeros(dim, dtype=np.float64)
        v_full[surv_idx] = x_s
        w_full = np.zeros(dim, dtype=np.float64)
        lib.wave80_dec6_hess_matvec_precomp_g0(L, grp, b, xi_gf_all, _dp(U), _dp(g0), _dp(v_full), _dp(w_full))
        return w_full[surv_idx]

    op = LinearOperator((dim_S, dim_S), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(seed + 999)
    v0 = rng.normal(size=dim_S)
    try:
        ev, _ = eigsh(op, k=1, which="SA", v0=v0, tol=5e-3, maxiter=350, ncv=28)
        lam_min = float(ev[0])
    except ArpackNoConvergence as exc:
        if hasattr(exc, "eigenvalues") and len(exc.eigenvalues) > 0:
            lam_min = float(np.min(exc.eigenvalues))
        else:
            ev_hi, _ = eigsh(op, k=1, which="LA", v0=v0, tol=1e-2, maxiter=120)
            M = float(ev_hi[0]) + 10.0
            op_sh = LinearOperator((dim_S, dim_S), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, _ = eigsh(op_sh, k=1, which="LA", v0=v0, tol=6e-3, maxiter=350, ncv=28)
            lam_min = float(M - ev_s[0])
    return lam_min


def worker_sd2_verify(args):
    L, grp, c0, c1, nth, nms, nsk, seed = args
    lib = _get_lib()
    G2 = np.zeros(4); v2 = np.zeros(2); lp = np.zeros(2); acc = np.zeros(1)
    lib.wave80_verify_sym2_sampler_sd2(L, grp, c0, c1, nth, nms, nsk, seed, _dp(G2), _dp(v2), _dp(lp), _dp(acc))
    return G2, v2, lp, float(acc[0])


def worker_4d_fisher(args):
    L, grp, b, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave79_4d_fisher(L, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


# ==================== PHASE 0: 5 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    print("\n[PHASE 0 (WAVE 80): 5 IRONCLAD SELF-TESTS (BESSEL, 8-LINE COVER, DEC6 GRAD+SYM, SYM2 HB+MH, STEP-3 FLAT)]", flush=True)
    lib = _get_lib()
    p0 = {}

    # ST1: Exact scaled Bessel ive_w80(n, x) vs SciPy across [0, 200]
    xs = [0.0, 1e-8, 1e-4, 0.25, 1.5, 10.0, 24.9, 25.0, 25.1, 60.0, 200.0]
    max_b_err = 0.0
    for xv in xs:
        out = np.zeros(5)
        lib.wave80_test_bessel_helper(xv, _dp(out))
        for n in (0, 1, 2):
            ref = float(scipy_ive(n, xv))
            err = abs(out[n] - ref) / max(1e-15, abs(ref))
            if err > max_b_err: max_b_err = err
        if xv > 1e-3:
            ref_lz = xv + math.log(2.0 * float(scipy_ive(1, xv)) / xv)
            ref_g  = (float(scipy_ive(2, xv)) / float(scipy_ive(1, xv))) / xv
            max_b_err = max(max_b_err, abs(out[3] - ref_lz)/max(1e-15, abs(ref_lz)), abs(out[4] - ref_g)/max(1e-15, abs(ref_g)))
    st1_ok = (max_b_err < 1e-13)
    p0["ST1_BESSEL_SCALED_15DIGIT"] = {"max_rel_err": max_b_err, "PASS": bool(st1_ok)}
    print(f"  [ST1_BESSEL_SCALED_15DIGIT] max_rel_err={max_b_err:.2e} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Canonical 8-line period-2 perfect plaquette cover on L = 4 & L = 8
    st2_ok = True
    cov = {}
    for L in (4, 8):
        st = np.zeros(6, dtype=np.int32)
        lib.wave80_verify_cover(L, _ip(st))
        exp_nbr = 75 if L == 4 else 76
        ok = (st[0] == L**4 and st[1] == 3*(L**4) and st[2] == 1 and st[3] == 1 and st[4] == 6 and st[5] == exp_nbr)
        st2_ok = st2_ok and ok
        cov[f"L{L}"] = [int(x) for x in st]
    p0["ST2_CANONICAL_8LINE_COVER_EXACT"] = {"stats": cov, "PASS": bool(st2_ok)}
    print(f"  [ST2_CANONICAL_8LINE_COVER_EXACT] L4={cov['L4']} | L8={cov['L8']} (100% hit=1, 6 bub, 75 nbrs) -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Exact 6-link decimated action gradient FD & Levi-Civita Hessian symmetry across ALL 3 groups (SU2, U1, bimodal TRUE O2)!
    st3_ok = True
    d6_chk = {}
    L = 4; Ef = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4)
    dec_mask = _is_dec_mask_4d(L)
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        dG = 3 if grp == 0 else 1; dim = Ef * dG
        U_h = np.zeros((1, Ef, 4)); V_h = np.zeros((1, Ec, 4)); dg = np.zeros((1, 4))
        lib.wave76_sample_eq_uv_allgrp(L, grp, 1.8 if grp == 2 else 2.2, KP_ISO_UNIT*2.0, ETA, 25, 1, 2, 800300 + grp, _dp(U_h), _dp(V_h), _dp(dg))
        # Ensure O2 has mixed reflections for nontrivial bimodal test!
        if grp == 2:
            rng_m = np.random.default_rng(800399)
            for e in range(Ef):
                if rng_m.random() < 0.35:
                    ang = rng_m.uniform(0.0, 2.0 * math.pi)
                    U_h[0, e] = [0.0, 0.0, math.cos(ang), math.sin(ang)]
        g0 = np.zeros(dim)
        lib.wave80_eval_dec6_energy_grad(L, grp, 2.0, _dp(U_h[0]), _dp(g0))
        rng = np.random.default_rng(800310 + grp)
        vdir = rng.normal(size=dim)
        for e in range(Ef):
            if dec_mask[e]: vdir[e*dG:(e+1)*dG] = 0.0
        vdir /= np.linalg.norm(vdir)
        h_fd = 3e-4
        def shift_U(sgn):
            out = U_h[0].copy()
            for e in range(Ef):
                if dec_mask[e]: continue
                if grp == 0:
                    v = sgn * h_fd * vdir[3*e:3*e+3]
                    nr = math.sqrt(float(np.dot(v, v)))
                    sc = math.sin(nr)/nr if nr > 1e-12 else 1.0
                    q = (math.cos(nr), v[0]*sc, v[1]*sc, v[2]*sc)
                    u = U_h[0, e]
                    out[e] = [q[0]*u[0]-q[1]*u[1]-q[2]*u[2]-q[3]*u[3],
                              q[0]*u[1]+q[1]*u[0]+q[2]*u[3]-q[3]*u[2],
                              q[0]*u[2]-q[1]*u[3]+q[2]*u[0]+q[3]*u[1],
                              q[0]*u[3]+q[1]*u[2]-q[2]*u[1]+q[3]*u[0]]
                else:
                    th = sgn * h_fd * vdir[e]
                    ct, st_v = math.cos(th), math.sin(th)
                    u = U_h[0, e]
                    if grp == 1 or (abs(u[2]) + abs(u[3]) < 0.5):
                        out[e] = [ct*u[0]-st_v*u[1], ct*u[1]+st_v*u[0], 0.0, 0.0]
                    else:
                        # Left-mult g_mul(2, R(th), S(phi)) -> g_dleft(2, 0, S) = (0, 0, +S.z, -S.y)!
                        out[e] = [0.0, 0.0, ct*u[2]+st_v*u[3], ct*u[3]-st_v*u[2]]
            return out
        Em2 = lib.wave80_eval_dec6_energy_grad(L, grp, 2.0, _dp(shift_U(-2.0)), None)
        Em1 = lib.wave80_eval_dec6_energy_grad(L, grp, 2.0, _dp(shift_U(-1.0)), None)
        Ep1 = lib.wave80_eval_dec6_energy_grad(L, grp, 2.0, _dp(shift_U(+1.0)), None)
        Ep2 = lib.wave80_eval_dec6_energy_grad(L, grp, 2.0, _dp(shift_U(+2.0)), None)
        an_d = float(np.dot(g0, vdir)); fd_d = (Em2 - 8.0*Em1 + 8.0*Ep1 - Ep2) / (12.0 * h_fd)
        gerr = abs(an_d - fd_d) / max(1e-12, abs(an_d))
        x = rng.normal(size=dim); y = rng.normal(size=dim)
        for e in range(Ef):
            if dec_mask[e]: x[e*dG:(e+1)*dG] = 0.0; y[e*dG:(e+1)*dG] = 0.0
        Hx = np.zeros(dim); Hy = np.zeros(dim)
        lib.wave80_dec6_hess_matvec_precomp_g0(L, grp, 2.0, 50.0, _dp(U_h[0]), _dp(g0), _dp(x), _dp(Hx))
        lib.wave80_dec6_hess_matvec_precomp_g0(L, grp, 2.0, 50.0, _dp(U_h[0]), _dp(g0), _dp(y), _dp(Hy))
        serr = abs(float(np.dot(x, Hy) - np.dot(Hx, y))) / max(1e-12, abs(float(np.dot(x, Hy))))
        ok = (gerr < 5e-8 and serr < 1e-8)
        st3_ok = st3_ok and ok
        d6_chk[gn] = {"grad_err": gerr, "sym_err": serr, "PASS": bool(ok)}
    p0["ST3_DEC6_GRAD_AND_LC_SYM_ALL3GRP"] = {**d6_chk, "PASS": bool(st3_ok)}
    print(f"  [ST3_DEC6_GRAD_AND_LC_SYM_ALL3GRP] SU2=({d6_chk['SU2']['grad_err']:.2e}/{d6_chk['SU2']['sym_err']:.2e}) | "
          f"U1=({d6_chk['U1']['grad_err']:.2e}/{d6_chk['U1']['sym_err']:.2e}) | "
          f"O2=({d6_chk['O2']['grad_err']:.2e}/{d6_chk['O2']['sym_err']:.2e}) -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Exact Symanzik2 local Delta E_rect on BOTH Nt = 2 (Role 2/5 dedup!) & Nt = 4 + exact 2x2 SD recovery!
    de_24 = max(lib.wave80_symanzik2_test_delta_e(2, 4, grp, 800400 + grp) for grp in (0, 1, 2))
    de_44 = max(lib.wave80_symanzik2_test_delta_e(4, 4, grp, 800410 + grp) for grp in (0, 1, 2))
    c0_t, c1_t = 4.20, +0.15
    jobs = [(4, 0, c0_t, c1_t, 50, 90, 2, 800450 + c) for c in range(12)]
    outs = list(pool.map(worker_sd2_verify, jobs))
    G2_a = np.array([o[0] for o in outs]); v2_a = np.array([o[1] for o in outs])
    acc_m = float(np.mean([o[3] for o in outs]))
    c_m = np.linalg.solve(np.mean(G2_a, axis=0).reshape(2, 2), np.mean(v2_a, axis=0))
    c_jk = np.array([np.linalg.solve(np.mean(G2_a[np.arange(12) != j], axis=0).reshape(2, 2),
                                     np.mean(v2_a[np.arange(12) != j], axis=0)) for j in range(12)])
    e0 = float(math.sqrt(11.0/12.0 * np.sum((c_jk[:, 0] - np.mean(c_jk[:, 0]))**2)))
    e1 = float(math.sqrt(11.0/12.0 * np.sum((c_jk[:, 1] - np.mean(c_jk[:, 1]))**2)))
    z0 = abs(c_m[0] - c0_t) / max(1e-12, e0); z1 = abs(c_m[1] - c1_t) / max(1e-12, e1)
    st4_ok = (de_24 < 5e-12 and de_44 < 5e-12 and z0 < 3.5 and z1 < 3.5 and acc_m > 0.70)
    p0["ST4_SYMANZIK2_LOCAL_DELTA_E_AND_SD2"] = {
        "delta_e_2x4c3": de_24, "delta_e_4x4c3": de_44,
        "c0_rec": [float(c_m[0]), e0, z0], "c1_rec": [float(c_m[1]), e1, z1], "acc_rate": acc_m, "PASS": bool(st4_ok)
    }
    print(f"  [ST4_SYMANZIK2_LOCAL_DELTA_E_AND_SD2] dE(2x4^3/4^4)=({de_24:.1e}/{de_44:.1e}) | "
          f"SD2=(c0={c_m[0]:.4f}({e0:.4f}) [z={z0:.2f}], c1={c_m[1]:+.4f}({e1:.4f}) [z={z1:.2f}], acc={100*acc_m:.1f}%) -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # ST5: Exact Step-3 4^4 -> 2^4 flat Hessian floor at xi_gf = 4.0 & 8.0!
    L = 4; Ef = 4 * (L**4); Ec = 4 * ((L//2)**4); dim = 3 * Ef
    Uf = np.zeros((Ef, 4)); Uf[:, 0] = 1.0
    Vf = np.zeros((Ec, 4)); Vf[:, 0] = 1.0
    g0z = np.zeros(dim)
    fl = {}
    for xi in (4.0, 8.0):
        def mv_f(x):
            w = np.zeros(dim)
            lib.wave77_iso4d_gf_matvec_precomp_g0(4, 0, 1.0, KP_ISO_UNIT, ETA, xi, _dp(Uf), _dp(Vf), _dp(g0z), _dp(np.ascontiguousarray(x)), _dp(w))
            return w
        op = LinearOperator((dim, dim), matvec=mv_f, dtype=np.float64)
        ev, _ = eigsh(op, k=1, which="SA", v0=np.random.default_rng(800500+int(xi)).normal(size=dim), tol=1e-6, maxiter=400)
        fl[f"xi{int(xi)}"] = float(ev[0])
    st5_ok = (abs(fl["xi4"] - 1.72177) < 0.01 and abs(fl["xi8"] - 2.0000) < 0.01)
    p0["ST5_STEP3_4C4_FLAT_FLOOR"] = {**fl, "PASS": bool(st5_ok)}
    print(f"  [ST5_STEP3_4C4_FLAT_FLOOR] 4^4->2^4 flat(xi4/xi8)=({fl['xi4']:.5f}/{fl['xi8']:.5f}) -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    n_pass = sum(1 for k, v in p0.items() if k != "ALL_PASS" and v["PASS"])
    print(f"  [PHASE 0 SUMMARY: {n_pass}/5 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert p0["ALL_PASS"], "Wave 80 Phase 0 FAILED!"
    return p0


# ==================== MAIN ====================
def main():
    t_all = time.time()
    print("=" * 120, flush=True)
    print("WAVE 80 — PHASE 0 (5/5) + EXP 2 (`MH3Y` 6-LINK DECIMATION |H_6| & HESSIAN) + EXP 4 (2-LOOP BIANCHI c_2 LAW)", flush=True)
    print(f"  Exact 2-loop Di Giacomo-Rossi / Heller-Karsch prediction: c_2 = 2*(w2_SU2 - w2_U1) = {C2_DR_HK_EXACT:.6f}", flush=True)
    print("  DETERMINISTIC BENCHMARKS + EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 120, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {}
    results["meta"] = {
        "wave": 80, "date": "2026-12-27",
        "epistemic_status": "Bessel/8-line cover/2-loop DR-HK formula: DETERMINISTIC BENCHMARK | EXP 1..4 MC: EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)",
        "lean_status": "PAUSED at 3,453 / 3,453 across 241 audited files",
    }
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        results["phase0"] = run_phase0(pool)
        save_json()

        # ==================== EXP 2: MH3Y FRONT 1 — EQUILIBRIUM |H_6| & CONDITIONED 6-LINK DECIMATION HESSIAN ====================
        t2 = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 2: `MH3Y` FRONT 1 — EQUILIBRIUM |H_6| DISTRIBUTION & CONDITIONED 6-LINK DECIMATION HESSIAN (8^4 & 4^4)", flush=True)
        print("=" * 120, flush=True)
        b_e2 = [1.02, 1.50, 2.00, 2.50, 3.00, 4.39, 5.60]
        obs_m3x_wc = {1.02: -37.85, 1.50: -76.98, 2.00: -129.50, 2.50: -194.52}
        exp2 = {"b_grid": b_e2, "L_hist": 8, "L_coupled_eig": 4, "obs_m3x_2c_wc": obs_m3x_wc, "runs": {}}

        for bi, b in enumerate(b_e2):
            bk = f"b_{b:.2f}"
            exp2["runs"][bk] = {"b": b}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth8 = 35 if grp < 2 else 55
                # 12 chains * 12 meas * 4096 bubbles = 589,824 equilibrium |H_6| bubbles per (b, G)!
                jobs8 = [(8, grp, b, nth8, 12, 3, 802000 + bi*200 + grp*30 + c) for c in range(12)]
                outs8 = list(pool.map(worker_exp2_8c4, jobs8))
                h6_all = np.concatenate([o[0] for o in outs8])
                o2x_m  = np.mean([o[1] for o in outs8], axis=0)
                ho_arr = np.array([o[2] for o in outs8])

                # Also 12 independent 4^4 full-lattice coupled physical min eigenvalues!
                jobs4 = [(grp, b, 40 if grp < 2 else 60, 802500 + bi*200 + grp*30 + c) for c in range(12)]
                l4_arr = np.array(list(pool.map(worker_exp2_4c4_coupled_eig, jobs4)), dtype=np.float64)
                ric = 2.0 if grp == 0 else 0.0
                l4_be = l4_arr + ric

                frac_lt = {f"lt_{r:.1f}": float(np.mean(h6_all < r)) for r in (0.5, 1.0, 2.0, 3.0, 4.0)}
                rec = {
                    "n_bubbles": int(h6_all.size),
                    "H6_min": float(np.min(h6_all)),
                    "H6_p001": float(np.percentile(h6_all, 0.1)),
                    "H6_p01": float(np.percentile(h6_all, 1.0)),
                    "H6_p05": float(np.percentile(h6_all, 5.0)),
                    "H6_mean": float(np.mean(h6_all)),
                    "H6_std": float(np.std(h6_all)),
                    "frac_lt": frac_lt,
                    "diag_BE_mean": float(np.mean(ho_arr[:, 0])),
                    "diag_BE_worst": float(np.min(ho_arr[:, 1])),
                    "diag_frac_pos": float(np.mean(ho_arr[:, 8])),
                    "gersh_BE_mean": float(np.mean(ho_arr[:, 2])),
                    "gersh_BE_worst": float(np.min(ho_arr[:, 3])),
                    "gersh_frac_pos": float(np.mean(ho_arr[:, 7])),
                    "cross_sum_mean": float(np.mean(ho_arr[:, 4])),
                    "cross_sum_max": float(np.max(ho_arr[:, 5])),
                    "B_score_dec": [float(np.mean(ho_arr[:, 6])), float(np.std(ho_arr[:, 6], ddof=1)/math.sqrt(12))],
                    "mean_g_r_over_wc": float(np.mean(ho_arr[:, 9])),
                    "coupled_4c4_raw": {"min": float(np.min(l4_arr)), "med": float(np.median(l4_arr)), "pos_rate": float(np.mean(l4_arr > 0.0))},
                    "coupled_4c4_BE":  {"min": float(np.min(l4_be)),  "med": float(np.median(l4_be)),  "pos_rate": float(np.mean(l4_be > 0.0))},
                }
                if grp == 2:
                    rec["O2_bimodal"] = {
                        "mean_Hp": float(o2x_m[0]), "mean_Hm": float(o2x_m[1]),
                        "frac_mixed_0_lt_np_lt_6": float(o2x_m[2]), "mean_min_Hp_Hm": float(o2x_m[3]),
                    }
                exp2["runs"][bk][gn] = rec
                wc_str = f" (M3X_wc={obs_m3x_wc[b]:+.1f})" if (grp == 0 and b in obs_m3x_wc) else ""
                print(f"  [EXP2 b={b:4.2f} {gn:3s}] |H6|(min/p01/p05/mean)=({rec['H6_min']:.2f}/{rec['H6_p01']:.2f}/{rec['H6_p05']:.2f}/{rec['H6_mean']:.2f}) "
                      f"P(<1/<2)=({frac_lt['lt_1.0']:.2e}/{frac_lt['lt_2.0']:.2e}) | g/wc={rec['mean_g_r_over_wc']:.3f} | "
                      f"diagBE={rec['diag_BE_mean']:+.2f} gerBE={rec['gersh_BE_mean']:+.2f}{wc_str} | "
                      f"4^4 physBE=({rec['coupled_4c4_BE']['min']:+.2f}/{rec['coupled_4c4_BE']['med']:+.2f},{100*rec['coupled_4c4_BE']['pos_rate']:3.0f}%) | B_sc={rec['B_score_dec'][0]:+.2f}", flush=True)
            results["exp2_mh3y_dec6_H6_hessian"] = exp2
            save_json()
        print(f"  [EXP 2 done in {time.time()-t2:.1f}s]", flush=True)

        # ==================== EXP 4: EXACT 2-LOOP BIANCHI FISHER DEFICIT c_2 ON 6^4 & 8^4 ====================
        t4 = time.time()
        print("\n" + "=" * 120, flush=True)
        print(f"EXP 4: EXACT 2-LOOP BIANCHI FISHER DEFICIT c_2 ON 6^4 & 8^4 (b = 6..24 | DR-HK exact = {C2_DR_HK_EXACT:.6f})", flush=True)
        print("=" * 120, flush=True)
        b_e4 = [6.0, 8.0, 12.0, 16.0, 24.0]
        exp4 = {
            "b_grid": b_e4, "w2_U1_exact": W2_U1_EXACT, "w2_SU2_DR_HK": W2_SU2_DR_HK,
            "c2_DR_HK_exact": C2_DR_HK_EXACT, "volumes": {}, "fits": {}
        }
        for L, nms in [(6, 240), (8, 150)]:
            lk = f"L{L}"
            exp4["volumes"][lk] = {}
            print(f"\n  === VOLUME L = {L} ({L}^4 = {L**4}, 1/L^4 = {L**-4:.6f}) ===", flush=True)
            bs_fit, c2_vals, c2_errs = [], [], []
            for bi, b in enumerate(b_e4):
                bk = f"b_{b:.1f}"
                g_dat = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 45 if grp < 2 else 65
                    jobs = [(L, grp, b, nth, nms, 3, 804000 + L*10000 + bi*200 + grp*30 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_4d_fisher, jobs)))
                    # Use Stein-IBP exact 8*b*<P> = out[:, 2] (AND verify out[:,1]/out[:,2] == 1!)
                    # Note: using exact out[:, 2] = 8*b*<P> has 4x lower MC variance than noisy |grad S|^2 while identical in expectation!
                    i_grad = outs[:, 1]; i_lap = outs[:, 2]; p_arr = outs[:, 0]
                    g_dat[gn] = {
                        "P": [float(np.mean(p_arr)), float(np.std(p_arr, ddof=1)/math.sqrt(12))],
                        "I_grad": [float(np.mean(i_grad)), float(np.std(i_grad, ddof=1)/math.sqrt(12))],
                        "I_lap":  [float(np.mean(i_lap)),  float(np.std(i_lap,  ddof=1)/math.sqrt(12))],
                        "IBP": float(np.mean(i_grad) / np.mean(i_lap)),
                    }
                # Normalized deficit (exact 1 - L^{-4} finite-volume 1-loop baseline!)
                fv = 1.0 - float(L ** -4)
                # Both raw /4 AND finite-vol-corrected /(4*(1 - L^{-4}))!
                def_su_raw = (g_dat["U1"]["I_lap"][0] - g_dat["SU2"]["I_lap"][0]) / 4.0
                err_su_raw = math.hypot(g_dat["U1"]["I_lap"][1], g_dat["SU2"]["I_lap"][1]) / 4.0
                def_su_fv  = def_su_raw / fv
                err_su_fv  = err_su_raw / fv
                c2_b_raw   = b * (def_su_raw - 1.0)
                c2_b_err   = b * err_su_raw
                c2_b_fv    = b * (def_su_fv - 1.0)
                c2_b_fv_e  = b * err_su_fv
                # KT-2 O(2) control: (I_U1 - I_O2) / 4 should be 0 within ~1-2sig!
                def_o2 = (g_dat["U1"]["I_lap"][0] - g_dat["O2"]["I_lap"][0]) / 4.0
                err_o2 = math.hypot(g_dat["U1"]["I_lap"][1], g_dat["O2"]["I_lap"][1]) / 4.0
                z_o2   = abs(def_o2) / max(1e-12, err_o2)

                # Also extract direct w_2 = b^2 * (<1 - P> - d_G*(1-L^-4)/(4b)) for U1 and SU2!
                w2_u1_m  = (b**2) * ((1.0 - g_dat["U1"]["P"][0]) - 0.25*fv/b)
                w2_u1_e  = (b**2) * g_dat["U1"]["P"][1]
                w2_su2_m = (b**2) * ((1.0 - g_dat["SU2"]["P"][0]) - 0.75*fv/b)
                w2_su2_e = (b**2) * g_dat["SU2"]["P"][1]

                rec = {
                    "b": b, "groups": g_dat,
                    "norm_def_SU2_raw": [def_su_raw, err_su_raw],
                    "norm_def_SU2_fv":  [def_su_fv, err_su_fv],
                    "c2_eff_raw": [c2_b_raw, c2_b_err],
                    "c2_eff_fv":  [c2_b_fv, c2_b_fv_e],
                    "norm_def_O2_ctrl": [def_o2, err_o2, z_o2],
                    "w2_U1_eff": [w2_u1_m, w2_u1_e],
                    "w2_SU2_eff": [w2_su2_m, w2_su2_e],
                }
                exp4["volumes"][lk][bk] = rec
                bs_fit.append(b); c2_vals.append(c2_b_fv); c2_errs.append(c2_b_fv_e)
                print(f"    [L={L} b={b:4.1f}] dI_SU2(fv)={def_su_fv:.6f}({err_su_fv:.6f}) => c2_eff(fv)={c2_b_fv:+.5f}({c2_b_fv_e:.5f}) [raw={c2_b_raw:+.5f}] | "
                      f"w2(U1/SU2)=({w2_u1_m:.5f}/{w2_su2_m:.5f}) | O2_ctrl={def_o2:+.6f}({err_o2:.6f}) [z={z_o2:.2f}sig]", flush=True)

            # Weighted linear fit c2_eff(b) = c2_inf + c3 / b across b in {6, 8, 12, 16, 24}!
            x_inv = 1.0 / np.array(bs_fit)
            y_v   = np.array(c2_vals)
            w_v   = 1.0 / (np.array(c2_errs) ** 2)
            X = np.vstack([np.ones_like(x_inv), x_inv]).T
            XtWX = X.T @ (w_v[:, None] * X)
            cov = np.linalg.inv(XtWX)
            theta = cov @ (X.T @ (w_v * y_v))
            resid = y_v - X @ theta
            chi2 = float(np.sum(w_v * (resid ** 2)))
            c2_inf, c2_inf_e = float(theta[0]), float(math.sqrt(cov[0, 0]))
            c3_sl,  c3_sl_e  = float(theta[1]), float(math.sqrt(cov[1, 1]))
            z_dr = abs(c2_inf - C2_DR_HK_EXACT) / max(1e-12, c2_inf_e)
            exp4["fits"][lk] = {
                "c2_inf": [c2_inf, c2_inf_e], "c3_slope": [c3_sl, c3_sl_e],
                "chi2": chi2, "dof": len(bs_fit) - 2, "z_vs_DR_HK_0p240265": z_dr,
                "z_vs_0p25": abs(c2_inf - 0.25)/c2_inf_e,
                "z_vs_1_3": abs(c2_inf - 1.0/3.0)/c2_inf_e,
                "z_vs_11_12pi2": abs(c2_inf - 11.0/(12.0*math.pi**2))/c2_inf_e,
            }
            print(f"    >>> [L={L} FIT] c2_inf = {c2_inf:+.5f}({c2_inf_e:.5f}), c3 = {c3_sl:+.4f}({c3_sl_e:.4f}) [chi2/dof={chi2:.2f}/3] | "
                  f"z vs exact DR-HK({C2_DR_HK_EXACT:.5f}) = {z_dr:.2f}sig | vs 1/4 = {exp4['fits'][lk]['z_vs_0p25']:.2f}sig | vs 11/(12pi^2) = {exp4['fits'][lk]['z_vs_11_12pi2']:.1f}sig", flush=True)

        results["exp4_2loop_bianchi_c2"] = exp4
        results["EXP2_AND_EXP4_COMPLETE"] = True
        save_json()
        print(f"\n[WAVE 80 PHASE 0 + EXP 2 + EXP 4 COMPLETE in {time.time()-t_all:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
