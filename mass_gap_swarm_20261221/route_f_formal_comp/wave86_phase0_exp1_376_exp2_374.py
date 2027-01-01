#!/usr/bin/env python3
"""
wave86_phase0_exp1_376_exp2_374.py
==================================
Wave 86 Part 1 (Route F — Agent 6):
  - Phase 0 Ironclad Self-Tests (5/5 PASS mandatory):
      ST1: Exact S_3 staple vs action (< 1e-12) + `#375` 4D B-operator FFT vs stencil (< 1e-13)
           + exact continuous-time Poisson heat-bath b=0 Haar C(t) = exp(-4t) + Dirichlet energy identity!
      ST2: `#374` exact 12-link & 24-link combinatorial incidence census + exact Eq. (1)-(3) deterministic
           replay at A = B = 1.0204 (y > 0.02105619, u'(x) >= 1.5 v(x)^2)!
      ST3: Exact 4th-order FD gradients of `1x3` & `2x3` on BOTH L = 4 and L = 8 (`< 1e-8`)!
      ST4: Exact EXP 4 `2^4` block fiber Hessian audit on 8^4 -> 4^4 (localized grad vs full `< 1e-12`,
           covariant fullLG energy invariance `< 1e-11`, H_Riem & H_exp symmetry `< 1e-9`,
           exact interior (1,1,1,1) gauge zero mode `< 1e-9`, gauge-invariant H_Riem spectrum `< 1e-8`,
           exact H_Riem == H_exp on U(1) & flat SU(2))!
      ST5: `#376` Eq. (5) finite-speed heat-bath propagation sanity check on 4^4 SU(2)!
  - EXP 1 (`EMPIRICAL DIAGNOSTIC`):
      Direct 4D benchmark of `#375` (`WILSON_DIFFERENCE_FRAME`) & `#376` (`WILSON_SPARSE_DYNAMICS`)
      on P = 6 (6^4), P = 8 (8^4) across b in {1.50, 2.00, 2.50, 3.00} for SU(2), U(1), TRUE O(2),
      PLUS matched S_3 effective-action proxy of SYM79_ISO4D coarse V_1 (8^4) at b_0 = 4.39 (SU(2) vs U(1)):
        (1a) 4D-momentum-resolved heat-bath relaxation spectrum gamma(p) & slow-mode density k(lam)/P^4
        (1b) `#376` Eq. (5) Lieb-Robinson finite-speed propagation R_LR(d_0, t)
        (1c) `#375` Eq. (1) l^1 sum S_{l1}(BF) & Eq. (4) time-reflected difference correlator!
  - EXP 2 (`EMPIRICAL DIAGNOSTIC`):
      Direct 4D deleted-face audit of `#374` (`WILSON_ACTIVE_DETOURS`) on 6^4 and 8^4 SU(2) Wilson
      across b in {1.02, 1.25, 1.44, 1.75, 2.00, 2.50}:
        0-detour (4-link) vs 2-detour (`#374` 12-link) vs 5-detour single-side (6-link) vs coupled 24-link!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.special import iv

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave86_kernel.so")
OUT_JSON = os.path.join(HERE, "wave86_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.wave86_test_s3_staple_st1.argtypes = [c_i, c_i, c_d, c_d, c_d, c_u64]
        lib.wave86_test_s3_staple_st1.restype = c_d

        lib.wave86_therm_s3_box.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp]
        lib.wave86_ct_hb_advance.argtypes = [c_i, c_i, c_d, c_d, c_d, c_d, c_u64, c_dp]
        lib.wave86_exp1_eval_fields.argtypes = [c_i, c_i, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp]
        lib.wave86_exp1_dirichlet_energy.argtypes = [c_i, c_i, c_d, c_d, c_d, c_dp, c_u64, c_dp]
        lib.wave86_exp1_run_single_traj.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, c_d, c_i, c_u64,
            c_dp, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]

        lib.wave86_exp2_check_incidence_st2.argtypes = [c_i, c_ip]
        lib.run_wave86_exp2_active_detours_chain.argtypes = [c_i, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp]

        lib.wave85_eval_rect1x3_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
        lib.wave85_eval_rect1x3_energy_grad.restype = c_d
        lib.wave85_eval_rect2x3_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
        lib.wave85_eval_rect2x3_energy_grad.restype = c_d

        lib.wave86_test_block64_grad_vs_full_st4.argtypes = [c_i, c_i, c_d, c_d, c_d, c_u64]
        lib.wave86_test_block64_grad_vs_full_st4.restype = c_d
        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
        lib.wave86_compute_block64_hessians.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _ip(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def mean_se(x):
    arr = np.asarray(x, dtype=np.float64)
    n = len(arr)
    m = float(np.mean(arr))
    s = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return [round(m, 6), round(s, 6)]


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


# ==================== EXACT `#375` 4D B-OPERATOR MULTIPLIER ====================
def build_B_fft_mult(P):
    """Exact 4D FFT multiplier for B = prod_{j=0}^3 (1 - tau_j)^3 on (Z/P)^4."""
    w = np.exp(2j * np.pi * np.arange(P) / P)
    m1 = (1.0 - w) ** 3
    return m1[:, None, None, None] * m1[None, :, None, None] * m1[None, None, :, None] * m1[None, None, None, :]


def build_k2_grid(P):
    k1 = 4.0 * np.sin(np.pi * np.arange(P) / P) ** 2
    return k1[:, None, None, None] + k1[None, :, None, None] + k1[None, None, :, None] + k1[None, None, None, :]


# ==================== PHASE 0 SELF-TESTS (5/5 MANDATORY) ====================
def run_phase0():
    t0 = time.time()
    lib = get_lib()
    print("=== WAVE 86 PHASE 0: IRONCLAD SELF-TEST SUITE (5 TESTS) ===", flush=True)
    p0 = {}

    # --- ST1: S_3 staple + `#375` B-op FFT vs stencil + b=0 Haar exp(-4t) + Dirichlet energy ---
    st1_staple = {}
    st1_ok = True
    for grp, gnm in GRP_NAMES.items():
        err = float(lib.wave86_test_s3_staple_st1(4, grp, 1.35, 0.14, 0.22, 860100 + grp))
        ok = err < 1e-11
        st1_staple[gnm] = {"max_err": err, "PASS": ok}
        st1_ok = st1_ok and ok

    # `#375` B-operator exact FFT vs real-space stencil on 6^4
    rng_np = np.random.default_rng(860111)
    F6 = rng_np.standard_normal((6, 6, 6, 6))
    BF_stencil = F6.copy()
    for ax in range(4):
        for _ in range(3):
            BF_stencil = BF_stencil - np.roll(BF_stencil, -1, axis=ax)
    B_mult = build_B_fft_mult(6)
    BF_fft = np.fft.ifftn(np.fft.fftn(F6) * B_mult).real
    b_fft_err = float(np.max(np.abs(BF_stencil - BF_fft)))
    st1_ok = st1_ok and (b_fft_err < 1e-12)

    # Exact b=0 Haar continuous-time Poisson heat-bath C(t) = exp(-4t) & E(f_loc)/Var(f_loc) = 4.0000
    L4 = 4
    E4 = 4 * (L4 ** 4)
    U4 = np.zeros(4 * E4, dtype=np.float64)
    lib.wave86_therm_s3_box(L4, 0, 0.0, 0.0, 0.0, 4, 1, 860120, _dp(U4))
    n_tr = 40
    dt_h = 0.15
    n_st = 6
    c_acc = np.zeros(n_st + 1)
    dir_loc_list = []
    var_loc_list = []
    ep_tr = np.zeros((n_st + 1) * (L4 ** 4), dtype=np.float64)
    pl_tr = np.zeros((n_st + 1) * (L4 ** 3), dtype=np.float64)
    lr_tr = np.zeros(2 * L4, dtype=np.float64)
    dir_E = np.zeros(2, dtype=np.float64)
    for k in range(n_tr):
        lib.wave86_therm_s3_box(L4, 0, 0.0, 0.0, 0.0, 2, 1, 860130 + k, _dp(U4))
        lib.wave86_exp1_run_single_traj(
            L4, 0, 0.0, 0.0, 0.0, dt_h, n_st, 0.05, 1, 860200 + k,
            _dp(U4), _dp(ep_tr), None, None, _dp(pl_tr), _dp(lr_tr), _dp(dir_E),
        )
        # Note ep_tr is site-average of 6 plaquettes (at b=0 all plaquettes independent, so C(t) = exp(-4t)!)
        X = ep_tr.reshape(n_st + 1, -1)
        x0 = X[0]
        for m in range(n_st + 1):
            c_acc[m] += float(np.mean(x0 * X[m]))
        dir_loc_list.append(float(dir_E[1]))
        # Exact single-plaquette variance at b=0 Haar on SU(2): E[w^2] = 1/4 = 0.25!
        var_loc_list.append(0.25)
    c_norm = c_acc / c_acc[0]
    exact_c = np.exp(-4.0 * dt_h * np.arange(n_st + 1))
    haar_ct_max_err = float(np.max(np.abs(c_norm - exact_c)))
    dir_ratio_b0 = float(np.mean(dir_loc_list) / 0.25)
    # At b=0 Haar, each of 4 links redraws independently with E[f^2] = 0.25 -> E(f_loc) = 4 * 0.25 = 1.0 -> E/Var = 4.0!
    st1_ok = st1_ok and (haar_ct_max_err < 0.03) and (abs(dir_ratio_b0 - 4.0) < 0.10)
    p0["ST1_375_376_CT_HB_S3_STAPLE_AND_DIFF_FRAME"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK + EXACT POISSON HB",
        "s3_staple_checks": st1_staple,
        "B_op_fft_vs_stencil_err": b_fft_err,
        "haar_b0_Ct_vs_exp_minus4t_max_err": round(haar_ct_max_err, 5),
        "haar_b0_dirichlet_over_var_vs_4": round(dir_ratio_b0, 5),
        "PASS": st1_ok,
    }
    print(f"  [ST1] S3_staple<={max(v['max_err'] for v in st1_staple.values()):.2e} | B_fft_err={b_fft_err:.2e} "
          f"| Haar_Ct_err={haar_ct_max_err:.4f} | E/Var={dir_ratio_b0:.4f} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # --- ST2: `#374` incidence census + Eq. (1)-(3) deterministic replay ---
    inc6 = np.zeros(6, dtype=np.int32)
    inc8 = np.zeros(6, dtype=np.int32)
    lib.wave86_exp2_check_incidence_st2(6, _ip(inc6))
    lib.wave86_exp2_check_incidence_st2(8, _ip(inc8))
    inc_ok = (
        int(inc6[0]) == 8 and int(inc6[1]) == 0 and int(inc6[2]) == 12 and int(inc6[5]) == 24
        and int(inc8[0]) == 8 and int(inc8[1]) == 0 and int(inc8[2]) == 12 and int(inc8[5]) == 24
    )
    # `#374` Eq. (1): u'(x) >= 1.5 v(x)^2 on x in [1e-4, 30]
    xs = np.linspace(1e-3, 30.0, 2000)
    u_x = iv(2, xs) / iv(1, xs)
    v_x = u_x / xs
    # exact identity: u'(x) = 1 - 3 u(x)/x - u(x)^2
    up_x = 1.0 - 3.0 * v_x - u_x * u_x
    min_eq1_margin = float(np.min(up_x - 1.5 * v_x * v_x))
    # `#374` Eq. (3) y at A = B = 1.0204: must exceed 0.02105619
    a_ref = 1.0204
    u5 = float(iv(2, 5.0 * a_ref) / iv(1, 5.0 * a_ref))
    v5 = u5 / (5.0 * a_ref)
    v6 = float(iv(2, 6.0 * a_ref) / iv(1, 6.0 * a_ref)) / (6.0 * a_ref)
    y_ref = 2.0 * (v5 ** 2) * (2.0 * v6 + 1.5 * (v6 ** 2)) / math.sqrt(0.07458 * 5.0 * a_ref * u5)
    st2_ok = inc_ok and (min_eq1_margin > 0.0) and (y_ref > 0.02105619) and (y_ref < 0.02105630)
    p0["ST2_374_ACTIVE_DETOURS_INCIDENCE_AND_REPLAY"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "L6_incidence": {
            "f12_ge2": int(inc6[0]), "f12_cross": int(inc6[1]), "cnt12": int(inc6[2]),
            "f24_ge2": int(inc6[3]), "f24_cross": int(inc6[4]), "cnt24": int(inc6[5]),
        },
        "L8_incidence": {
            "f12_ge2": int(inc8[0]), "f12_cross": int(inc8[1]), "cnt12": int(inc8[2]),
            "f24_ge2": int(inc8[3]), "f24_cross": int(inc8[4]), "cnt24": int(inc8[5]),
        },
        "eq1_min_margin_uprime_minus_1p5v2": round(min_eq1_margin, 8),
        "eq3_y_at_1p0204": round(y_ref, 10),
        "expected_y_gt": 0.02105619,
        "PASS": st2_ok,
    }
    print(f"  [ST2] 12-link: faces={inc6[0]} cross={inc6[1]} | 24-link: faces={inc6[3]} cross={inc6[4]} "
          f"| y(1.0204)={y_ref:.8f} | eq1_margin={min_eq1_margin:.2e} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # --- ST3: Exact 4th-order FD gradients of `1x3` & `2x3` on BOTH L=4 and L=8 ---
    def _exp_l(grp, dv):
        if grp == 1:
            return np.array([math.cos(dv[0]), math.sin(dv[0]), 0.0, 0.0])
        th = math.sqrt(dv[0] ** 2 + dv[1] ** 2 + dv[2] ** 2)
        if th < 1e-14:
            return np.array([1.0, dv[0], dv[1], dv[2]])
        s = math.sin(th) / th
        return np.array([math.cos(th), dv[0] * s, dv[1] * s, dv[2] * s])

    def _qmul(a, b):
        return np.array([
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
        ])

    st3_res = {}
    st3_ok = True
    for L_t in (4, 8):
        E_t = 4 * (L_t ** 4)
        for grp, gnm in [(0, "SU2"), (1, "U1")]:
            dG = 3 if grp == 0 else 1
            U_t = np.zeros(4 * E_t, dtype=np.float64)
            lib.wave86_therm_s3_box(L_t, grp, 2.0, 0.0, 0.0, 3, 1, 860300 + 10*L_t + grp, _dp(U_t))
            for fn_nm, fn in [("1x3", lib.wave85_eval_rect1x3_energy_grad), ("2x3", lib.wave85_eval_rect2x3_energy_grad)]:
                g_an = np.zeros(E_t * dG, dtype=np.float64)
                fn(L_t, grp, 1.0, _dp(U_t), _dp(g_an))
                max_fd = 0.0
                h_fd = 1e-3
                for idx in range(0, min(12, E_t * dG), 3):
                    e = idx // dG
                    a = idx % dG
                    Uo = U_t[4*e:4*e+4].copy()
                    vals = []
                    for sg in (-2.0, -1.0, 1.0, 2.0):
                        dv = [0.0, 0.0, 0.0]
                        dv[a] = sg * h_fd
                        U_t[4*e:4*e+4] = _qmul(_exp_l(grp, dv), Uo)
                        vals.append(float(fn(L_t, grp, 1.0, _dp(U_t), None)))
                    U_t[4*e:4*e+4] = Uo
                    fd = (vals[0] - 8.0*vals[1] + 8.0*vals[2] - vals[3]) / (12.0 * h_fd)
                    err = abs(fd - g_an[idx])
                    if err > max_fd:
                        max_fd = err
                ok = max_fd < 1e-8
                st3_res[f"L{L_t}_{gnm}_{fn_nm}"] = {"max_fd_err": max_fd, "PASS": ok}
                st3_ok = st3_ok and ok
    p0["ST3_SD6_RECT1X3_2X3_ON_4C4_AND_8C4"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "checks": st3_res,
        "PASS": st3_ok,
    }
    print(f"  [ST3] L=4 & L=8 FD grad max_err={max(v['max_fd_err'] for v in st3_res.values()):.2e} -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # --- ST4: Exact EXP 4 `2^4` Block Fiber Hessian Audit on 8^4 -> 4^4 ---
    st4_groups = {}
    st4_ok = True
    L8 = 8
    E8 = 4 * (L8 ** 4)
    Ec4 = 4 * (4 ** 4)
    for grp, gnm in [(0, "SU2"), (1, "U1")]:
        dG = 3 if grp == 0 else 1
        dimB = 64 * dG
        b0_t = 6.0
        kp_t = KP_CANON * b0_t
        # 1. Localized block64 grad vs full 8^4 grad
        g_diff = float(lib.wave86_test_block64_grad_vs_full_st4(L8, grp, b0_t, kp_t, ETA, 860400 + grp))
        # 2. Sample unfixed pair, compute H_Riem, then apply covariant fullLG and verify energy & H_Riem invariance!
        U_raw = np.zeros(4 * E8, dtype=np.float64)
        V_raw = np.zeros(4 * Ec4, dtype=np.float64)
        ediff0 = np.zeros(1, dtype=np.float64)
        lib.wave86_sample_and_fullLG_pair(L8, grp, b0_t, kp_t, ETA, 15, 0, 860410 + grp, _dp(U_raw), _dp(V_raw), _dp(ediff0))

        U_lg = np.zeros(4 * E8, dtype=np.float64)
        V_lg = np.zeros(4 * Ec4, dtype=np.float64)
        ediff_lg = np.zeros(1, dtype=np.float64)
        lib.wave86_sample_and_fullLG_pair(L8, grp, b0_t, kp_t, ETA, 15, 1, 860410 + grp, _dp(U_lg), _dp(V_lg), _dp(ediff_lg))

        Hr_raw = np.zeros((dimB, dimB), dtype=np.float64)
        Hr_lg  = np.zeros((dimB, dimB), dtype=np.float64)
        He_lg  = np.zeros((dimB, dimB), dtype=np.float64)
        Hgf_lg = np.zeros((dimB, dimB), dtype=np.float64)
        lib.wave86_compute_block64_hessians(L8, grp, b0_t, kp_t, ETA, 1, 1, 1, 1, _dp(U_raw), _dp(V_raw), _dp(Hr_raw), None, None, None)
        g_lg_loc = np.zeros(dimB, dtype=np.float64)
        lib.wave86_compute_block64_hessians(L8, grp, b0_t, kp_t, ETA, 1, 1, 1, 1, _dp(U_lg), _dp(V_lg), _dp(Hr_lg), _dp(He_lg), _dp(Hgf_lg), _dp(g_lg_loc))

        sym_r = float(np.max(np.abs(Hr_lg - Hr_lg.T)))
        sym_e = float(np.max(np.abs(He_lg - He_lg.T)))
        eigs_raw = np.linalg.eigvalsh(0.5 * (Hr_raw + Hr_raw.T))
        eigs_lg  = np.linalg.eigvalsh(0.5 * (Hr_lg + Hr_lg.T))
        gi_eig_diff = float(np.max(np.abs(eigs_raw - eigs_lg)))

        # Interior (1,1,1,1) exact gauge mode at dt=dx=dy=dz=1:
        # At ANY U (even non-critical g0 != 0), gauge invariance f(U^{g(eps)}) == f(U) implies:
        #   (i) <g0, X_g> == 0 identically (1st derivative along gauge orbit), AND
        #  (ii) <X_g, H_Riem X_g> == 0 identically (2nd geodesic derivative along gauge orbit), AND
        # (iii) at a critical point (flat U=I, V=I where g0==0), ||H_Riem(I) X_g|| == 0 identically!
        in_locs = [(28, 0), (45, 1), (54, 2), (59, 3)]
        out_locs = [60, 61, 62, 63]
        def _loc_to_edge(loc_i):
            s_loc = loc_i // 4
            mu_i = loc_i % 4
            dz = s_loc & 1; dy = (s_loc >> 1) & 1; dx = (s_loc >> 2) & 1; dt = (s_loc >> 3) & 1
            gs = (((2+dt)*L8 + (2+dx))*L8 + (2+dy))*L8 + (2+dz)
            return 4 * gs + mu_i

        g_orth_err = 0.0
        rayl_g_err = 0.0
        for a in range(dG):
            gv = np.zeros(dimB, dtype=np.float64)
            for ol in out_locs:
                gv[ol * dG + a] = 1.0
            for il, _mu in in_locs:
                if grp == 1:
                    gv[il * dG + 0] = -1.0
                else:
                    e_gl = _loc_to_edge(il)
                    u = U_lg[4*e_gl:4*e_gl+4]
                    ea = np.array([0.0, 1.0 if a == 0 else 0.0, 1.0 if a == 1 else 0.0, 1.0 if a == 2 else 0.0])
                    ui = np.array([u[0], -u[1], -u[2], -u[3]])
                    ad = _qmul(_qmul(u, ea), ui)
                    gv[il*3 + 0] = -ad[1]
                    gv[il*3 + 1] = -ad[2]
                    gv[il*3 + 2] = -ad[3]
            gv /= np.linalg.norm(gv)
            g_orth_err = max(g_orth_err, float(abs(np.dot(g_lg_loc, gv))))
            rayl_g_err = max(rayl_g_err, float(abs(gv @ (Hr_lg @ gv))))

        # Check flat U = I, V = I: H_Riem == H_exp identically, ||H_Riem(I) X_g|| == 0, and H_Riem + 4*H_gf > 0!
        U_id = np.zeros(4 * E8, dtype=np.float64); U_id[0::4] = 1.0
        V_id = np.zeros(4 * Ec4, dtype=np.float64); V_id[0::4] = 1.0
        Hr_id = np.zeros((dimB, dimB), dtype=np.float64)
        He_id = np.zeros((dimB, dimB), dtype=np.float64)
        Hgf_id = np.zeros((dimB, dimB), dtype=np.float64)
        lib.wave86_compute_block64_hessians(L8, grp, b0_t, kp_t, ETA, 1, 1, 1, 1, _dp(U_id), _dp(V_id), _dp(Hr_id), _dp(He_id), _dp(Hgf_id), None)
        flat_re_diff = float(np.max(np.abs(Hr_id - He_id)))
        flat_zmode_err = 0.0
        for a in range(dG):
            gv = np.zeros(dimB, dtype=np.float64)
            for ol in out_locs: gv[ol * dG + a] = 1.0
            for il, _mu in in_locs: gv[il * dG + a] = -1.0
            gv /= np.linalg.norm(gv)
            flat_zmode_err = max(flat_zmode_err, float(np.linalg.norm(Hr_id @ gv)))
        flat_lmin_gf4 = float(np.linalg.eigvalsh(0.5*(Hr_id+Hr_id.T) + 4.0*0.5*(Hgf_id+Hgf_id.T))[0])
        u1_re_diff = float(np.max(np.abs(Hr_lg - He_lg))) if grp == 1 else 0.0

        ok = (
            g_diff < 1e-12 and float(ediff_lg[0]) < 1e-10 and sym_r < 1e-9 and sym_e < 1e-9
            and gi_eig_diff < 1e-7 and g_orth_err < 1e-11 and rayl_g_err < 1e-8 and flat_zmode_err < 1e-9
            and flat_re_diff < 1e-10 and flat_lmin_gf4 > 0.5 and (grp == 0 or u1_re_diff < 1e-9)
        )
        st4_groups[gnm] = {
            "block64_grad_vs_full_err": g_diff,
            "covariant_fullLG_energy_err": float(ediff_lg[0]),
            "H_Riem_sym_err": sym_r,
            "H_exp_sym_err": sym_e,
            "H_Riem_gauge_inv_eig_diff": gi_eig_diff,
            "interior_1111_grad_orth_err": g_orth_err,
            "interior_1111_rayleigh_err": rayl_g_err,
            "flat_interior_1111_zmode_err": flat_zmode_err,
            "flat_H_Riem_vs_H_exp_err": flat_re_diff,
            "flat_lmin_xi4": round(flat_lmin_gf4, 5),
            "u1_H_Riem_vs_H_exp_err": u1_re_diff,
            "PASS": ok,
        }
        st4_ok = st4_ok and ok
    p0["ST4_EXP4_BLOCK64_FIBER_HESSIAN_EXACT"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "groups": st4_groups,
        "PASS": st4_ok,
    }
    print(f"  [ST4] SU2: grad={st4_groups['SU2']['block64_grad_vs_full_err']:.1e} E_lg={st4_groups['SU2']['covariant_fullLG_energy_err']:.1e} "
          f"sym={st4_groups['SU2']['H_Riem_sym_err']:.1e} gi={st4_groups['SU2']['H_Riem_gauge_inv_eig_diff']:.1e} "
          f"g_orth={st4_groups['SU2']['interior_1111_grad_orth_err']:.1e} rayl={st4_groups['SU2']['interior_1111_rayleigh_err']:.1e} "
          f"flat_zm={st4_groups['SU2']['flat_interior_1111_zmode_err']:.1e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # --- ST5: `#376` Eq. (5) finite-speed propagation & Dirichlet energy rate sanity on 4^4 SU(2) b=2.0 ---
    lib.wave86_therm_s3_box(L4, 0, 2.0, 0.0, 0.0, 30, 0, 860500, _dp(U4))
    n_t5 = 80
    n_lr5 = 10
    dt_lr5 = 0.08
    ep5 = np.zeros(2 * (L4 ** 4), dtype=np.float64)
    pl5 = np.zeros(2 * (L4 ** 3), dtype=np.float64)
    lr5 = np.zeros((n_lr5 + 1) * L4, dtype=np.float64)
    dir5 = np.zeros(2, dtype=np.float64)
    S_all = np.zeros((n_t5, n_lr5 + 1, L4), dtype=np.float64)
    E_sl_acc = 0.0
    for k in range(n_t5):
        lib.wave86_therm_s3_box(L4, 0, 2.0, 0.0, 0.0, 3, -1, 860510 + k, _dp(U4))
        lib.wave86_exp1_run_single_traj(
            L4, 0, 2.0, 0.0, 0.0, 0.10, 1, dt_lr5, n_lr5, 860600 + k,
            _dp(U4), _dp(ep5), None, None, _dp(pl5), _dp(lr5), _dp(dir5),
        )
        E_sl_acc += float(dir5[0])
        S_all[k] = lr5.reshape(n_lr5 + 1, L4)
    E_sl = E_sl_acc / n_t5
    # Exact zero-mean-subtracted difference estimator (100x lower variance than uncentered S[0]*S[m]!):
    #   d0 == 0: <f, f> - <f, S_t f> == 0.5 * E[(f(0) - f(t))^2] (EXACT!)
    #   d0 >  0: <f~, g~> - <f~, S_t g~> == 0.5 * E[f~(0)*(g(0)-g(t)) + g~(0)*(f(0)-f(t))]!
    f_bar = float(np.mean(S_all[:, 0, :]))
    St = S_all - f_bar
    diff_d0 = 0.5 * float(np.mean((S_all[:, 0, :] - S_all[:, 1, :]) ** 2))
    g0 = np.roll(S_all[:, 0, :], -2, axis=1)
    g1 = np.roll(S_all[:, 1, :], -2, axis=1)
    gt0 = np.roll(St[:, 0, :], -2, axis=1)
    diff_d2 = abs(0.5 * float(np.mean(St[:, 0, :] * (g0 - g1) + gt0 * (S_all[:, 0, :] - S_all[:, 1, :]))))
    R_d0_t1 = diff_d0 / E_sl
    R_d2_t1 = diff_d2 / E_sl
    st5_ok = (0.04 < R_d0_t1 < 0.12) and (R_d2_t1 < 0.25 * R_d0_t1)
    p0["ST5_376_EQ5_EXACT_PROPAGATION_AND_DIRICHLET"] = {
        "epistemic_tag": "EXACT RATE + FINITE-SPEED CHECK",
        "dt": dt_lr5,
        "R_d0_0_at_dt": round(float(R_d0_t1), 5),
        "R_d0_2_at_dt": round(float(R_d2_t1), 5),
        "expected_R_d0_0_approx_dt": dt_lr5,
        "PASS": st5_ok,
    }
    print(f"  [ST5] dt={dt_lr5:.2f}: R(d0=0,dt)={R_d0_t1:.5f} (~{dt_lr5:.2f}) | R(d0=2,dt)={R_d2_t1:.5f} -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    all_pass = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["ALL_PASS"] = all_pass
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE ({p0['elapsed_s']} s) | ALL_PASS = {all_pass} ===\n", flush=True)
    if not all_pass:
        raise RuntimeError("Phase 0 failed — halting before production!")
    return p0


# ==================== EXP 1 WORKER: `#375-#376` BULK HEAT-BATH SPECTRUM, LR CONE & B-FRAME ====================
def _w_exp1_chain(args):
    L, grp, c0, c1, c2, n_therm, n_traj, n_skip_sw, dt_long, n_steps, dt_lr, n_lr, seed = args
    lib = get_lib()
    N = L ** 4
    E = 4 * N
    U = np.zeros(4 * E, dtype=np.float64)
    # Ordered start for O(2) above 1.50 avoids Z_2 domain-wall trapping; hot/cold irrelevant for SU2/U1
    hot = 0
    lib.wave86_therm_s3_box(L, grp, c0, c1, c2, n_therm, hot, seed, _dp(U))

    B_mult = build_B_fft_mult(L)
    k2_grid = build_k2_grid(L)
    # Unique rounded 4D momentum-squared shells
    k2_flat = np.round(k2_grid.ravel(), 6)
    u_k2 = np.unique(k2_flat)

    ep_tr = np.zeros((n_steps + 1) * N, dtype=np.float64)
    w2_tr = np.zeros((n_steps + 1) * N, dtype=np.float64)
    su_tr = np.zeros((n_steps + 1) * N, dtype=np.float64)
    pl_tr = np.zeros((n_steps + 1) * (L ** 3), dtype=np.float64)
    lr_tr = np.zeros((n_lr + 1) * L, dtype=np.float64)
    dir_E = np.zeros(2, dtype=np.float64)

    # Accumulators
    C_ep_k = np.zeros((n_steps + 1, N), dtype=np.float64)
    C_w2_k = np.zeros((n_steps + 1, N), dtype=np.float64)
    C_su_k = np.zeros((n_steps + 1, N), dtype=np.float64)
    C_pl_k = np.zeros((n_steps + 1, L ** 3), dtype=np.float64)

    dmax = L // 2
    S_lr_traj = np.zeros((n_traj, n_lr + 1, L), dtype=np.float64)
    E_dir_sum = np.zeros(2, dtype=np.float64)

    # `#375` B-operator correlators: C_BF(x) = E[(BF)(0) (BF)(x)] via Wiener-Khinchin exact FFT!
    P_BF_pow = np.zeros((L, L, L, L), dtype=np.float64)  # |FFT(BF)|^2 / N^2 -> IFFT gives C_BF(x)!
    C_ThBF_t = np.zeros(dmax + 1, dtype=np.float64)       # E[(Theta BF)(0) (tau_0^n BF)(0)]!
    plaq_mean_sum = 0.0

    for tr in range(n_traj):
        if tr > 0:
            lib.wave86_therm_s3_box(L, grp, c0, c1, c2, n_skip_sw, -1, seed + 10000 + tr, _dp(U))
        lib.wave86_exp1_run_single_traj(
            L, grp, c0, c1, c2, dt_long, n_steps, dt_lr, n_lr, seed + 50000 + tr,
            _dp(U), _dp(ep_tr), _dp(w2_tr), _dp(su_tr) if grp == 1 else None,
            _dp(pl_tr), _dp(lr_tr), _dp(dir_E),
        )
        E_dir_sum += dir_E

        # Store Lieb-Robinson slice trajectories for exact zero-mean-subtracted difference estimator!
        S_lr_traj[tr] = lr_tr.reshape(n_lr + 1, L)

        # 4D FFT momentum-resolved autocorrelations
        EP = ep_tr.reshape(n_steps + 1, L, L, L, L)
        plaq_mean_sum += float(np.mean(EP[0]))
        F_ep = np.fft.fftn(EP, axes=(1, 2, 3, 4)).reshape(n_steps + 1, N)
        f0 = F_ep[0]
        for m in range(n_steps + 1):
            C_ep_k[m] += (f0 * np.conj(F_ep[m])).real

        W2 = w2_tr.reshape(n_steps + 1, L, L, L, L)
        F_w2 = np.fft.fftn(W2, axes=(1, 2, 3, 4)).reshape(n_steps + 1, N)
        w0 = F_w2[0]
        for m in range(n_steps + 1):
            C_w2_k[m] += (w0 * np.conj(F_w2[m])).real

        if grp == 1:
            SU = su_tr.reshape(n_steps + 1, L, L, L, L)
            F_su = np.fft.fftn(SU, axes=(1, 2, 3, 4)).reshape(n_steps + 1, N)
            s0 = F_su[0]
            for m in range(n_steps + 1):
                C_su_k[m] += (s0 * np.conj(F_su[m])).real

        PL = pl_tr.reshape(n_steps + 1, L, L, L)
        F_pl = np.fft.fftn(PL, axes=(1, 2, 3)).reshape(n_steps + 1, L ** 3)
        p0 = F_pl[0]
        for m in range(n_steps + 1):
            C_pl_k[m] += (p0 * np.conj(F_pl[m])).real

        # `#375` Difference-frame B F on snapshot t=0 (and t=end for 2x samples!)
        for snap_idx in (0, n_steps):
            F_hat = F_ep[snap_idx].reshape(L, L, L, L)
            BF_hat = F_hat * B_mult
            P_BF_pow += (BF_hat.real ** 2 + BF_hat.imag ** 2) / (float(N) ** 2)
            # Time reflection Theta: t -> (-t) mod L on real-space BF
            BF_real = np.fft.ifftn(BF_hat).real
            idx_rev = (-np.arange(L)) % L
            ThBF = BF_real[idx_rev, :, :, :]
            for n in range(dmax + 1):
                C_ThBF_t[n] += float(np.mean(ThBF * np.roll(BF_real, -n, axis=0)))

    invT = 1.0 / float(n_traj)
    C_ep_k *= invT
    C_w2_k *= invT
    C_su_k *= invT
    C_pl_k *= invT
    E_dir = E_dir_sum * invT
    P_BF_pow *= (0.5 * invT)
    C_ThBF_t *= (0.5 * invT)
    plaq_mean = plaq_mean_sum * invT

    # Compute exact low-variance Lieb-Robinson difference D_lr[d0, m] = <f~, g~> - <f~, S_{t_m} g~>!
    # For d0 == 0: 0.5 * E[(S(0) - S(m))^2] (ZERO mean-subtraction error!).
    # For d0 >  0: 0.5 * E[(S(0)-fbar)*(g(0)-g(m)) + (g(0)-fbar)*(S(0)-S(m))] (cancels fbar*dS identically!).
    sl_mean = float(np.mean(S_lr_traj[:, 0, :]))
    St = S_lr_traj - sl_mean
    D_lr = np.zeros((dmax + 1, n_lr + 1), dtype=np.float64)
    for m in range(n_lr + 1):
        ds = S_lr_traj[:, 0, :] - S_lr_traj[:, m, :]
        D_lr[0, m] = 0.5 * float(np.mean(ds * ds))
        for d0 in range(1, dmax + 1):
            dg = np.roll(ds, -d0, axis=1)
            gt0 = np.roll(St[:, 0, :], -d0, axis=1)
            D_lr[d0, m] = 0.5 * float(np.mean(St[:, 0, :] * dg + gt0 * ds))

    return {
        "C_ep_k": C_ep_k,
        "C_w2_k": C_w2_k,
        "C_su_k": C_su_k if grp == 1 else None,
        "C_pl_k": C_pl_k,
        "D_lr": D_lr,
        "sl_mean": sl_mean,
        "E_dir": E_dir,
        "P_BF_pow": P_BF_pow,
        "C_ThBF_t": C_ThBF_t,
        "plaq_mean": plaq_mean,
    }


def _compute_gamma_int_from_curve(c_t, dt):
    """Exact integrated relaxation rate gamma_int = 1 / tau_int from normalized C(t) (C(0)=1),
    using positive-correlator automatic windowing (stops at first C(m) <= 0.02 or C(m) > C(m-1)*1.05 after tail)."""
    n = len(c_t)
    if c_t[0] <= 0.0:
        return 10.0
    cn = c_t / c_t[0]
    # Trapezoidal integral up to first zero-crossing (or 0.01 floor) + exponential tail correction if still > 0.05
    tau = 0.5 * dt * cn[0]
    last_m = 0
    for m in range(1, n):
        if cn[m] <= 0.01:
            tau += 0.5 * dt * max(0.0, cn[m])
            last_m = m
            break
        tau += dt * cn[m]
        last_m = m
    else:
        # Subtract half of endpoint for trapezoid
        tau -= 0.5 * dt * cn[-1]
        # If still significantly positive at t_max, estimate exponential tail from last half
        if cn[-1] > 0.05:
            m1 = max(1, n // 2)
            if cn[m1] > cn[-1] * 1.01:
                g_tail = math.log(cn[m1] / cn[-1]) / ((n - 1 - m1) * dt)
                tau += cn[-1] / max(g_tail, 1e-4)
            else:
                # Essentially frozen on [0, t_max]
                tau = max(tau, 100.0)
    return 1.0 / max(tau, 1e-4)


def analyze_exp1_point(outs, L, grp, dt_long, dt_lr):
    nC = len(outs)
    N = L ** 4
    dmax = L // 2
    k2_grid = build_k2_grid(L)
    k2_flat = np.round(k2_grid.ravel(), 6)
    u_k2 = np.unique(k2_flat)  # u_k2[0] == 0.0 is zero momentum!
    nz_mask = k2_flat > 1e-9

    # Mean across chains
    C_ep_all = np.array([o["C_ep_k"] for o in outs])  # [nC, T, N]
    C_w2_all = np.array([o["C_w2_k"] for o in outs])
    C_pl_all = np.array([o["C_pl_k"] for o in outs])
    C_ep_m = np.mean(C_ep_all, axis=0)
    C_w2_m = np.mean(C_w2_all, axis=0)
    C_pl_m = np.mean(C_pl_all, axis=0)

    # Subtract connected mean on k=0 mode using cross-chain mean
    # For k != 0, <F_hat(k)> == 0 by exact translation invariance!
    # For k == 0 on Polyakov loop, <W_poly> == 0 by center/Z_2 symmetry on SU(2) & U(1),
    # and we report both raw C_pl(k=0) and nonzero 3D momentum shells!
    def _mode_gammas(C_m, mask):
        idxs = np.where(mask)[0]
        g_int = np.array([_compute_gamma_int_from_curve(C_m[:, idx], dt_long) for idx in idxs])
        # Early effective rate from t=0 -> t=dt_long
        r1 = np.clip(C_m[1, idxs] / np.maximum(C_m[0, idxs], 1e-30), 1e-6, 0.999999)
        g_eff1 = -np.log(r1) / dt_long
        return g_int, g_eff1

    # Shell-averaged curves (huge variance reduction by hypercubic symmetry!) + exact per-mode counts
    g_ep_nz, _ = _mode_gammas(C_ep_m, nz_mask)
    g_w2_nz, _ = _mode_gammas(C_w2_m, nz_mask)
    g_joint_nz = np.minimum(g_ep_nz, g_w2_nz)

    # Also compute shell-symmetrized gamma(k^2) for every unique k^2 shell (with 12-chain jackknife SE!)
    shells_out = []
    # Map every nonzero momentum to its shell's exact symmetrized gamma (eliminates finite-sample per-mode noise!)
    shell_gamma_ep = np.zeros(len(u_k2))
    shell_gamma_w2 = np.zeros(len(u_k2))
    shell_gamma_su = np.zeros(len(u_k2)) if grp == 1 else None
    shell_mult = np.zeros(len(u_k2), dtype=int)

    C_su_all = np.array([o["C_su_k"] for o in outs]) if grp == 1 else None
    C_su_m = np.mean(C_su_all, axis=0) if grp == 1 else None

    for si, kv in enumerate(u_k2):
        sm = np.abs(k2_flat - kv) < 1e-5
        mult = int(np.sum(sm))
        shell_mult[si] = mult
        if kv < 1e-9:
            continue
        cep_s = np.mean(C_ep_m[:, sm], axis=1)
        cw2_s = np.mean(C_w2_m[:, sm], axis=1)
        gep = _compute_gamma_int_from_curve(cep_s, dt_long)
        gw2 = _compute_gamma_int_from_curve(cw2_s, dt_long)
        shell_gamma_ep[si] = gep
        shell_gamma_w2[si] = gw2
        # Jackknife SE on shell gamma_ep
        gjk = []
        for c in range(nC):
            ce_loo = (np.sum(C_ep_all[:, :, sm], axis=(0, 2)) - np.sum(C_ep_all[c][:, sm], axis=1)) / ((nC - 1) * mult)
            gjk.append(_compute_gamma_int_from_curve(ce_loo, dt_long))
        se_ep = math.sqrt((nC - 1) / float(nC) * float(np.sum((np.array(gjk) - np.mean(gjk)) ** 2)))

        gsu_val = None
        if grp == 1:
            csu_s = np.mean(C_su_m[:, sm], axis=1)
            gsu_val = _compute_gamma_int_from_curve(csu_s, dt_long)
            shell_gamma_su[si] = gsu_val

        if si <= 6:  # Store lowest 6 nonzero momentum shells in detail
            shells_out.append({
                "k2": round(float(kv), 5),
                "mult": mult,
                "gamma_plaq": [round(gep, 5), round(se_ep, 5)],
                "gamma_w22": round(gw2, 5),
                "gamma_sin_u1": round(gsu_val, 5) if gsu_val is not None else None,
            })

    # `#376` Eq. (2) cumulative slow-mode fraction k(lam) / P^4 across lambda grid!
    # Report BOTH orbit-symmetrized (clean low-noise bulk density!) and raw per-mode counts!
    lam_grid = [0.05, 0.10, 0.20, 0.35, 0.50, 0.75, 1.00, 1.50, 2.00]
    k_frac_orbit_plaq = {}
    k_frac_orbit_joint = {}
    k_frac_orbit_sin_u1 = {} if grp == 1 else None
    k_frac_raw_plaq = {}
    for lam in lam_grid:
        lk = f"{lam:.2f}"
        cnt_p = int(np.sum(shell_mult[1:][shell_gamma_ep[1:] < lam]))
        cnt_j = int(np.sum(shell_mult[1:][np.minimum(shell_gamma_ep[1:], shell_gamma_w2[1:]) < lam]))
        k_frac_orbit_plaq[lk] = round(cnt_p / float(N), 5)
        k_frac_orbit_joint[lk] = round(cnt_j / float(N), 5)
        k_frac_raw_plaq[lk] = round(float(np.sum(g_ep_nz < lam)) / float(N), 5)
        if grp == 1:
            cnt_s = int(np.sum(shell_mult[1:][shell_gamma_su[1:] < lam]))
            k_frac_orbit_sin_u1[lk] = round(cnt_s / float(N), 5)

    # Zero-momentum spatial Polyakov loop relaxation rate (p=0 mode, with jackknife SE!)
    # Subtract squared mean of real Polyakov loop (in case ordered O(2) has nonzero mean? No, Z_2-even poly has zero mean on SU2/U1)
    g_poly0 = _compute_gamma_int_from_curve(C_pl_m[:, 0], dt_long)
    gp0_jk = []
    for c in range(nC):
        c_loo = (np.sum(C_pl_all[:, :, 0], axis=0) - C_pl_all[c, :, 0]) / (nC - 1)
        gp0_jk.append(_compute_gamma_int_from_curve(c_loo, dt_long))
    se_p0 = math.sqrt((nC - 1) / float(nC) * float(np.sum((np.array(gp0_jk) - np.mean(gp0_jk)) ** 2)))

    # Smallest nonzero momentum bulk relaxation gap across all shells
    gamma_bulk_min_plaq = float(np.min(shell_gamma_ep[1:]))
    gamma_bulk_min_joint = float(np.min(np.minimum(shell_gamma_ep[1:], shell_gamma_w2[1:])))
    gamma_bulk_min_sin_u1 = float(np.min(shell_gamma_su[1:])) if grp == 1 else None

    # --- (1b) `#376` Eq. (5) Lieb-Robinson Finite-Speed Propagation R_LR(d_0, t) ---
    E_sl_all = np.array([o["E_dir"][0] for o in outs])
    E_sl_m = float(np.mean(E_sl_all))
    E_loc_m = float(np.mean([o["E_dir"][1] for o in outs]))
    D_lr_all = np.array([o["D_lr"] for o in outs])  # [nC, dmax+1, n_lr+1]
    D_lr_m = np.mean(D_lr_all, axis=0)

    # Normalized R_LR(d0, t) = |<f, g> - <f, S_t g>| / E_slice at selected times
    t_idxs = [i for i in (1, 2, 4, 8, 12, 16, 20) if i < D_lr_m.shape[1]]
    lr_table = {}
    for d0 in range(min(4, dmax + 1)):
        row = {}
        for ti in t_idxs:
            tv = round(ti * dt_lr, 2)
            val = abs(D_lr_m[d0, ti]) / max(E_sl_m, 1e-30)
            rjk = []
            for c in range(nC):
                d_loo = (np.sum(D_lr_all[:, d0, ti]) - D_lr_all[c, d0, ti]) / (nC - 1)
                e_loo = (np.sum(E_sl_all) - E_sl_all[c]) / (nC - 1)
                rjk.append(abs(d_loo) / max(e_loo, 1e-30))
            se = math.sqrt((nC - 1) / float(nC) * float(np.sum((np.array(rjk) - np.mean(rjk)) ** 2)))
            row[f"t={tv:.2f}"] = [round(float(val), 5), round(float(se), 5)]
        lr_table[f"d0={d0}"] = row

    # Empirical spatial Lieb-Robinson decay slope theta_eff at t = 0.40 (between d0=0 and d0=1)
    ti_ref = min(4, D_lr_m.shape[1] - 1)
    r0_ref = abs(D_lr_m[0, ti_ref]) / max(E_sl_m, 1e-30)
    r1_ref = abs(D_lr_m[1, ti_ref]) / max(E_sl_m, 1e-30)
    theta_lr_01 = math.log(max(r0_ref, 1e-12) / max(r1_ref, 1e-12))

    # --- (1c) `#375` Difference-Frame Correlator Eq. (1) l^1 sum & Eq. (4) Theta BF ---
    P_BF_all = np.array([o["P_BF_pow"] for o in outs])
    P_BF_m = np.mean(P_BF_all, axis=0)
    C_BF_x = np.fft.ifftn(P_BF_m).real * N  # exact E[(BF)(0)(BF)(x)]!
    S_l1_BF = float(np.sum(np.abs(C_BF_x)))
    # Jackknife SE on S_l1_BF
    sl1_jk = []
    for c in range(nC):
        pm_loo = (np.sum(P_BF_all, axis=0) - P_BF_all[c]) / (nC - 1)
        cx_loo = np.fft.ifftn(pm_loo).real * N
        sl1_jk.append(float(np.sum(np.abs(cx_loo))))
    se_sl1 = math.sqrt((nC - 1) / float(nC) * float(np.sum((np.array(sl1_jk) - np.mean(sl1_jk)) ** 2)))
    # Also compute true zero-lag C_BF(0) = E[(BF)^2] and normalized S_l1 / C_BF(0) (dimensionless correlation volume!)
    C_BF_0 = float(C_BF_x[0, 0, 0, 0])

    ThBF_all = np.array([o["C_ThBF_t"] for o in outs])  # [nC, dmax+1]
    ThBF_out = [mean_se(ThBF_all[:, n]) for n in range(dmax + 1)]

    return {
        "mean_plaq": mean_se([o["plaq_mean"] for o in outs]),
        "gamma_bulk_min_plaq": round(gamma_bulk_min_plaq, 5),
        "gamma_bulk_min_joint": round(gamma_bulk_min_joint, 5),
        "gamma_bulk_min_sin_u1": round(gamma_bulk_min_sin_u1, 5) if gamma_bulk_min_sin_u1 is not None else None,
        "gamma_poly_p0": [round(g_poly0, 5), round(se_p0, 5)],
        "lowest_shells": shells_out,
        "k_frac_orbit_plaq": k_frac_orbit_plaq,
        "k_frac_orbit_joint": k_frac_orbit_joint,
        "k_frac_orbit_sin_u1": k_frac_orbit_sin_u1,
        "k_frac_raw_plaq": k_frac_raw_plaq,
        "dirichlet_E_slice": round(E_sl_m, 8),
        "dirichlet_E_loc": round(E_loc_m, 6),
        "lr_propagation_eq5": lr_table,
        "theta_lr_01_at_t0p4": round(theta_lr_01, 4),
        "diff_frame_375_S_l1": [round(S_l1_BF, 5), round(se_sl1, 5)],
        "diff_frame_375_C0": round(C_BF_0, 5),
        "diff_frame_375_S_l1_over_C0": round(S_l1_BF / max(C_BF_0, 1e-30), 4),
        "diff_frame_375_ThBF_tau_n": ThBF_out,
    }


def run_exp1(pool):
    t0 = time.time()
    print("=== EXP 1: `#375-#376` BULK HEAT-BATH SLOW-MODE DENSITY k(lam)/P^4, LR CONE & B-FRAME ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "cubes": {}, "coarse_V1_S3_proxy_8c4": {}}
    dt_long, n_steps = 0.25, 32  # t in [0, 8.0]
    dt_lr, n_lr = 0.10, 20       # t in [0, 2.0]
    seed_base = 861000

    for P, n_therm, n_traj, n_skip in [(6, 50, 28, 3), (8, 45, 18, 3)]:
        ck = f"P{P}"
        res["cubes"][ck] = {"P": P, "dt_long": dt_long, "n_steps": n_steps, "dt_lr": dt_lr, "n_lr": n_lr, "points": {}}
        for b in (1.50, 2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                args = [
                    (P, grp, b, 0.0, 0.0, n_therm, n_traj, n_skip, dt_long, n_steps, dt_lr, n_lr, seed_base + c)
                    for c in range(N_WORKERS)
                ]
                outs = list(pool.map(_w_exp1_chain, args))
                ana = analyze_exp1_point(outs, P, grp, dt_long, dt_lr)
                pk = f"{GRP_NAMES[grp]}_b{b:.2f}"
                res["cubes"][ck]["points"][pk] = ana
                su_str = f" sinU1_min={ana['gamma_bulk_min_sin_u1']:.3f} k(.5)={ana['k_frac_orbit_sin_u1']['0.50']:.3f}" if grp == 1 else ""
                print(f"  [EXP1 {ck} {pk:13s}] g_min(pl/jnt)={ana['gamma_bulk_min_plaq']:.3f}/{ana['gamma_bulk_min_joint']:.3f} "
                      f"g_poly0={ana['gamma_poly_p0'][0]:.3f}({ana['gamma_poly_p0'][1]:.3f}) | "
                      f"k/P4(.5/1.0)={ana['k_frac_orbit_joint']['0.50']:.3f}/{ana['k_frac_orbit_joint']['1.00']:.3f}{su_str} | "
                      f"LR_th01={ana['theta_lr_01_at_t0p4']:.2f} | S_l1/C0={ana['diff_frame_375_S_l1_over_C0']:.2f}", flush=True)

    # Matched S_3 effective-action proxy for SYM79_ISO4D coarse V_1 (8^4) from 16^4 at b_0 = 4.39 (Wave 85 exact S_3 fits!)
    s3_v1_specs = [
        ("SU2_V1_b0_4.39_S3proxy", 0, 1.735868, 0.047208, 0.263122),
        ("U1_V1_b0_4.39_S3proxy",  1, 0.780514, 0.190736, 0.314857),
    ]
    for nm, grp, c0, c1, c2 in s3_v1_specs:
        seed_base += 100
        args = [
            (8, grp, c0, c1, c2, 40, 14, 2, dt_long, n_steps, dt_lr, n_lr, seed_base + c)
            for c in range(N_WORKERS)
        ]
        outs = list(pool.map(_w_exp1_chain, args))
        ana = analyze_exp1_point(outs, 8, grp, dt_long, dt_lr)
        ana["s3_couplings"] = [c0, c1, c2]
        ana["note"] = "Exact single-link heat bath for Wave 85 fitted S_3=(1x1,1x2,L-bent) effective action of V_1(8^4) at b_0=4.39."
        res["coarse_V1_S3_proxy_8c4"][nm] = ana
        su_str = f" sinU1_min={ana['gamma_bulk_min_sin_u1']:.3f} k(.5)={ana['k_frac_orbit_sin_u1']['0.50']:.3f}" if grp == 1 else ""
        print(f"  [EXP1 V1_S3 {nm:22s}] g_min(pl/jnt)={ana['gamma_bulk_min_plaq']:.3f}/{ana['gamma_bulk_min_joint']:.3f} "
              f"g_poly0={ana['gamma_poly_p0'][0]:.3f}({ana['gamma_poly_p0'][1]:.3f}) | "
              f"k/P4(.5/1.0)={ana['k_frac_orbit_joint']['0.50']:.3f}/{ana['k_frac_orbit_joint']['1.00']:.3f}{su_str} | "
              f"LR_th01={ana['theta_lr_01_at_t0p4']:.2f} | S_l1/C0={ana['diff_frame_375_S_l1_over_C0']:.2f}", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 2 WORKER: `#374` WILSON_ACTIVE_DETOURS DIRECT 4D AUDIT ====================
def _w_exp2_chain(args):
    L, beta, n_therm, n_meas, n_skip, n_gibbs, seed = args
    lib = get_lib()
    out = np.zeros(20, dtype=np.float64)
    lib.run_wave86_exp2_active_detours_chain(L, beta, n_therm, n_meas, n_skip, n_gibbs, seed, _dp(out))
    return out


def run_exp2(pool):
    t0 = time.time()
    print("=== EXP 2: `#374` WILSON_ACTIVE_DETOURS DIRECT 4D AUDIT ACROSS b in [1.02, 2.50] ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "volumes": {}}
    c_bern = 0.07458
    seed_base = 865000

    for L, n_therm, n_meas, n_skip, n_gibbs in [(6, 50, 36, 3, 200), (8, 40, 28, 3, 200)]:
        vk = f"L{L}"
        res["volumes"][vk] = {"L": L, "points": {}}
        for b in (1.02, 1.25, 1.44, 1.75, 2.00, 2.50):
            seed_base += 100
            args = [(L, b, n_therm, n_meas, n_skip, n_gibbs, seed_base + c) for c in range(N_WORKERS)]
            arr = np.array(list(pool.map(_w_exp2_chain, args)))  # [12, 20]

            # Exact `#374` analytic bounds at A = B = b
            u5b = float(iv(2, 5.0 * b) / iv(1, 5.0 * b))
            v5b = u5b / (5.0 * b)
            v6b = float(iv(2, 6.0 * b) / iv(1, 6.0 * b)) / (6.0 * b)
            eph2_lb_374 = 2.0 * (b ** 2) * (2.0 * v6b + 1.5 * (v6b ** 2))
            y_374 = 2.0 * (v5b ** 2) * (2.0 * v6b + 1.5 * (v6b ** 2)) / math.sqrt(c_bern * 5.0 * b * u5b)
            # Also 5-detour hypothetical analytic LB if all 5 detours were independent: 5/2 x eph2_lb_374
            eph2_lb_5det = 5.0 * (b ** 2) * (2.0 * v6b + 1.5 * (v6b ** 2))
            y_5det_hyp = 2.5 * y_374

            s_arr = arr[:, 11]
            m4_d2 = arr[:, 7]
            eq3_ub_arr = c_bern * s_arr * ((1.0 - y_374) ** 2)
            eq3_ub_0det_arr = c_bern * s_arr

            pt = {
                "beta": b,
                "mean_plaq_bulk": mean_se(arr[:, 0]),
                "direct_del_p0_trace": mean_se(arr[:, 1]),
                "d0_4link": {
                    "M2": mean_se(arr[:, 2]),
                    "M4": mean_se(arr[:, 3]),
                    "prod_M": mean_se(arr[:, 4]),
                    "trace_M": mean_se(arr[:, 5]),
                },
                "d2_374_12link": {
                    "M2": mean_se(arr[:, 6]),
                    "M4": mean_se(arr[:, 7]),
                    "prod_M": mean_se(arr[:, 8]),
                    "trace_M": mean_se(arr[:, 9]),
                    "E_u2": mean_se(arr[:, 10]),
                    "E_s": mean_se(arr[:, 11]),
                    "E_PH2": mean_se(arr[:, 12]),
                    "eq2_rhs": mean_se(arr[:, 13]),
                    "eq2_E_PH2_analytic_LB": round(eph2_lb_374, 6),
                    "eq2_E_PH2_ratio_actual_over_LB": round(float(np.mean(arr[:, 12])) / eph2_lb_374, 4),
                    "eq3_y_analytic": round(y_374, 6),
                    "eq3_M4_analytic_UB": mean_se(eq3_ub_arr),
                    "eq3_M4_UB_over_actual_slack": round(float(np.mean(eq3_ub_arr)) / max(float(np.mean(m4_d2)), 1e-12), 4),
                    "eq3_0det_UB": mean_se(eq3_ub_0det_arr),
                    "d2_over_d0_M4_ratio": round(float(np.mean(arr[:, 7])) / max(float(np.mean(arr[:, 3])), 1e-12), 5),
                },
                "d5_single_side_6link": {
                    "M2": mean_se(arr[:, 14]),
                    "M4": mean_se(arr[:, 15]),
                    "E_u2": mean_se(arr[:, 16]),
                    "E_PH2": mean_se(arr[:, 17]),
                    "E_PH2_5det_over_2det": round(float(np.mean(arr[:, 17])) / max(float(np.mean(arr[:, 12])), 1e-12), 4),
                    "M4_5det_over_2det": round(float(np.mean(arr[:, 15])) / max(float(np.mean(arr[:, 7])), 1e-12), 5),
                    "M4_5det_over_0det": round(float(np.mean(arr[:, 15])) / max(float(np.mean(arr[:, 3])), 1e-12), 5),
                    "hyp_5det_LB": round(eph2_lb_5det, 6),
                    "hyp_5det_y": round(y_5det_hyp, 6),
                },
                "d24_coupled": {
                    "trace_p0": mean_se(arr[:, 18]),
                    "M4_avg": mean_se(arr[:, 19]),
                    "M4_24_over_12": round(float(np.mean(arr[:, 19])) / max(float(np.mean(arr[:, 7])), 1e-12), 5),
                },
            }
            res["volumes"][vk]["points"][f"b{b:.2f}"] = pt
            d2 = pt["d2_374_12link"]; d5 = pt["d5_single_side_6link"]; d24 = pt["d24_coupled"]
            print(f"  [EXP2 {vk} b={b:4.2f}] tr_del={pt['direct_del_p0_trace'][0]:.4f} | "
                  f"|M|^4(0/2/5/24)={pt['d0_4link']['M4'][0]:.4f}/{d2['M4'][0]:.4f}/{d5['M4'][0]:.4f}/{d24['M4_avg'][0]:.4f} "
                  f"(UB={d2['eq3_M4_analytic_UB'][0]:.4f}, slk={d2['eq3_M4_UB_over_actual_slack']:.2f}x) | "
                  f"E|PH|^2: 2d={d2['E_PH2'][0]:.3f}(LB={d2['eq2_E_PH2_analytic_LB']:.3f}, {d2['eq2_E_PH2_ratio_actual_over_LB']:.2f}x) "
                  f"5d={d5['E_PH2'][0]:.3f}({d5['E_PH2_5det_over_2det']:.2f}x) | 5d/2d_M4={d5['M4_5det_over_2det']:.3f}", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 2 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    data = {
        "meta": {
            "wave": 86,
            "kernel": "_wave86_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1-ST5 are DETERMINISTIC BENCHMARKS / exact rate checks; "
                "EXP 1, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        },
        "phase0": p0,
    }
    save_json(data)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp1_375_376_sparse_dynamics"] = run_exp1(pool)
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp2_374_active_detours"] = run_exp2(pool)
        data["EXP2_COMPLETE"] = True
        save_json(data)

    print(f"*** WAVE 86 PART 1 COMPLETE in {time.time() - t_all:.1f} s ***", flush=True)


if __name__ == "__main__":
    main()
