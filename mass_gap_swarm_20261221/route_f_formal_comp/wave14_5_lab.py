#!/usr/bin/env python3
"""
wave14_5_lab.py

Wave 14.5 12-Core C-Accelerated Chasm Laboratory:
  PART 1: Route E Theorem E2 Rigorous Global Overlapping W2 Contraction (a2_full_ov)
          on B_4STAR (mult = sqrt(7/8)) and B_8STAR (mult = sqrt(3)/2)
          for 4D SU(2), 4D U(1), and 4D O(2), incl. SA adversarial search & DIRAC_MONOPOLE_SHELL!
  PART 2: Canonical Binomial (1/4, 1/2, 1/4)^3 79-Path sym27 RG Flow:
          - Exact free-field Gaussian Fourier Z_plaq^free & Z_sd^free (L0 = 8, 16)
          - Asymptotic 1-loop shift on 8^4 -> 4^4 at b0 in {4, 6, 8, 12, 16} (SU(2), O(2), U(1))
          - 3-step crossover turnover 16^4 -> 8^4 -> 4^4 -> 2^4 at b0 in {2.20, 2.30, 2.50, 2.75, 3.00}
            with matched-volume bare L=8, 4, 2 plaquette calibration!
  PART 3: 1-Cell-Shielded 4-Cube [0,3]^4 Monopole-Shielding Contraction Test
          (96 dynamical links, 288 active boundary links, 120 full-rank gauge-invariant core loops,
           exact T_6^4 link-cover multiplier 3.000, both jackknife & unbiased split-half SVD!)
          for 4D SU(2) vs. 4D U(1) vs. 4D O(2) across FLAT, OV_STRESS_1NEG, DIRAC_MONOPOLE_SHELL,
          MONOPOLE_Q2, and USTAR!
  PART 4: Direct Non-Abelian R_0 = I(X_0; Y | X_1) Bianchi-Breaking Probe on 8^3 x 8 (w = 4)
          at b in {0.82, 1.00, 1.50, 2.00, 2.30} for 4D SU(2) vs. 4D U(1) vs. 4D O(2)
          with exact X_1-conditioned heat-bath + Law of Total Covariance verification!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import ctypes
import itertools
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
N_WORKERS = 12

# ============================================================================
# Helper math & shared library loading
# ============================================================================
def load_e2_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave14_5_e2_kernel.so"))
    i_p = ctypes.POINTER(ctypes.c_int)
    d_p = ctypes.POINTER(ctypes.c_double)
    u64 = ctypes.c_uint64
    lib.e2_multistar_su2.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, d_p, ctypes.c_double, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p
    ]
    lib.e2_multistar_su2.restype = ctypes.c_int
    lib.e2_multistar_u1.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, d_p, ctypes.c_double, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p
    ]
    lib.e2_multistar_u1.restype = ctypes.c_int
    lib.e2_multistar_o2.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, d_p, ctypes.c_double, i_p, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p
    ]
    lib.e2_multistar_o2.restype = ctypes.c_int
    return lib

def load_rg_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave14_5_rg_kernel.so"))
    d_p = ctypes.POINTER(ctypes.c_double)
    lib.run_sym27_multistep.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, d_p
    ]
    lib.run_sym27_multistep.restype = ctypes.c_int
    lib.bare_plaq_calib.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, d_p
    ]
    lib.bare_plaq_calib.restype = ctypes.c_int
    return lib

def load_shield_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave14_5_shield_kernel.so"))
    i_p = ctypes.POINTER(ctypes.c_int)
    d_p = ctypes.POINTER(ctypes.c_double)
    u64 = ctypes.c_uint64
    lib.box03_measure_su2.argtypes = [
        i_p, i_p, i_p, i_p, i_p, ctypes.c_double, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.box03_measure_su2.restype = ctypes.c_int
    lib.box03_measure_u1.argtypes = [
        i_p, i_p, ctypes.c_double, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.box03_measure_u1.restype = ctypes.c_int
    lib.box03_measure_o2.argtypes = [
        i_p, i_p, i_p, i_p, i_p, ctypes.c_double, i_p, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.box03_measure_o2.restype = ctypes.c_int
    return lib

def load_r0_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave14_5_r0_kernel.so"))
    d_p = ctypes.POINTER(ctypes.c_double)
    lib.run_r0_probe.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64,
        d_p, d_p, d_p, d_p, d_p, d_p, d_p, d_p
    ]
    lib.run_r0_probe.restype = ctypes.c_int
    return lib

def qmul_np(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0]
    ], dtype=np.float64)

def qdag_np(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)

def inv_sqrt_psd(A, rtol=1e-7):
    ev, V = np.linalg.eigh(0.5 * (A + A.T))
    thr = max(1e-10, rtol * float(np.max(ev))) if ev.size > 0 else 1e-10
    sr = np.zeros_like(ev)
    mask = ev > thr
    sr[mask] = ev[mask] ** -0.5
    return (V * sr[None, :]) @ V.T

def dirac_monopole_link_angle(p1, p2, center, Q=1.0):
    """Exact 8-pt Gauss-Legendre integral of 3D Wu-Yang monopole A(r) along directed spatial link p1 -> p2
    (pure spatial magnetic monopole on coords (1,2,3) with A_0 == 0, matching Wave 14 exactly!)."""
    dx = [p2[i] - p1[i] for i in range(4)]
    if dx[0] != 0:
        return 0.0
    p0 = np.array([p1[1] - center[1], p1[2] - center[2], p1[3] - center[3]], dtype=np.float64)
    dv = np.array([dx[1], dx[2], dx[3]], dtype=np.float64)
    if np.linalg.norm(dv) < 1e-12:
        return 0.0
    xs, ws = np.polynomial.legendre.leggauss(8)
    ts = 0.5 * (xs + 1.0)
    w_scaled = 0.5 * ws
    tot = 0.0
    for t, w in zip(ts, w_scaled):
        p = p0 + t * dv
        r = math.sqrt(p[0]*p[0] + p[1]*p[1] + p[2]*p[2])
        denom = r * (r + p[2])
        if denom < 1e-14:
            continue
        A = 0.5 * Q * np.array([-p[1], p[0], 0.0]) / denom
        tot += w * float(np.dot(A, dv))
    return tot

# ============================================================================
# PART 1: ROUTE E THEOREM E2 (B_4STAR & B_8STAR FULL-BLOCK OVERLAPPING W2)
# ============================================================================
def build_multistar_geom(kind):
    """Build exact B_4STAR (even verts of [0,1]^3 x {0}) or B_8STAR (even verts of [0,1]^4)."""
    if kind == "B_4STAR":
        verts = sorted([v for v in itertools.product((0,), (0, 1), (0, 1), (0, 1)) if sum(v) % 2 == 0])
        n_stars, n_bdy_s, n_int_s, n_int_plaqs = 4, 21, 3, 6
        mult_e2 = math.sqrt(7.0 / 8.0)
        center = (0.0, 0.54, 0.59, 0.63)
    elif kind == "B_8STAR":
        verts = sorted([v for v in itertools.product((0, 1), repeat=4) if sum(v) % 2 == 0])
        n_stars, n_bdy_s, n_int_s, n_int_plaqs = 8, 18, 6, 24
        mult_e2 = math.sqrt(3.0) / 2.0
        center = (0.5, 0.54, 0.59, 0.63)
    else:
        raise ValueError(kind)
    assert len(verts) == n_stars
    # 8 spoke directions per star: 0:+x0, 1:-x0, 2:+x1, 3:-x1, 4:+x2, 5:-x2, 6:+x3, 7:-x3
    dirs = [(1,0,0,0), (-1,0,0,0), (0,1,0,0), (0,-1,0,0), (0,0,1,0), (0,0,-1,0), (0,0,0,1), (0,0,0,-1)]
    vert_idx = {v: i for i, v in enumerate(verts)}
    # All 24 non-antipodal pairs on each star (la < lb, la // 2 != lb // 2)
    bdy_pairs, int_pairs = [], []
    bdy_meta = [] # (star_v, dir_a, dir_b) for exterior construction
    plaq_map = {}
    for s, v in enumerate(verts):
        s_bdy, s_int = [], []
        for la in range(8):
            for lb in range(la + 1, 8):
                if (la // 2) == (lb // 2):
                    continue
                da, db = dirs[la], dirs[lb]
                opp = tuple(v[k] + da[k] + db[k] for k in range(4))
                ga, gb = 8 * s + la, 8 * s + lb
                if opp in vert_idx:
                    s_int.append((ga, gb))
                    s2 = vert_idx[opp]
                    # Opposite spokes at s2: -db and -da (matching orientation U_ga U_gb^dag == U_oa U_ob^dag!)
                    # Specifically plaq: v -> v+da -> opp -> v+db -> v
                    # At s: X_s = U_{v,da} U_{v,db}^dag? No: U_{v,da} -> tip1=v+da, tip2=v+db.
                    # From opp: step to tip1 is -db (dir lb^1), step to tip2 is -da (dir la^1).
                    # Plaquette trace: Re( (U_{v,da} U_{opp,-db}^dag) (U_{opp,-da} U_{v,db}^dag)^dag )
                    # = Re( U_{v,da} U_{v,db}^dag (U_{opp,-db} U_{opp,-da}^dag)^dag ) -> X_s = U_ga U_gb^dag glued to X_s2 = U_{o1} U_{o2}^dag where o1=lb^1, o2=la^1!
                    key = tuple(sorted([v, opp])) + (min(la // 2, lb // 2), max(la // 2, lb // 2))
                    if key not in plaq_map:
                        o1 = 8 * s2 + (lb ^ 1)
                        o2 = 8 * s2 + (la ^ 1)
                        plaq_map[key] = (ga, gb, o1, o2)
                else:
                    s_bdy.append((ga, gb))
                    bdy_meta.append((v, da, db))
        assert len(s_bdy) == n_bdy_s and len(s_int) == n_int_s
        bdy_pairs.extend(s_bdy)
        int_pairs.extend(s_int)
    int_plaqs = list(plaq_map.values())
    assert len(int_plaqs) == n_int_plaqs

    # Full K_{2,2,2,2} Laplacian pseudoinverse square root (8 x 8)
    L_full = np.zeros((8, 8), dtype=np.float64)
    for la in range(8):
        for lb in range(la + 1, 8):
            if (la // 2) != (lb // 2):
                L_full[la, la] += 1.0
                L_full[lb, lb] += 1.0
                L_full[la, lb] -= 1.0
                L_full[lb, la] -= 1.0
    ev, V = np.linalg.eigh(L_full)
    sr = np.zeros_like(ev)
    mask = ev > 1e-10
    sr[mask] = ev[mask] ** -0.5
    Lfull_sr = (V * sr[None, :]) @ V.T
    # Verify R_eff on edge (0, 2) == 7/24
    e02 = np.zeros(8); e02[0] = 1.0; e02[2] = -1.0
    reff = float(np.sum((Lfull_sr @ e02) ** 2))
    assert abs(reff - 7.0 / 24.0) < 1e-12

    return {
        "kind": kind, "n_stars": n_stars, "n_bdy_s": n_bdy_s, "n_int_s": n_int_s,
        "n_int_plaqs": n_int_plaqs, "mult_e2": mult_e2, "center": center,
        "bdy_pairs": np.array(bdy_pairs, dtype=np.int32).reshape(-1),
        "int_pairs": np.array(int_pairs, dtype=np.int32).reshape(-1),
        "int_plaqs": np.array(int_plaqs, dtype=np.int32).reshape(-1),
        "bdy_meta": bdy_meta, "Lfull_sr": np.ascontiguousarray(Lfull_sr, dtype=np.float64),
    }

def build_e2_exterior(geom, ext_name, group_name):
    """Build boundary staples W_bdy for B_4STAR or B_8STAR."""
    n_bdy = geom["n_stars"] * geom["n_bdy_s"]
    bdy_meta = geom["bdy_meta"]
    center = geom["center"]
    angles = np.zeros(n_bdy, dtype=np.float64)
    signs = np.ones(n_bdy, dtype=np.float64)
    if ext_name == "FLAT":
        pass
    elif ext_name == "ANTI_ALL":
        signs[:] = -1.0
        angles[:] = math.pi
    elif ext_name == "OV_STRESS_1NEG":
        signs[0] = -1.0
        angles[0] = math.pi
    elif ext_name == "OV_STRESS_2NEG":
        signs[0] = -1.0; signs[1] = -1.0
        angles[0] = math.pi; angles[1] = math.pi
    elif ext_name == "STAR33_EXT":
        # Embed Wave 13 STAR_3PLUS3 pattern on every star's boundary pairs
        star33_set = {(0,2),(0,4),(0,6),(1,3),(1,5),(1,7)}
        bp = geom["bdy_pairs"].reshape(-1, 2)
        for q in range(n_bdy):
            la, lb = int(bp[q, 0] & 7), int(bp[q, 1] & 7)
            if (min(la, lb), max(la, lb)) in star33_set:
                signs[q] = -1.0; angles[q] = math.pi
    elif ext_name == "CHAMP5_EXT":
        champ5_set = {(0,2),(0,5),(0,7),(2,6),(5,6)}
        bp = geom["bdy_pairs"].reshape(-1, 2)
        for q in range(n_bdy):
            la, lb = int(bp[q, 0] & 7), int(bp[q, 1] & 7)
            if (min(la, lb), max(la, lb)) in champ5_set:
                signs[q] = -1.0; angles[q] = math.pi
    elif ext_name in ("DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2"):
        Q = 1.0 if ext_name == "DIRAC_MONOPOLE_SHELL" else 2.0
        for q, (v, da, db) in enumerate(bdy_meta):
            p_b = tuple(v[k] + db[k] for k in range(4))
            p_ab = tuple(v[k] + da[k] + db[k] for k in range(4))
            p_a = tuple(v[k] + da[k] for k in range(4))
            # Match Wave 14 exact orientation: W_q = U(vp -> w1) * U(vp -> w2)^\dagger!
            th1 = dirac_monopole_link_angle(p_ab, p_a, center, Q=Q)
            th2 = dirac_monopole_link_angle(p_ab, p_b, center, Q=Q)
            angles[q] = th1 - th2
    else:
        raise ValueError(ext_name)

    if group_name == "SU2":
        W = np.zeros((n_bdy, 4), dtype=np.float64)
        if ext_name in ("DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2"):
            # Match Wave 14 exact Brandt-Neri SU(2) embedding: exp(i * dth * sigma_3) (SO(3) flux = 4*pi*Q!)
            for q in range(n_bdy):
                W[q, 0] = math.cos(angles[q])
                W[q, 3] = math.sin(angles[q])
        else:
            W[:, 0] = signs
        return np.ascontiguousarray(W)
    elif group_name == "U1":
        return np.ascontiguousarray(angles, dtype=np.float64)
    elif group_name == "O2":
        Ws = np.zeros(n_bdy, dtype=np.int32)
        return Ws, np.ascontiguousarray(angles, dtype=np.float64)
    else:
        raise ValueError(group_name)

def eval_e2_from_blocks(geom, group_name, beta, W_ext, blk_means, blk_B, blk_Af, use_blocks=None):
    """Compute exact Theorem E2 a2_full_ov = mult_e2 * alpha_{full <- bdy} on selected blocks."""
    n_stars = geom["n_stars"]
    n_bdy_s = geom["n_bdy_s"]
    mult_e2 = geom["mult_e2"]
    d_obs = 4 if group_name in ("SU2", "O2") else 2
    M_fs = 24 * d_obs
    M_full = n_stars * M_fs
    if use_blocks is None:
        m = np.mean(blk_means, axis=0)
        B = np.mean(blk_B, axis=0)
        Af = np.mean(blk_Af, axis=0) # (n_stars, M_fs, M_fs)
    else:
        m = np.mean(blk_means[use_blocks], axis=0)
        B = np.mean(blk_B[use_blocks], axis=0)
        Af = np.mean(blk_Af[use_blocks], axis=0)
    Cov = B - np.outer(m, m) # (M_full, M_full)

    # Extract Cov(F_full, G_bdy^tan): shape (M_full, N_bdy_tan)
    n_bdy_tot = n_stars * n_bdy_s
    if group_name == "SU2":
        C_tan = np.zeros((M_full, n_bdy_tot * 3), dtype=np.float64)
        for st in range(n_stars):
            for lp in range(n_bdy_s):
                q = st * n_bdy_s + lp
                w0, w1, w2, w3 = W_ext[q]
                # Orthonormal tangent rows e_1 W, e_2 W, e_3 W:
                T = np.array([
                    [-w1,  w0, -w3,  w2],
                    [-w2,  w3,  w0, -w1],
                    [-w3, -w2,  w1,  w0]
                ], dtype=np.float64)
                c0 = st * M_fs + 4 * lp
                C_tan[:, 3*q:3*q+3] = Cov[:, c0:c0+4] @ T.T
    elif group_name == "U1":
        C_tan = np.zeros((M_full, n_bdy_tot), dtype=np.float64)
        for st in range(n_stars):
            for lp in range(n_bdy_s):
                q = st * n_bdy_s + lp
                phi = W_ext[q]
                c0 = st * M_fs + 2 * lp
                C_tan[:, q] = -math.sin(phi) * Cov[:, c0] + math.cos(phi) * Cov[:, c0 + 1]
    else: # O2
        Ws, Wth = W_ext
        C_tan = np.zeros((M_full, n_bdy_tot), dtype=np.float64)
        for st in range(n_stars):
            for lp in range(n_bdy_s):
                q = st * n_bdy_s + lp
                phi = Wth[q]
                off = 0 if Ws[q] == 0 else 2
                c0 = st * M_fs + 4 * lp + off
                C_tan[:, q] = -math.sin(phi) * Cov[:, c0] + math.cos(phi) * Cov[:, c0 + 1]

    # Left-multiply block-diagonally by A_full^{+/2}
    M_op = np.zeros_like(C_tan)
    for st in range(n_stars):
        r0, r1 = st * M_fs, (st + 1) * M_fs
        Ai_sr = inv_sqrt_psd(Af[st], rtol=1e-6)
        M_op[r0:r1, :] = Ai_sr @ C_tan[r0:r1, :]
    M_op *= beta
    return mult_e2 * M_op

def run_e2_task(args):
    kind, group_name, beta, ext_name, n_therm, n_meas, n_skip, n_blocks, seed, custom_W = args
    geom = build_multistar_geom(kind)
    lib = load_e2_lib()
    n_stars = geom["n_stars"]
    n_bdy_s = geom["n_bdy_s"]
    n_int_s = geom["n_int_s"]
    n_int_plaqs = geom["n_int_plaqs"]
    d_obs = 4 if group_name in ("SU2", "O2") else 2
    M_fs = 24 * d_obs
    M_full = n_stars * M_fs

    W_ext = custom_W if custom_W is not None else build_e2_exterior(geom, ext_name, group_name)
    blk_means = np.zeros((n_blocks, M_full), dtype=np.float64)
    blk_B = np.zeros((n_blocks, M_full, M_full), dtype=np.float64)
    blk_Af = np.zeros((n_blocks, n_stars, M_fs, M_fs), dtype=np.float64)
    summary = np.zeros(4, dtype=np.float64)

    bp = geom["bdy_pairs"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    ip = geom["int_pairs"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    iq = geom["int_plaqs"].ctypes.data_as(ctypes.POINTER(ctypes.c_int))
    lf = geom["Lfull_sr"].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    bm_p = blk_means.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    bB_p = blk_B.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    bA_p = blk_Af.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sm_p = summary.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

    if group_name == "SU2":
        rc = lib.e2_multistar_su2(n_stars, n_bdy_s, n_int_s, n_int_plaqs, bp, ip, iq, lf, beta,
                                  W_ext.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                  n_therm, n_meas, n_skip, n_blocks, seed, bm_p, bB_p, bA_p, sm_p)
    elif group_name == "U1":
        rc = lib.e2_multistar_u1(n_stars, n_bdy_s, n_int_s, n_int_plaqs, bp, ip, iq, lf, beta,
                                 W_ext.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                 n_therm, n_meas, n_skip, n_blocks, seed, bm_p, bB_p, bA_p, sm_p)
    else:
        Ws, Wth = W_ext
        rc = lib.e2_multistar_o2(n_stars, n_bdy_s, n_int_s, n_int_plaqs, bp, ip, iq, lf, beta,
                                 Ws.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                                 Wth.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                 n_therm, n_meas, n_skip, n_blocks, seed, bm_p, bB_p, bA_p, sm_p)
    assert rc == 0

    M_full_mat = eval_e2_from_blocks(geom, group_name, beta, W_ext, blk_means, blk_B, blk_Af)
    s_full = float(np.linalg.svd(M_full_mat, compute_uv=False)[0])
    # Jackknife SE
    jvals = []
    for b in range(n_blocks):
        idx = [i for i in range(n_blocks) if i != b]
        Mb = eval_e2_from_blocks(geom, group_name, beta, W_ext, blk_means, blk_B, blk_Af, use_blocks=idx)
        jvals.append(float(np.linalg.svd(Mb, compute_uv=False)[0]))
    jm = float(np.mean(jvals))
    jse = math.sqrt((n_blocks - 1.0) / n_blocks * sum((v - jm) ** 2 for v in jvals))

    # 8-fold leave-one-block-out cross-validated singular value (ZERO Marchenko-Pastur upward bias!)
    cv_vals = []
    for b in range(n_blocks):
        tr = [i for i in range(n_blocks) if i != b]
        M_tr = eval_e2_from_blocks(geom, group_name, beta, W_ext, blk_means, blk_B, blk_Af, use_blocks=tr)
        M_te = eval_e2_from_blocks(geom, group_name, beta, W_ext, blk_means, blk_B, blk_Af, use_blocks=[b])
        Utr, _, Vttr = np.linalg.svd(M_tr, full_matrices=False)
        cv_vals.append(float(Utr[:, 0] @ (M_te @ Vttr[0, :])))
    s_cv = float(np.mean(cv_vals))
    se_cv = float(np.std(cv_vals, ddof=1) / math.sqrt(n_blocks))

    return {
        "kind": kind, "group": group_name, "beta": beta, "ext": ext_name,
        "a2_full_ov": s_full, "se": jse, "a2_split": s_cv, "se_cv": se_cv,
        "bdy_act": float(summary[0]), "int_act": float(summary[1])
    }

def run_e2_sa_task(args):
    """Simulated Annealing adversarial Z_2 search maximizing Theorem E2 a2_full_ov on B_4STAR or B_8STAR."""
    kind, beta, n_steps, seed = args
    geom = build_multistar_geom(kind)
    n_bdy = geom["n_stars"] * geom["n_bdy_s"]
    rng = np.random.default_rng(seed)
    cur_signs = np.ones(n_bdy, dtype=np.float64)
    # Seed 50% of chains from 1-flip, 50% from random Z_2
    if seed & 1:
        cur_signs[0] = -1.0
    else:
        cur_signs = rng.choice([-1.0, 1.0], size=n_bdy)
    W = np.zeros((n_bdy, 4), dtype=np.float64)
    W[:, 0] = cur_signs
    res0 = run_e2_task((kind, "SU2", beta, "SA", 150, 2000, 1, 4, seed * 1000 + 1, W))
    cur_val = res0["a2_split"]
    best_val = cur_val
    best_signs = cur_signs.copy()
    for step in range(n_steps):
        T = 0.03 * ((0.001 / 0.03) ** (step / max(1, n_steps - 1)))
        cand = cur_signs.copy()
        n_flip = 1 if rng.random() < 0.7 else 2
        flips = rng.choice(n_bdy, size=n_flip, replace=False)
        cand[flips] *= -1.0
        W[:, 0] = cand
        res = run_e2_task((kind, "SU2", beta, "SA", 120, 1800, 1, 4, seed * 1000 + step + 10, W))
        val = res["a2_split"]
        if val > cur_val or rng.random() < math.exp((val - cur_val) / max(T, 1e-6)):
            cur_val = val
            cur_signs = cand
            if val > best_val:
                best_val = val
                best_signs = cand.copy()
    # Independent high-stat validation of best found Z_2 exterior!
    W[:, 0] = best_signs
    val_res = run_e2_task((kind, "SU2", beta, "ADV_full_ov", 350, 12000, 2, 8, seed * 9999 + 777, W))
    val_res["n_neg"] = int(np.sum(best_signs < 0))
    return val_res

# ============================================================================
# PART 2: CANONICAL BINOMIAL SYM27 RG FLOW (1-STEP ASYMPTOTIC + 3-STEP TURNOVER)
# ============================================================================
def exact_free_binomial_Z(L0):
    paths = {}
    for mu in range(4):
        tr = [a for a in range(4) if a != mu]
        plist = []
        for d0 in (-1, 0, 1):
            for d1 in (-1, 0, 1):
                for d2 in (-1, 0, 1):
                    ds = [d0, d1, d2]
                    w_off = 1.0
                    for d in ds: w_off *= (0.5 if d == 0 else 0.25)
                    nz = [(tr[k], ds[k]) for k in range(3) if ds[k] != 0]
                    perms = list(itertools.permutations(nz))
                    w = w_off / len(perms)
                    for perm in perms:
                        steps = list(perm) + [(mu, 1), (mu, 1)] + [(ax, -sg) for (ax, sg) in reversed(perm)]
                        plist.append((w, steps))
        paths[mu] = plist
    ks = 2.0 * np.pi * np.arange(L0) / L0
    k0, k1, k2, k3 = np.meshgrid(ks, ks, ks, ks, indexing='ij')
    K = np.stack([k0, k1, k2, k3], axis=-1).reshape(-1, 4)
    V = L0 ** 4
    khat2 = np.sum(4.0 * np.sin(0.5 * K) ** 2, axis=-1)
    M = np.zeros((V, 4, 4), dtype=np.complex128)
    for mu in range(4):
        for w, steps in paths[mu]:
            pos = np.zeros(4, dtype=int)
            for ax, sg in steps:
                if sg == 1:
                    lpos = pos.copy(); pos[ax] += 1
                    M[:, mu, ax] += w * np.exp(1j * (K @ lpos))
                else:
                    pos[ax] -= 1; lpos = pos.copy()
                    M[:, mu, ax] -= w * np.exp(1j * (K @ lpos))
    nz = khat2 > 1e-12
    Knz = K[nz]; inv_k2 = 1.0 / khat2[nz]; Mnz = M[nz]
    d0 = np.exp(1j * Knz[:, 0]) - 1.0; d1 = np.exp(1j * Knz[:, 1]) - 1.0
    bare_pvar = float(np.sum(inv_k2 * (np.abs(d0)**2 + np.abs(d1)**2)) / V)
    q0 = np.exp(2j * Knz[:, 0]) - 1.0; q1 = np.exp(2j * Knz[:, 1]) - 1.0
    vp = q0[:, None] * Mnz[:, 1, :] - q1[:, None] * Mnz[:, 0, :]
    coarse_pvar = float(np.sum(inv_k2 * np.sum(np.abs(vp)**2, axis=-1)) / V)
    Q = np.exp(2j * Knz) - 1.0
    F0 = np.zeros((Knz.shape[0], 4), dtype=np.complex128)
    for nu in (1, 2, 3):
        F0 += (np.abs(Q[:, nu])**2)[:, None] * Mnz[:, 0, :] - (np.conj(Q[:, nu]) * Q[:, 0])[:, None] * Mnz[:, nu, :]
    coarse_sd = float(np.sum(inv_k2 * np.sum(np.abs(F0)**2, axis=-1)) / V)
    D = np.exp(1j * Knz) - 1.0
    F0_b = np.zeros((Knz.shape[0], 4), dtype=np.complex128)
    for nu in (1, 2, 3):
        F0_b[:, 0] += np.abs(D[:, nu])**2
        F0_b[:, nu] -= np.conj(D[:, nu]) * D[:, 0]
    bare_sd = float(np.sum(inv_k2 * np.sum(np.abs(F0_b)**2, axis=-1)) / V)
    return {"L0": L0, "Z_plaq_free": bare_pvar / coarse_pvar, "Z_sd_free": bare_sd / coarse_sd}

def run_rg_task(args):
    tag, group_id, L0, n_steps, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks, seed = args
    lib = load_rg_lib()
    out = np.zeros((n_steps + 1) * 16, dtype=np.float64)
    rc = lib.run_sym27_multistep(
        group_id, L0, n_steps, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks, seed,
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    )
    assert rc == 0
    gname = {0: "SU2", 1: "O2", 2: "U1"}[group_id]
    levels = []
    names = ["plaq", "b_SD", "rect", "bad_p50", "Bnorm", "RePB", "bad_l75", "bad_v75"]
    for lev in range(n_steps + 1):
        d = {"L": L0 >> lev}
        for i, nm in enumerate(names):
            d[nm] = float(out[(lev * 8 + i) * 2 + 0])
            d[nm + "_se"] = float(out[(lev * 8 + i) * 2 + 1])
        levels.append(d)
    return {"tag": tag, "group": gname, "L0": L0, "n_steps": n_steps, "beta": beta, "levels": levels}

def run_calib_task(args):
    group_id, L, beta, seed = args
    lib = load_rg_lib()
    val = ctypes.c_double(0.0)
    cold = 1 if (group_id != 0 and beta >= 1.2) else 0
    n_th = 60 if L <= 4 else 40
    n_m = 200 if L <= 4 else 80
    rc = lib.bare_plaq_calib(group_id, L, beta, cold, n_th, n_m, seed, ctypes.byref(val))
    assert rc == 0
    return (group_id, L, beta, float(val.value))

def interp_b_plaq(w_val, grid_b, grid_w):
    if w_val <= grid_w[0]:
        return grid_b[0] * (w_val / max(grid_w[0], 1e-9))
    if w_val >= grid_w[-1]:
        # Weak-coupling extrapolation 1 - W ~ c / b
        b_hi, w_hi = grid_b[-1], grid_w[-1]
        return b_hi * (1.0 - w_hi) / max(1.0 - w_val, 1e-9)
    return float(np.interp(w_val, grid_w, grid_b))

# ============================================================================
# PART 3: 1-CELL-SHIELDED 4-CUBE [0,3]^4 MONOPOLE-SHIELDING CONTRACTION
# ============================================================================
def build_box03_geom():
    core_sites = {(x0,x1,x2,x3) for x0 in (1,2) for x1 in (1,2) for x2 in (1,2) for x3 in (1,2)}
    core_links, rad_links = [], []
    for x0 in range(4):
        for x1 in range(4):
            for x2 in range(4):
                for x3 in range(4):
                    c = (x0,x1,x2,x3)
                    for mu in range(4):
                        if c[mu] < 3:
                            c2 = list(c); c2[mu] += 1; c2 = tuple(c2)
                            e = (c, mu)
                            i1, i2 = (c in core_sites), (c2 in core_sites)
                            if i1 and i2: core_links.append(e)
                            elif i1 or i2: rad_links.append(e)
    dyn_links = core_links + rad_links
    assert len(core_links) == 32 and len(rad_links) == 64
    dyn_set = set(dyn_links)
    core_set = set(core_links)

    core_plaqs, rad_plaqs, corn_plaqs = [], [], []
    bdy_links_set = set()
    for x0 in range(4):
        for x1 in range(4):
            for x2 in range(4):
                for x3 in range(4):
                    c = (x0,x1,x2,x3)
                    for mu in range(4):
                        for nu in range(mu+1, 4):
                            if c[mu] < 3 and c[nu] < 3:
                                cm = list(c); cm[mu] += 1; cm = tuple(cm)
                                cn = list(c); cn[nu] += 1; cn = tuple(cn)
                                es = [(c, mu), (cm, nu), (cn, mu), (c, nu)]
                                nd = sum(1 for e in es if e in dyn_set)
                                nc = sum(1 for e in es if e in core_set)
                                if nd == 0: continue
                                if nc == 4: core_plaqs.append(es)
                                elif nc == 1 and nd == 3: rad_plaqs.append(es)
                                elif nc == 0 and nd == 2: corn_plaqs.append(es)
                                for e in es:
                                    if e not in dyn_set: bdy_links_set.add(e)
    bdy_links = sorted(list(bdy_links_set))
    assert len(bdy_links) == 288
    all_links = dyn_links + bdy_links
    link_idx = {e: i for i, e in enumerate(all_links)}

    all_plaqs = core_plaqs + rad_plaqs + corn_plaqs
    assert len(all_plaqs) == 216
    plaq_e = np.zeros((216, 4), dtype=np.int32)
    plaq_s = np.zeros((216, 4), dtype=np.int32)
    for p, es in enumerate(all_plaqs):
        plaq_e[p] = [link_idx[es[0]], link_idx[es[1]], link_idx[es[2]], link_idx[es[3]]]
        plaq_s[p] = [1, 1, -1, -1]

    # Build 120 core loops (24 plaq + 96 len-6 bent 2-plaq loops)
    plaq_loops = [[(int(plaq_e[p, j]), int(plaq_s[p, j])) for j in range(4)] for p in range(24)]
    edge_to_plaqs = {i: [] for i in range(32)}
    for pi, lp in enumerate(plaq_loops):
        for (li, sg) in lp: edge_to_plaqs[li].append((pi, sg))
    loops = list(plaq_loops)
    for li in range(32):
        ps = edge_to_plaqs[li]
        for a in range(3):
            for b in range(a + 1, 3):
                p1, s1 = ps[a]; p2, s2 = ps[b]
                lp1 = plaq_loops[p1]; lp2 = plaq_loops[p2]
                i1 = [k for k, (e, _) in enumerate(lp1) if e == li][0]
                r1 = lp1[i1+1:] + lp1[:i1]
                lp2u = [(e, -sg) for (e, sg) in reversed(lp2)] if s2 == s1 else list(lp2)
                i2 = [k for k, (e, _) in enumerate(lp2u) if e == li][0]
                r2 = lp2u[i2+1:] + lp2u[:i2]
                loops.append(r1 + r2)
    assert len(loops) == 120
    loop_len = np.array([len(lp) for lp in loops], dtype=np.int32)
    loop_e = np.zeros((120, 6), dtype=np.int32)
    loop_s = np.zeros((120, 6), dtype=np.int32)
    for i, lp in enumerate(loops):
        for j, (e, sg) in enumerate(lp):
            loop_e[i, j] = e; loop_s[i, j] = sg

    return {
        "bdy_links": bdy_links,
        "plaq_e": np.ascontiguousarray(plaq_e.reshape(-1)),
        "plaq_s": np.ascontiguousarray(plaq_s.reshape(-1)),
        "loop_len": np.ascontiguousarray(loop_len),
        "loop_e": np.ascontiguousarray(loop_e.reshape(-1)),
        "loop_s": np.ascontiguousarray(loop_s.reshape(-1)),
    }

def build_box03_exterior(geom, ext_name, group_name):
    bdy_links = geom["bdy_links"]
    n_bdy = len(bdy_links)
    center = (1.5, 1.54, 1.59, 1.63)
    angles = np.zeros(n_bdy, dtype=np.float64)
    signs = np.ones(n_bdy, dtype=np.float64)
    if ext_name == "FLAT":
        pass
    elif ext_name == "OV_STRESS_1NEG":
        # Flip one face-center boundary link parallel to core edge (e.g. x0=0, mu=1, (0,1,1,1))
        idx = [k for k, (c, mu) in enumerate(bdy_links) if c == (0, 1, 1, 1) and mu == 1][0]
        signs[idx] = -1.0; angles[idx] = math.pi
    elif ext_name == "USTAR":
        # Exact checkerboard global zero-staple field U^*_nu(x) = (-1)^{sum_{mu<nu} (C(x_mu,2) + x_mu x_nu)}
        for k, (c, nu) in enumerate(bdy_links):
            ex = 0
            for mu in range(nu):
                ex += (c[mu] * (c[mu] - 1)) // 2 + c[mu] * c[nu]
            if ex & 1:
                signs[k] = -1.0; angles[k] = math.pi
    elif ext_name in ("DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2"):
        Q = 1.0 if ext_name == "DIRAC_MONOPOLE_SHELL" else 2.0
        for k, (c, mu) in enumerate(bdy_links):
            c2 = list(c); c2[mu] += 1; c2 = tuple(c2)
            angles[k] = dirac_monopole_link_angle(c, c2, center, Q=Q)
    else:
        raise ValueError(ext_name)

    if group_name == "SU2":
        W = np.zeros((n_bdy, 4), dtype=np.float64)
        if ext_name in ("DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2"):
            for k in range(n_bdy):
                W[k, 0] = math.cos(angles[k])
                W[k, 3] = math.sin(angles[k])
        else:
            W[:, 0] = signs
        return np.ascontiguousarray(W)
    elif group_name == "U1":
        return np.ascontiguousarray(angles, dtype=np.float64)
    else:
        Ws = np.zeros(n_bdy, dtype=np.int32)
        return Ws, np.ascontiguousarray(angles, dtype=np.float64)

def eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=None, sub_m=None):
    if use_blocks is None:
        mF = np.mean(blk_mF, axis=0)
        mG = np.mean(blk_mG, axis=0)
        FG = np.mean(blk_FG, axis=0)
        Ac = np.mean(blk_Ac, axis=0)
    else:
        mF = np.mean(blk_mF[use_blocks], axis=0)
        mG = np.mean(blk_mG[use_blocks], axis=0)
        FG = np.mean(blk_FG[use_blocks], axis=0)
        Ac = np.mean(blk_Ac[use_blocks], axis=0)
    Cov = FG - np.outer(mF, mG)
    if sub_m is not None:
        Cov = Cov[:sub_m, :]
        Ac = Ac[:sub_m, :sub_m]
    Ai_sr = inv_sqrt_psd(Ac, rtol=1e-5)
    return 3.0 * (Ai_sr @ Cov), Cov

def run_shield_task(args):
    group_name, beta, ext_name, n_therm, n_meas, n_skip, n_blocks, seed = args
    geom = build_box03_geom()
    lib = load_shield_lib()
    M = 48 if group_name == "U1" else 120
    NG = 288 * 3 if group_name == "SU2" else 288
    W_ext = build_box03_exterior(geom, ext_name, group_name)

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

    M_all, C_all = eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac)
    s_full = float(np.linalg.svd(M_all, compute_uv=False)[0])
    # Pure 24-core-plaquette subset (first 24 rows = plaquette traces)
    M_24, C_24 = eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, sub_m=24)
    s_24 = float(np.linalg.svd(M_24, compute_uv=False)[0])
    tr_op = float(np.linalg.svd(C_24, compute_uv=False)[0])

    # Jackknife SE on full & split-half unbiased estimator!
    jvals = []
    for b in range(n_blocks):
        idx = [i for i in range(n_blocks) if i != b]
        Mb, _ = eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=idx)
        jvals.append(float(np.linalg.svd(Mb, compute_uv=False)[0]))
    jm = float(np.mean(jvals))
    jse = math.sqrt((n_blocks - 1.0) / n_blocks * sum((v - jm) ** 2 for v in jvals))

    # 8-fold leave-one-block-out cross-validated singular value (ZERO Marchenko-Pastur upward bias!)
    cv_vals, cv_tr_vals = [], []
    for b in range(n_blocks):
        tr = [i for i in range(n_blocks) if i != b]
        M_tr, C_tr = eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=tr)
        M_te, C_te = eval_shield_from_blocks(blk_mF, blk_mG, blk_FG, blk_Ac, use_blocks=[b])
        Utr, _, Vttr = np.linalg.svd(M_tr, full_matrices=False)
        cv_vals.append(float(Utr[:, 0] @ (M_te @ Vttr[0, :])))
        Uct, _, Vtct = np.linalg.svd(C_tr[:24, :], full_matrices=False)
        cv_tr_vals.append(float(Uct[:, 0] @ (C_te[:24, :] @ Vtct[0, :])))
    s_cv = float(np.mean(cv_vals))
    se_cv = float(np.std(cv_vals, ddof=1) / math.sqrt(n_blocks))
    tr_cv = float(np.mean(cv_tr_vals))
    tr_se_cv = float(np.std(cv_tr_vals, ddof=1) / math.sqrt(n_blocks))

    return {
        "group": group_name, "beta": beta, "ext": ext_name,
        "a2_ov_link": s_full, "se": jse, "a2_split": s_cv, "se_cv": se_cv,
        "a2_24plaq": s_24, "tr_op": tr_op, "tr_split": tr_cv, "tr_se_cv": tr_se_cv,
        "W_core": float(summary[0]), "W_collar": float(summary[1])
    }

# ============================================================================
# PART 4: DIRECT NON-ABELIAN R_0 = I(X_0; Y | X_1) BIANCHI-BREAKING PROBE
# ============================================================================
def run_r0_task(args):
    group_id, beta, n_therm_out, n_uncond, n_skip_out, K_out, n_therm_in, n_in, n_skip_in, n_or, seed = args
    lib = load_r0_lib()
    cold = 1 if (group_id != 0 and beta >= 1.2) else 0
    uncond_O0 = np.zeros((n_uncond, 9), dtype=np.float64)
    uncond_O4 = np.zeros((n_uncond, 9), dtype=np.float64)
    inner_m0 = np.zeros((K_out, 9), dtype=np.float64)
    inner_m4 = np.zeros((K_out, 9), dtype=np.float64)
    inner_C00 = np.zeros((K_out, 9, 9), dtype=np.float64)
    inner_C44 = np.zeros((K_out, 9, 9), dtype=np.float64)
    inner_C04 = np.zeros((K_out, 9, 9), dtype=np.float64)
    diag = np.zeros(4, dtype=np.float64)

    rc = lib.run_r0_probe(
        group_id, beta, cold, n_therm_out, n_uncond, n_skip_out,
        K_out, n_therm_in, n_in, n_skip_in, n_or, seed,
        uncond_O0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        uncond_O4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        inner_m0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        inner_m4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        inner_C00.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        inner_C44.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        inner_C04.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        diag.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    )
    assert rc == 0
    gname = {0: "SU2", 1: "O2", 2: "U1"}[group_id]

    # Analyze single channels + multi-channel CCA & Gaussian MI!
    obs_names = ["E_even", "E_odd", "E_2x2", "E_k1_ev", "E_k1_od", "L_odd", "L_even", "B_k1_ev", "B_k1_od"]
    n_blk = 8
    bs = n_uncond // n_blk

    def corr_from_arrays(X, Y):
        dx = X - np.mean(X); dy = Y - np.mean(Y)
        vx = float(np.mean(dx * dx)); vy = float(np.mean(dy * dy))
        cov = float(np.mean(dx * dy))
        rho = cov / math.sqrt(max(vx * vy, 1e-30)) if (vx > 1e-24 and vy > 1e-24) else 0.0
        return cov, rho, vx, vy

    ch_stats = {}
    for c, nm in enumerate(obs_names):
        if group_id != 2 and c >= 7:
            continue
        cov_u, rho_u, vx_u, vy_u = corr_from_arrays(uncond_O0[:, c], uncond_O4[:, c])
        # Jackknife SE on unconditioned rho & cov
        jc_u, jr_u = [], []
        for b in range(n_blk):
            mask = np.ones(n_uncond, dtype=bool); mask[b*bs:(b+1)*bs] = False
            cc, rr, _, _ = corr_from_arrays(uncond_O0[mask, c], uncond_O4[mask, c])
            jc_u.append(cc); jr_u.append(rr)
        cov_u_se = math.sqrt((n_blk - 1.0) / n_blk * sum((v - np.mean(jc_u))**2 for v in jc_u))
        rho_u_se = math.sqrt((n_blk - 1.0) / n_blk * sum((v - np.mean(jr_u))**2 for v in jr_u))

        # Conditional within-X_1 stats averaged over K_out outer draws (unbiased!)
        w_cov = inner_C04[:, c, c]
        w_v0  = inner_C00[:, c, c]
        w_v4  = inner_C44[:, c, c]
        mean_w_cov = float(np.mean(w_cov))
        mean_w_v0  = float(np.mean(w_v0))
        mean_w_v4  = float(np.mean(w_v4))
        se_w_cov = float(np.std(w_cov, ddof=1) / math.sqrt(K_out))
        rho_cond = mean_w_cov / math.sqrt(max(mean_w_v0 * mean_w_v4, 1e-30)) if (mean_w_v0 > 1e-24 and mean_w_v4 > 1e-24) else 0.0
        # Jackknife SE on pooled conditional rho
        jr_c = []
        for k in range(K_out):
            m_k = np.ones(K_out, dtype=bool); m_k[k] = False
            c_k = float(np.mean(w_cov[m_k])); v0_k = float(np.mean(w_v0[m_k])); v4_k = float(np.mean(w_v4[m_k]))
            jr_c.append(c_k / math.sqrt(max(v0_k * v4_k, 1e-30)) if (v0_k > 1e-24 and v4_k > 1e-24) else 0.0)
        rho_c_se = math.sqrt((K_out - 1.0) / K_out * sum((v - np.mean(jr_c))**2 for v in jr_c))

        # Law of total covariance check: Between (bias-corrected) + Within vs Total!
        dm0 = inner_m0[:, c] - np.mean(inner_m0[:, c])
        dm4 = inner_m4[:, c] - np.mean(inner_m4[:, c])
        cov_between_raw = float(np.sum(dm0 * dm4) / (K_out - 1))
        cov_between = cov_between_raw - mean_w_cov / float(n_in)
        cov_reconstructed = cov_between + mean_w_cov

        ch_stats[nm] = {
            "cov_uncond": cov_u, "cov_uncond_se": cov_u_se,
            "rho_uncond": rho_u, "rho_uncond_se": rho_u_se,
            "cov_cond": mean_w_cov, "cov_cond_se": se_w_cov,
            "rho_cond": rho_cond, "rho_cond_se": rho_c_se,
            "var0_cond": mean_w_v0, "var0_uncond": vx_u,
            "cov_between": cov_between, "cov_total_check": cov_reconstructed
        }

    # Multi-channel CCA & Gaussian Mutual Information on active non-deterministic channels:
    # Active channels: [0:E_even, 1:E_odd, 3:E_k1_ev, 4:E_k1_od, 5:L_odd] (+ [7:B_k1_ev, 8:B_k1_od] for U(1))
    act_common = [0, 1, 3, 4, 5]
    act_full = [0, 1, 3, 4, 5, 7, 8] if group_id == 2 else act_common

    def cca_mi_from_covs(C00, C44, C04, idx):
        S00 = C00[np.ix_(idx, idx)]
        S44 = C44[np.ix_(idx, idx)]
        S04 = C04[np.ix_(idx, idx)]
        W0 = inv_sqrt_psd(S00, rtol=1e-7)
        W4 = inv_sqrt_psd(S44, rtol=1e-7)
        sv = np.linalg.svd(W0 @ S04 @ W4, compute_uv=False)
        sv = np.clip(sv, 0.0, 0.999999)
        mi = float(-0.5 * np.sum(np.log(1.0 - sv * sv)))
        return float(sv[0]), mi

    # Unconditioned pooled covariance
    X0 = uncond_O0 - np.mean(uncond_O0, axis=0, keepdims=True)
    X4 = uncond_O4 - np.mean(uncond_O4, axis=0, keepdims=True)
    U00 = (X0.T @ X0) / (n_uncond - 1)
    U44 = (X4.T @ X4) / (n_uncond - 1)
    U04 = (X0.T @ X4) / (n_uncond - 1)

    # Conditional pooled covariance (mean over K_out outer draws -> avoids upward finite-n_in bias!)
    P00 = np.mean(inner_C00, axis=0)
    P44 = np.mean(inner_C44, axis=0)
    P04 = np.mean(inner_C04, axis=0)

    cca_u_comm, mi_u_comm = cca_mi_from_covs(U00, U44, U04, act_common)
    cca_c_comm, mi_c_comm = cca_mi_from_covs(P00, P44, P04, act_common)
    cca_u_full, mi_u_full = cca_mi_from_covs(U00, U44, U04, act_full)
    cca_c_full, mi_c_full = cca_mi_from_covs(P00, P44, P04, act_full)

    # Split-half unbiased top CCA for both unconditioned and conditioned (eliminates finite-sample bias!)
    half_u = n_uncond // 2
    Xa0, Xa4 = uncond_O0[:half_u] - np.mean(uncond_O0[:half_u], 0), uncond_O4[:half_u] - np.mean(uncond_O4[:half_u], 0)
    Xb0, Xb4 = uncond_O0[half_u:] - np.mean(uncond_O0[half_u:], 0), uncond_O4[half_u:] - np.mean(uncond_O4[half_u:], 0)
    def split_cca(A00, A44, A04, B00, B44, B04, idx):
        WA0, WA4 = inv_sqrt_psd(A00[np.ix_(idx, idx)]), inv_sqrt_psd(A44[np.ix_(idx, idx)])
        WB0, WB4 = inv_sqrt_psd(B00[np.ix_(idx, idx)]), inv_sqrt_psd(B44[np.ix_(idx, idx)])
        Ma = WA0 @ A04[np.ix_(idx, idx)] @ WA4
        Mb = WB0 @ B04[np.ix_(idx, idx)] @ WB4
        Ua, _, Vta = np.linalg.svd(Ma); Ub, _, Vtb = np.linalg.svd(Mb)
        return 0.5 * (float(Ua[:, 0] @ Mb @ Vta[0, :]) + float(Ub[:, 0] @ Ma @ Vtb[0, :]))
    cca_u_split = split_cca((Xa0.T@Xa0)/(half_u-1), (Xa4.T@Xa4)/(half_u-1), (Xa0.T@Xa4)/(half_u-1),
                            (Xb0.T@Xb0)/(n_uncond-half_u-1), (Xb4.T@Xb4)/(n_uncond-half_u-1), (Xb0.T@Xb4)/(n_uncond-half_u-1), act_full)
    hK = K_out // 2
    cca_c_split = split_cca(np.mean(inner_C00[:hK],0), np.mean(inner_C44[:hK],0), np.mean(inner_C04[:hK],0),
                            np.mean(inner_C00[hK:],0), np.mean(inner_C44[hK:],0), np.mean(inner_C04[hK:],0), act_full)
    cca_u_split_comm = split_cca((Xa0.T@Xa0)/(half_u-1), (Xa4.T@Xa4)/(half_u-1), (Xa0.T@Xa4)/(half_u-1),
                                 (Xb0.T@Xb0)/(n_uncond-half_u-1), (Xb4.T@Xb4)/(n_uncond-half_u-1), (Xb0.T@Xb4)/(n_uncond-half_u-1), act_common)
    cca_c_split_comm = split_cca(np.mean(inner_C00[:hK],0), np.mean(inner_C44[:hK],0), np.mean(inner_C04[:hK],0),
                                 np.mean(inner_C00[hK:],0), np.mean(inner_C44[hK:],0), np.mean(inner_C04[hK:],0), act_common)

    return {
        "group": gname, "beta": beta,
        "max_x1_err": float(diag[0]),
        "plaq_uncond": float(diag[1]), "plaq_cond": float(diag[2]),
        "channels": ch_stats,
        "cca_uncond_comm": cca_u_comm, "cca_cond_comm": cca_c_comm,
        "cca_uncond_split_comm": cca_u_split_comm, "cca_cond_split_comm": cca_c_split_comm,
        "mi_uncond_comm": mi_u_comm, "mi_cond_comm": mi_c_comm,
        "cca_uncond_full": cca_u_full, "cca_cond_full": cca_c_full,
        "cca_uncond_split_full": cca_u_split, "cca_cond_split_full": cca_c_split,
        "mi_uncond_full": mi_u_full, "mi_cond_full": mi_c_full,
    }

# ============================================================================
# MAIN ORCHESTRATION
# ============================================================================
def main():
    t0 = time.time()
    print("=" * 92)
    print("WAVE 14.5 CHASM LAB: THEOREM E2 + ASYMPTOTIC BINOMIAL SYM27 + [0,3]^4 SHIELD + R_0 PROBE")
    print("=" * 92)
    results = {}

    # ------------------------------------------------------------------
    # SELF-TESTS
    # ------------------------------------------------------------------
    print("\n[SELF-TESTS]")
    st_b4 = run_e2_task(("B_4STAR", "SU2", 0.001, "FLAT", 100, 12000, 1, 8, 1001, None))
    st_b8 = run_e2_task(("B_8STAR", "SU2", 0.001, "FLAT", 100, 12000, 1, 8, 1002, None))
    st_u1 = run_e2_task(("B_4STAR", "U1",  0.001, "FLAT", 100, 12000, 1, 8, 1003, None))
    print(f"  Theorem E2 Haar b=0.001 B_4STAR SU(2): cv/b = {st_b4['a2_split']/0.001:.5f}±{st_b4['se_cv']/0.001:.5f} (exact 0.50000), raw={st_b4['a2_full_ov']/0.001:.5f}")
    print(f"  Theorem E2 Haar b=0.001 B_8STAR SU(2): cv/b = {st_b8['a2_split']/0.001:.5f}±{st_b8['se_cv']/0.001:.5f} (exact 0.46291), raw={st_b8['a2_full_ov']/0.001:.5f}")
    print(f"  Theorem E2 Haar b=0.001 B_4STAR U(1) : cv/b = {st_u1['a2_split']/0.001:.5f}±{st_u1['se_cv']/0.001:.5f} (exact 1.22474), raw={st_u1['a2_full_ov']/0.001:.5f}")
    assert abs(st_b4["a2_split"] / 0.001 - 0.50000) < 0.035
    assert abs(st_b8["a2_split"] / 0.001 - math.sqrt(3.0/14.0)) < 0.035
    assert abs(st_u1["a2_split"] / 0.001 - math.sqrt(1.5)) < 0.045

    # Verify Dirac monopole 2-sphere flux on spatial [0,3]^3 boundary (coords 1,2,3) == 2*pi*Q!
    center3 = (1.5, 1.54, 1.59, 1.63)
    flux_q1 = 0.0
    # 6 faces of [0,3]^3 at x0=0 (outward normal orientation on spatial axes 1,2,3):
    for a in range(3):
        b, c = (a + 1) % 3, (a + 2) % 3
        for side, sgn in ((0, -1.0), (3, +1.0)):
            for u in range(3):
                for v in range(3):
                    p00 = [0,0,0,0]; p00[1+a] = side; p00[1+b] = u; p00[1+c] = v
                    p10 = list(p00); p10[1+b] += 1
                    p11 = list(p10); p11[1+c] += 1
                    p01 = list(p00); p01[1+c] += 1
                    th = (dirac_monopole_link_angle(p00, p10, center3, 1.0)
                          + dirac_monopole_link_angle(p10, p11, center3, 1.0)
                          + dirac_monopole_link_angle(p11, p01, center3, 1.0)
                          + dirac_monopole_link_angle(p01, p00, center3, 1.0))
                    th = (th + math.pi) % (2.0 * math.pi) - math.pi
                    flux_q1 += sgn * th
    print(f"  [0,3]^4 Dirac Monopole Q=1 closed 2-sphere flux = {flux_q1 / (2.0 * math.pi):.8f} * 2pi (exact 1.00000000) PASS")
    assert abs(flux_q1 / (2.0 * math.pi) - 1.0) < 1e-8

    # Exact free-field binomial sym27 Z_plaq & Z_sd
    free_z8 = exact_free_binomial_Z(8)
    free_z16 = exact_free_binomial_Z(16)
    print(f"  Free-field Binomial sym27 L0= 8: Z_plaq={free_z8['Z_plaq_free']:.6f}, Z_sd={free_z8['Z_sd_free']:.6f}")
    print(f"  Free-field Binomial sym27 L0=16: Z_plaq={free_z16['Z_plaq_free']:.6f}, Z_sd={free_z16['Z_sd_free']:.6f}")
    results["free_sym27"] = {"L8": free_z8, "L16": free_z16}
    results["self_tests"] = {"b4_haar_cv": st_b4["a2_split"]/0.001, "b8_haar_cv": st_b8["a2_split"]/0.001,
                             "u1_haar_cv": st_u1["a2_split"]/0.001, "monopole_flux_2pi": flux_q1/(2*math.pi)}

    with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
        # ==================================================================
        # PART 1: ROUTE E THEOREM E2 (B_4STAR & B_8STAR)
        # ==================================================================
        t1 = time.time()
        print("\n[PART 1] Running Route E Theorem E2 (B_4STAR & B_8STAR) across SU(2), U(1), O(2) + SA search...")
        e2_tasks = []
        seed_c = 10000
        # B_4STAR SU(2) scan
        for b in (0.75, 0.82, 0.85, 0.88, 0.90, 0.95, 1.00):
            for ext in ("FLAT", "OV_STRESS_1NEG", "CHAMP5_EXT", "STAR33_EXT", "DIRAC_MONOPOLE_SHELL", "ANTI_ALL"):
                seed_c += 1
                e2_tasks.append(("B_4STAR", "SU2", b, ext, 350, 16000, 2, 8, seed_c, None))
        # B_8STAR SU(2) scan
        for b in (0.82, 0.90, 0.95, 1.00, 1.05, 1.10, 1.15, 1.30):
            for ext in ("FLAT", "OV_STRESS_1NEG", "OV_STRESS_2NEG", "CHAMP5_EXT", "DIRAC_MONOPOLE_SHELL", "ANTI_ALL"):
                seed_c += 1
                e2_tasks.append(("B_8STAR", "SU2", b, ext, 350, 20000, 2, 8, seed_c, None))
        # U(1) & O(2) controls on BOTH B_4STAR and B_8STAR
        for kind in ("B_4STAR", "B_8STAR"):
            for grp in ("U1", "O2"):
                for b in (0.82, 1.00):
                    for ext in ("FLAT", "DIRAC_MONOPOLE_SHELL"):
                        seed_c += 1
                        e2_tasks.append((kind, grp, b, ext, 350, 16000, 2, 8, seed_c, None))

        e2_res = list(ex.map(run_e2_task, e2_tasks))

        # SA Adversarial Z_2 search on B_4STAR (b=0.82, 0.88) and B_8STAR (b=0.95, 1.00, 1.05)
        sa_tasks = []
        for (kind, b) in [("B_4STAR", 0.82), ("B_4STAR", 0.88), ("B_8STAR", 0.95), ("B_8STAR", 1.00), ("B_8STAR", 1.05)]:
            for rep in range(2):
                seed_c += 1
                sa_tasks.append((kind, b, 30, seed_c))
        sa_res = list(ex.map(run_e2_sa_task, sa_tasks))
        results["part1_theorem_e2"] = {"grid": e2_res, "sa": sa_res}
        print(f"  PART 1 finished in {time.time() - t1:.1f}s ({len(e2_res)} grid + {len(sa_res)} SA runs)")

        for kind in ("B_4STAR", "B_8STAR"):
            print(f"\n  --- Theorem E2 {kind} 4D SU(2) a2_full_ov (split-half unbiased / full±se) ---")
            exts = ["FLAT", "OV_STRESS_1NEG", "CHAMP5_EXT", "DIRAC_MONOPOLE_SHELL", "ANTI_ALL"]
            if kind == "B_4STAR": exts.insert(3, "STAR33_EXT")
            else: exts.insert(2, "OV_STRESS_2NEG")
            bs_k = sorted(list({r["beta"] for r in e2_res if r["kind"] == kind and r["group"] == "SU2"}))
            hdr = "     b | " + " | ".join(f"{e[:10]:>13s}" for e in exts)
            print(hdr)
            for b in bs_k:
                row = f"  {b:4.2f} | "
                vals = []
                for e in exts:
                    r = [x for x in e2_res if x["kind"] == kind and x["group"] == "SU2" and x["beta"] == b and x["ext"] == e][0]
                    vals.append(f"{r['a2_split']:5.3f}({r['a2_full_ov']:5.3f})")
                print(row + " | ".join(vals))
            sa_k = [r for r in sa_res if r["kind"] == kind]
            for r in sa_k:
                print(f"    SA {kind} b={r['beta']:.2f} (n_neg={r['n_neg']:2d}): a2_split={r['a2_split']:.4f}, full={r['a2_full_ov']:.4f}±{r['se']:.4f}")
            ctrls = [r for r in e2_res if r["kind"] == kind and r["group"] != "SU2"]
            for r in ctrls:
                print(f"    CTRL {kind} {r['group']:2s} b={r['beta']:.2f} {r['ext']:20s}: a2_split={r['a2_split']:.4f}, full={r['a2_full_ov']:.4f}±{r['se']:.4f}")

        # ==================================================================
        # PART 2: CANONICAL BINOMIAL SYM27 (1-STEP ASYMPTOTIC + 3-STEP TURNOVER)
        # ==================================================================
        t2 = time.time()
        print("\n[PART 2] Running Canonical Binomial sym27 (1-step asymptotic 8^4->4^4 + 3-step 16^4->8^4->4^4->2^4 + calib)...")
        rg_tasks = []
        # 2A: Asymptotic 1-step 8^4 -> 4^4 at b0 in {4, 6, 8, 12, 16} for SU(2), O(2), U(1)
        for gid in (0, 1, 2):
            for b0 in (4.0, 6.0, 8.0, 12.0, 16.0):
                seed_c += 1
                cold = 1 if gid != 0 else 1 # At b0 >= 4, all 3 groups are deep in ordered/perturbative regime; cold start eliminates metastability!
                rg_tasks.append(("asymp1", gid, 8, 1, b0, cold, 80, 320, 3, 3, 16, seed_c))
        # 2B: 3-step crossover turnover 16^4 -> 8^4 -> 4^4 -> 2^4 at b0 in {2.20, 2.30, 2.50, 2.75, 3.00} for SU(2) & O(2)
        for gid in (0, 1):
            for b0 in (2.20, 2.30, 2.50, 2.75, 3.00):
                seed_c += 1
                cold = 1 if gid == 1 else 0
                rg_tasks.append(("turn3", gid, 16, 3, b0, cold, 40, 80, 3, 3, 8, seed_c))

        # Matched-volume bare plaquette calibration curves on L = 2, 4, 8 for SU(2), O(2), U(1)
        cal_tasks = []
        b_grid_su2 = [0.1, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0, 2.2, 2.4, 2.6, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 12.0, 16.0, 24.0, 40.0, 80.0]
        b_grid_ab  = [0.1, 0.4, 0.8, 1.0, 1.2, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 40.0, 80.0]
        for L in (2, 4, 8):
            for b in b_grid_su2:
                seed_c += 1; cal_tasks.append((0, L, b, seed_c))
            for b in b_grid_ab:
                seed_c += 1; cal_tasks.append((1, L, b, seed_c))
                if L == 4:
                    seed_c += 1; cal_tasks.append((2, L, b, seed_c))

        rg_res = list(ex.map(run_rg_task, rg_tasks))
        cal_res = list(ex.map(run_calib_task, cal_tasks))
        cal_map = {}
        for gid, L, b, w in cal_res:
            cal_map.setdefault((gid, L), []).append((b, w))
        for k in cal_map:
            cal_map[k].sort()

        def match_plaq(gname, L, w):
            gid = {"SU2": 0, "O2": 1, "U1": 2}[gname]
            pts = cal_map[(gid, L)]
            return interp_b_plaq(w, [p[0] for p in pts], [p[1] for p in pts])

        # Annotate every level with matched-volume b_plaq!
        for r in rg_res:
            for lev in r["levels"]:
                if lev["L"] in (2, 4, 8) and (r["group"] != "U1" or lev["L"] == 4):
                    lev["b_plaq"] = match_plaq(r["group"], lev["L"], lev["plaq"])
        results["part2_sym27"] = {"runs": rg_res}
        print(f"  PART 2 finished in {time.time() - t2:.1f}s")

        # Print Asymptotic 1-Loop Shift Table
        print("\n  --- PART 2A: Asymptotic 1-Loop Binomial sym27 Shift (8^4 -> 4^4, Z_sd^free=5.89975, Z_plaq^free=4.82808) ---")
        print("   b0 | SU2 bSD1 (±se)  |  U1 bSD1 (±se)  |  O2 bSD1 (±se)  | Z_SD(U1) | dB_ren_SD(SU2) | dB_free_SD(SU2/U1) | dB_ren_plq(SU2) | RePB(SU2)")
        Z_sd_f = free_z8["Z_sd_free"]
        for b0 in (4.0, 6.0, 8.0, 12.0, 16.0):
            rs = [x for x in rg_res if x["tag"] == "asymp1" and x["group"] == "SU2" and x["beta"] == b0][0]["levels"][1]
            ru = [x for x in rg_res if x["tag"] == "asymp1" and x["group"] == "U1"  and x["beta"] == b0][0]["levels"][1]
            ro = [x for x in rg_res if x["tag"] == "asymp1" and x["group"] == "O2"  and x["beta"] == b0][0]["levels"][1]
            z_u1 = ru["b_SD"] / b0
            db_ren_sd = b0 * (1.0 - rs["b_SD"] / ru["b_SD"])
            db_fr_s = b0 - rs["b_SD"] / Z_sd_f
            db_fr_u = b0 - ru["b_SD"] / Z_sd_f
            db_ren_plq = b0 * (1.0 - rs["b_plaq"] / ru["b_plaq"])
            print(f"  {b0:4.1f} | {rs['b_SD']:7.3f}±{rs['b_SD_se']:5.3f} | {ru['b_SD']:7.3f}±{ru['b_SD_se']:5.3f} | {ro['b_SD']:7.3f}±{ro['b_SD_se']:5.3f} | {z_u1:8.5f} | {db_ren_sd:+14.4f} | {db_fr_s:+8.4f}/{db_fr_u:+8.4f} | {db_ren_plq:+15.4f} | {rs['RePB']:.5f}")

        # Print 3-Step Crossover Turnover Table
        for grp in ("SU2", "O2"):
            print(f"\n  --- PART 2B: 3-Step Binomial sym27 Crossover Turnover ({grp}, 16^4 -> 8^4 -> 4^4 -> 2^4) ---")
            print("    b0 |            W0 -> W1 -> W2 -> W3 |      bSD0 -> bSD1 -> bSD2 -> bSD3 |   bPlq1 -> bPlq2 -> bPlq3 | RePB(1/2/3) | badV75(1/2/3)")
            for b0 in (2.20, 2.30, 2.50, 2.75, 3.00):
                r = [x for x in rg_res if x["tag"] == "turn3" and x["group"] == grp and x["beta"] == b0][0]
                L0, L1, L2, L3 = r["levels"]
                print(f"  {b0:4.2f} | {L0['plaq']:.3f}->{L1['plaq']:.3f}->{L2['plaq']:.3f}->{L3['plaq']:.3f} | "
                      f"{L0['b_SD']:5.2f}->{L1['b_SD']:5.2f}->{L2['b_SD']:5.2f}->{L3['b_SD']:5.2f} | "
                      f"{L1['b_plaq']:6.2f}->{L2['b_plaq']:6.2f}->{L3['b_plaq']:6.2f} | "
                      f"{L1['RePB']:.2f}/{L2['RePB']:.2f}/{L3['RePB']:.2f} | "
                      f"{L1['bad_v75']:.2f}/{L2['bad_v75']:.2f}/{L3['bad_v75']:.2f}")

        # ==================================================================
        # PART 3: 1-CELL-SHIELDED 4-CUBE [0,3]^4 MONOPOLE-SHIELDING TEST
        # ==================================================================
        t3 = time.time()
        print("\n[PART 3] Running 1-Cell-Shielded [0,3]^4 Monopole-Shielding Contraction Lab (SU2 vs U1 vs O2)...")
        sh_tasks = []
        # Full scan on SU(2) up through b = 2.00!
        for b in (0.90, 1.00, 1.15, 1.30, 1.50, 1.75, 2.00):
            for ext in ("FLAT", "OV_STRESS_1NEG", "DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2", "USTAR"):
                seed_c += 1
                sh_tasks.append(("SU2", b, ext, 500, 24000, 2, 8, seed_c))
        # U(1) & O(2) controls at b in {0.90, 1.00, 1.15, 1.30, 1.50}
        for grp in ("U1", "O2"):
            for b in (0.90, 1.00, 1.15, 1.30, 1.50):
                for ext in ("FLAT", "OV_STRESS_1NEG", "DIRAC_MONOPOLE_SHELL"):
                    seed_c += 1
                    sh_tasks.append((grp, b, ext, 500, 24000, 2, 8, seed_c))
        sh_res = list(ex.map(run_shield_task, sh_tasks))
        results["part3_shield03"] = sh_res
        print(f"  PART 3 finished in {time.time() - t3:.1f}s ({len(sh_res)} runs)")

        print("\n  --- PART 3A: 1-Cell-Shielded [0,3]^4 4D SU(2) a2_ov_link = 3*sig (split-half unbiased / full±se) ---")
        exts3 = ["FLAT", "OV_STRESS_1NEG", "DIRAC_MONOPOLE_SHELL", "MONOPOLE_Q2", "USTAR"]
        print("     b | " + " | ".join(f"{e[:14]:>16s}" for e in exts3))
        for b in (0.90, 1.00, 1.15, 1.30, 1.50, 1.75, 2.00):
            vals = []
            for e in exts3:
                r = [x for x in sh_res if x["group"] == "SU2" and x["beta"] == b and x["ext"] == e][0]
                vals.append(f"{r['a2_split']:6.3f} ({r['a2_ov_link']:5.3f})")
            print(f"  {b:4.2f} | " + " | ".join(f"{v:>16s}" for v in vals))

        print("\n  --- PART 3B: [0,3]^4 Controls — 4D U(1) & 4D O(2) a2_ov_link (split-half unbiased / full) ---")
        for grp in ("U1", "O2"):
            print(f"  Group {grp}:")
            for b in (0.90, 1.00, 1.15, 1.30, 1.50):
                vals = []
                for e in ("FLAT", "OV_STRESS_1NEG", "DIRAC_MONOPOLE_SHELL"):
                    r = [x for x in sh_res if x["group"] == grp and x["beta"] == b and x["ext"] == e][0]
                    vals.append(f"{e[:5]}={r['a2_split']:5.3f}({r['a2_ov_link']:5.3f})")
                print(f"    b={b:4.2f}: " + "  |  ".join(vals))

        # ==================================================================
        # PART 4: DIRECT NON-ABELIAN R_0 = I(X_0; Y | X_1) PROBE ON 8^3 x 8
        # ==================================================================
        t4 = time.time()
        print("\n[PART 4] Running Direct Non-Abelian R_0 = I(X_0; Y | X_1) Probe on 8^3 x 8 (w = 4)...")
        r0_tasks = []
        for gid in (0, 2, 1): # SU(2), U(1), O(2)
            for b in (0.82, 1.00, 1.50, 2.00, 2.30):
                seed_c += 1
                # n_therm_out=80, n_uncond=1600, n_skip_out=2, K_out=40, n_therm_in=25, n_in=140, n_skip_in=2, n_or=2
                r0_tasks.append((gid, b, 80, 1600, 2, 40, 25, 140, 2, 2, seed_c))
        r0_res = list(ex.map(run_r0_task, r0_tasks))
        results["part4_r0_probe"] = r0_res
        print(f"  PART 4 finished in {time.time() - t4:.1f}s ({len(r0_res)} runs)")

        print("\n  --- PART 4: Direct R_0 = I(X_0; Y | X_1) on 8^3 x 8 (w = 4) ---")
        print("  Grp |    b | max_x1_err | E_even rho(U->C)  |  E_odd rho(U->C)  |  L_odd rho(U->C)  | CCA_comm split(U->C) | CCA_full split(U->C) | B_k1_od rho(U->C)")
        for b in (0.82, 1.00, 1.50, 2.00, 2.30):
            for grp in ("SU2", "U1", "O2"):
                r = [x for x in r0_res if x["group"] == grp and x["beta"] == b][0]
                ch = r["channels"]
                # Verify zero-controls strictly!
                assert r["max_x1_err"] < 1e-12, f"X_1 violation {r['max_x1_err']}"
                assert ch["E_2x2"]["var0_cond"] < 1e-22, f"E_2x2 zero control failed: {ch['E_2x2']['var0_cond']}"
                assert ch["L_even"]["var0_cond"] < 1e-22, f"L_even zero control failed: {ch['L_even']['var0_cond']}"
                bk_str = f"{ch['B_k1_od']['rho_uncond']:+.3f}->{ch['B_k1_od']['rho_cond']:+.3f}" if grp == "U1" else "       ---      "
                print(f"  {grp:3s} | {b:4.2f} |  {r['max_x1_err']:.2e}  | "
                      f"{ch['E_even']['rho_uncond']:+.3f}->{ch['E_even']['rho_cond']:+.3f}    | "
                      f"{ch['E_odd']['rho_uncond']:+.3f}->{ch['E_odd']['rho_cond']:+.3f}    | "
                      f"{ch['L_odd']['rho_uncond']:+.3f}->{ch['L_odd']['rho_cond']:+.3f}    | "
                      f"{r['cca_uncond_split_comm']:+.3f} -> {r['cca_cond_split_comm']:+.3f}      | "
                      f"{r['cca_uncond_split_full']:+.3f} -> {r['cca_cond_split_full']:+.3f}      | {bk_str}")

    out_path = os.path.join(BASE_DIR, "wave14_5_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nALL DONE in {time.time() - t0:.1f}s! Wrote {out_path}")

if __name__ == "__main__":
    main()
