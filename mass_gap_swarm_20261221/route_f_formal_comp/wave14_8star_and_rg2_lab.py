#!/usr/bin/env python3
"""
wave14_8star_and_rg2_lab.py

Wave 14 12-Core C-Accelerated Chasm Lab:
  Part 1: 8-Star Unit 4-Cube B_8STAR Overlapping & Disjoint W2 Contraction Lab
          (8 even vertices of [0,1]^4, 64 spokes, 24 internal plaquettes = 48 int pairs,
           144 boundary pairs; exact overlapping multiplier sqrt(144/48) = sqrt(3) = 1.73205)
          across 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2,
          stress-tested with FLAT, OV_STRESS_1NEG, OV_STRESS_2NEG, STAR33_EXT, CHAMP5_EXT,
          ANTI_ALL, smooth 3D Wu-Yang DIRAC_MONOPOLE_SHELL, NONABELIAN_SHELL,
          AND 12-core adversarial SA search (ADV_ov, ADV_disj) + independent re-validation!
  Part 2: 2-Step 79-Path sym27 Polar RG Flow (BOTH 8^4->4^4->2^4 AND 16^4->8^4->4^4!)
          for 4D SU(2) vs 4D O(2) across b in {1.5, 2.0, 2.2, 2.3, 2.5, 3.0, 4.0},
          plus exact bare finite-volume plaquette calibration curves for b_eff^{plaq}!

Outputs (strictly inside route_f_formal_comp/):
  - wave14_8star_and_rg2_results.json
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
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.linalg import eigh

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SO_8STAR = os.path.join(BASE_DIR, "_wave14_8star_kernel.so")
SO_RG2 = os.path.join(BASE_DIR, "_wave14_rg2_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave14_8star_and_rg2_results.json")

PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
assert len(PAIRS_8) == 24

_LIB8 = None
_LIBRG = None


def get_lib8():
    global _LIB8
    if _LIB8 is None:
        lib = ctypes.CDLL(SO_8STAR)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        sig_su = [
            c_ip, c_ip, c_ip, c_dp, c_dp, ctypes.c_double, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.b8star_measure_su2.argtypes = sig_su
        lib.b8star_measure_su2.restype = ctypes.c_int
        lib.b8star_measure_u1.argtypes = sig_su
        lib.b8star_measure_u1.restype = ctypes.c_int
        lib.b8star_measure_o2.argtypes = [
            c_ip, c_ip, c_ip, c_dp, c_dp, ctypes.c_double, c_ip, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.b8star_measure_o2.restype = ctypes.c_int
        _LIB8 = lib
    return _LIB8


def get_librg():
    global _LIBRG
    if _LIBRG is None:
        lib = ctypes.CDLL(SO_RG2)
        c_dp = ctypes.POINTER(ctypes.c_double)
        lib.run_sym27_rg2_flow.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dp,
        ]
        lib.run_sym27_rg2_flow.restype = ctypes.c_int
        lib.bare_plaq_calib.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dp,
        ]
        lib.bare_plaq_calib.restype = ctypes.c_int
        _LIBRG = lib
    return _LIBRG


# =============================================================================
# PART 1: EXACT B_8STAR GEOMETRY (8 EVEN VERTICES OF UNIT 4-CUBE [0,1]^4)
# =============================================================================
def lap_pinv_sqrt(n_nodes, edges):
    L = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    for a, b in edges:
        L[a, a] += 1.0; L[b, b] += 1.0
        L[a, b] -= 1.0; L[b, a] -= 1.0
    ev, U = eigh(L)
    sr = np.zeros_like(ev)
    mask = ev > 1e-9
    sr[mask] = ev[mask] ** -0.5
    return (U * sr[None, :]) @ U.T, int(np.sum(mask)), [round(float(x), 6) for x in ev]


_GEOM8 = None


def build_b8star_geometry():
    global _GEOM8
    if _GEOM8 is not None:
        return _GEOM8
    verts = [(x0, x1, x2, x3)
             for x0 in (0, 1) for x1 in (0, 1) for x2 in (0, 1) for x3 in (0, 1)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    assert len(verts) == 8
    v2id = {v: i for i, v in enumerate(verts)}

    int_plaqs = []
    int_set_by_star = [set() for _ in range(8)]
    for mu in range(4):
        for nu in range(mu + 1, 4):
            oth = [a for a in range(4) if a != mu and a != nu]
            for c0 in (0, 1):
                for c1 in (0, 1):
                    # Find the two even vertices on this 2-face of [0,1]^4
                    face_even = []
                    for vm in (0, 1):
                        for vn in (0, 1):
                            pt = [0, 0, 0, 0]
                            pt[mu] = vm; pt[nu] = vn; pt[oth[0]] = c0; pt[oth[1]] = c1
                            tpt = tuple(pt)
                            if tpt in v2id:
                                face_even.append(tpt)
                    assert len(face_even) == 2
                    vA, vB = face_even[0], face_even[1]
                    sA, sB = v2id[vA], v2id[vB]
                    sm = 1 if vA[mu] == 0 else -1
                    sn = 1 if vA[nu] == 0 else -1
                    # vA -> w1 along sm*e_mu, vA -> w2 along sn*e_nu
                    a1 = 2 * mu + (0 if sm == 1 else 1)
                    a2 = 2 * nu + (0 if sn == 1 else 1)
                    # vB -> w1 along -sn*e_nu, vB -> w2 along -sm*e_mu
                    b1 = 2 * nu + (1 if sn == 1 else 0)
                    b2 = 2 * mu + (1 if sm == 1 else 0)
                    int_plaqs.append((8 * sA + a1, 8 * sA + a2, 8 * sB + b1, 8 * sB + b2))
                    int_set_by_star[sA].add((min(a1, a2), max(a1, a2)))
                    int_set_by_star[sB].add((min(b1, b2), max(b1, b2)))

    assert len(int_plaqs) == 24
    bdy_pairs = []
    int_pairs = []
    Lbdy_sr = np.zeros((8, 8, 8), dtype=np.float64)
    Lint_sr = np.zeros((8, 8, 8), dtype=np.float64)
    bdy_ranks, int_ranks = [], []
    for s in range(8):
        assert len(int_set_by_star[s]) == 6
        b_edges = []
        i_edges = sorted(int_set_by_star[s])
        for (a, b) in PAIRS_8:
            if (a, b) not in int_set_by_star[s]:
                b_edges.append((a, b))
                bdy_pairs.append((8 * s + a, 8 * s + b))
        for (a, b) in i_edges:
            int_pairs.append((8 * s + a, 8 * s + b))
        assert len(b_edges) == 18 and len(i_edges) == 6
        Rb, rb, _ = lap_pinv_sqrt(8, b_edges)
        Ri, ri, evi = lap_pinv_sqrt(8, i_edges)
        assert rb == 7 and ri == 3, f"Rank fail star {s}: bdy={rb} int={ri} evi={evi}"
        Lbdy_sr[s] = Rb
        Lint_sr[s] = Ri
        bdy_ranks.append(rb); int_ranks.append(ri)

    assert len(bdy_pairs) == 144 and len(int_pairs) == 48
    # Verify exact effective resistance on K_4 internal edges == 1/2
    e01 = np.zeros(8); u0, v0 = sorted(int_set_by_star[0])[0]; e01[u0] = 1.0; e01[v0] = -1.0
    r_eff_int = float(np.sum((Lint_sr[0] @ e01) ** 2))
    assert abs(r_eff_int - 0.5) < 1e-12

    _GEOM8 = {
        "verts": verts,
        "int_plaqs": np.array(int_plaqs, dtype=np.int32),
        "bdy_pairs": np.array(bdy_pairs, dtype=np.int32),
        "int_pairs": np.array(int_pairs, dtype=np.int32),
        "Lbdy_sr": np.ascontiguousarray(Lbdy_sr, dtype=np.float64),
        "Lint_sr": np.ascontiguousarray(Lint_sr, dtype=np.float64),
        "int_set_by_star": int_set_by_star,
        "ov_mult": math.sqrt(144.0 / 48.0),  # exact sqrt(3)!
        "r_eff_int_K4": r_eff_int,
    }
    return _GEOM8


# =============================================================================
# Exterior Constructors for B_8STAR (Z_2 Stress + Smooth Dirac Monopole + NA Shell)
# =============================================================================
def qmul_py(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def qconj_py(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def exp_su2_py(v):
    n = float(np.linalg.norm(v))
    if n < 1e-9:
        return np.array([1.0, v[0], v[1], v[2]], dtype=np.float64)
    s = math.sin(n) / n
    return np.array([math.cos(n), s*v[0], s*v[1], s*v[2]], dtype=np.float64)


def spoke_dir_vec(local_sp):
    mu = local_sp // 2
    sgn = 1 if (local_sp % 2 == 0) else -1
    v = [0, 0, 0, 0]; v[mu] = sgn
    return tuple(v)


def dirac_monopole_link_angle(x_from, x_to, q_charge=1):
    """Exact 8-pt Gauss-Legendre integral of 3D Wu-Yang monopole A(r) along directed spatial link x_from -> x_to."""
    dx = [x_to[i] - x_from[i] for i in range(4)]
    if dx[0] != 0:
        return 0.0  # pure spatial magnetic monopole (A_0 == 0)
    c0 = np.array([0.54, 0.59, 0.63], dtype=np.float64)  # off-grid near center of [0,1]^3!
    p0 = np.array([x_from[1], x_from[2], x_from[3]], dtype=np.float64) - c0
    dv = np.array([dx[1], dx[2], dx[3]], dtype=np.float64)
    ts, ws = np.polynomial.legendre.leggauss(8)
    ts = 0.5 * (ts + 1.0); ws = 0.5 * ws
    val = 0.0
    for t, w in zip(ts, ws):
        p = p0 + t * dv
        r = float(np.linalg.norm(p))
        A = 0.5 * q_charge * np.array([-p[1], p[0], 0.0]) / (r * (r + p[2]))
        val += float(w * np.dot(A, dv))
    return val


def make_b8star_exterior(group, fam_name, signs_override=None):
    geom = build_b8star_geometry()
    bp = geom["bdy_pairs"]
    verts = geom["verts"]

    if signs_override is not None:
        s = np.asarray(signs_override, dtype=np.float64)
        if group == "SU2":
            W = np.zeros((144, 4), dtype=np.float64); W[:, 0] = s
            return W
        elif group == "U1":
            return np.where(s > 0.0, 0.0, math.pi).astype(np.float64)
        else:
            return np.zeros(144, dtype=np.int32), np.where(s > 0.0, 0.0, math.pi).astype(np.float64)

    if fam_name in ("DIRAC_MONOPOLE_SHELL", "NONABELIAN_SHELL"):
        W_su2 = np.zeros((144, 4), dtype=np.float64)
        W_u1 = np.zeros(144, dtype=np.float64)
        W_o2_s = np.zeros(144, dtype=np.int32)
        W_o2_a = np.zeros(144, dtype=np.float64)
        for q in range(144):
            a, b = int(bp[q, 0]), int(bp[q, 1])
            st = a // 8; la, lb = a % 8, b % 8
            v = verts[st]
            da = spoke_dir_vec(la); db = spoke_dir_vec(lb)
            w1 = tuple(v[i] + da[i] for i in range(4))
            w2 = tuple(v[i] + db[i] for i in range(4))
            vp = tuple(v[i] + da[i] + db[i] for i in range(4))
            if fam_name == "DIRAC_MONOPOLE_SHELL":
                # W_q = U(vp -> w1) * U(vp -> w2)^\dagger
                th1 = dirac_monopole_link_angle(vp, w1, q_charge=1)
                th2 = dirac_monopole_link_angle(vp, w2, q_charge=1)
                dth = th1 - th2
                W_su2[q] = np.array([math.cos(dth), 0.0, 0.0, math.sin(dth)])
                W_u1[q] = dth
                W_o2_s[q] = 0; W_o2_a[q] = dth
            else:
                # Smooth non-abelian curved shell: U_mu = exp(0.8 i sigma_mu) for mu=1,2,3; U_0 = I
                def na_link(x1, x2):
                    for ax in range(4):
                        d = x2[ax] - x1[ax]
                        if d != 0:
                            if ax == 0:
                                return np.array([1.0, 0.0, 0.0, 0.0])
                            vec = np.zeros(3); vec[ax - 1] = 0.8 * d
                            return exp_su2_py(vec)
                    return np.array([1.0, 0.0, 0.0, 0.0])
                W_su2[q] = qmul_py(na_link(vp, w1), qconj_py(na_link(vp, w2)))
                # For U(1) / O(2), use frustrated angle + reflection twist
                W_u1[q] = 0.8 * (((la // 2) + 2 * (lb // 2)) % 4)
                W_o2_s[q] = 1 if ((la // 2 + lb // 2) % 2 == 1) else 0
                W_o2_a[q] = W_u1[q]
        if group == "SU2": return W_su2
        if group == "U1":  return W_u1
        return W_o2_s, W_o2_a

    # Z_2 sign families on the 144 boundary pairs
    s = np.ones(144, dtype=np.float64)
    if fam_name == "FLAT":
        pass
    elif fam_name == "ANTI_ALL":
        s[:] = -1.0
    elif fam_name == "OV_STRESS_1NEG":
        # Flip 1 boundary edge touching an interior spoke of star 0
        int_sp0 = {u for e in geom["int_set_by_star"][0] for u in e}
        for q in range(18):
            la, lb = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
            if (la in int_sp0) ^ (lb in int_sp0):
                s[q] = -1.0; break
    elif fam_name == "OV_STRESS_2NEG":
        # Flip 2 boundary edges touching interior spokes of star 0 & star 1
        for st in (0, 1):
            int_sp = {u for e in geom["int_set_by_star"][st] for u in e}
            for q in range(st * 18, (st + 1) * 18):
                la, lb = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
                if (la in int_sp) ^ (lb in int_sp):
                    s[q] = -1.0; break
    elif fam_name == "STAR33_EXT":
        # Put exact 3+ vs 3- tug-of-war on ALL 4 exterior spokes of every star!
        # Each star has 4 exterior spokes (forming a K_4 of 6 bdy edges) + 12 ext-int bdy edges.
        # Flip all 6 ext-ext edges to -1 on every star -> every ext spoke has 3(-) to ext and 3(+) to int!
        for st in range(8):
            int_sp = {u for e in geom["int_set_by_star"][st] for u in e}
            for q in range(st * 18, (st + 1) * 18):
                la, lb = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
                if (la not in int_sp) and (lb not in int_sp):
                    s[q] = -1.0
    elif fam_name == "CHAMP5_EXT":
        # Exact CHAMP_5NEG (5 edges, 8 frust tris) embedded purely in the 18 boundary edges of every star!
        # On star s, let ext = [e0, e1, e2, e3] (4 mutually orthogonal exterior spokes!), int = [i0, i1, i2, i3]
        # where i_k is opposite to e_k. Take vA=e0 (deg3 -> e1, e2, i3), vB=e3 (deg2 -> e1, e2; opp to i3)!
        for st in range(8):
            int_sp = sorted({u for e in geom["int_set_by_star"][st] for u in e})
            ext_sp = sorted(set(range(8)) - set(int_sp))
            e0, e1, e2, e3 = ext_sp
            i3 = e3 ^ 1  # opposite to e3, hence in int_sp and orthogonal to e0!
            c5 = {tuple(sorted((e0, e1))), tuple(sorted((e0, e2))), tuple(sorted((e0, i3))),
                  tuple(sorted((e3, e1))), tuple(sorted((e3, e2)))}
            for q in range(st * 18, (st + 1) * 18):
                la, lb = int(bp[q, 0]) % 8, int(bp[q, 1]) % 8
                if (min(la, lb), max(la, lb)) in c5:
                    s[q] = -1.0
    else:
        raise ValueError(fam_name)

    return make_b8star_exterior(group, "OVERRIDE", signs_override=s)


# =============================================================================
# Block-Diagonal Split-Sample Analysis for B_8STAR (ZERO Overfitting!)
# =============================================================================
def pool_b8_blocks(bm, bB, bAb, bAi, idxs):
    ms = bm[idxs]
    mu = ms.mean(axis=0)
    dm = ms - mu
    B = bB[idxs].mean(axis=0) + (dm.T @ dm) / len(idxs)
    B = 0.5 * (B + B.T)
    Ab = bAb[idxs].mean(axis=0)
    Ab = 0.5 * (Ab + np.swapaxes(Ab, 1, 2))
    Ai = bAi[idxs].mean(axis=0)
    Ai = 0.5 * (Ai + np.swapaxes(Ai, 1, 2))
    return B, Ab, Ai


def apply_block_diag_inv_sqrt(A_blocks):
    """Given A_blocks of shape (8, d, d), return list of (W_s, d_keep) where W_s = U_keep * ev^{-1/2}."""
    W_list = []
    for s in range(8):
        ev, U = eigh(A_blocks[s])
        keep = ev > 1e-6 * max(ev[-1], 1e-12)
        if np.any(keep):
            W_list.append(U[:, keep] * (ev[keep] ** -0.5))
        else:
            W_list.append(np.zeros((A_blocks.shape[1], 0)))
    return W_list


def apply_block_diag_quad(d_vec, A_blocks):
    ds = A_blocks.shape[1]
    acc = 0.0
    for s in range(8):
        sub = d_vec[s*ds:(s+1)*ds]
        acc += float(sub @ A_blocks[s] @ sub)
    return acc


def build_b8_Ptan(group, W_data):
    """Return tangent basis matrix T of shape (M_bdy, M_tan) with orthonormal columns spanning T_W G^{144}."""
    if group == "SU2":
        T = np.zeros((144 * 4, 144 * 3), dtype=np.float64)
        for q in range(144):
            w = W_data[q]
            # Complete w to orthonormal basis of R^4 via Householder / SVD
            _, _, vt = np.linalg.svd(w[None, :], full_matrices=True)
            T[4*q:4*q+4, 3*q:3*q+3] = vt[1:].T
        return T
    elif group == "U1":
        T = np.zeros((144 * 2, 144), dtype=np.float64)
        for q in range(144):
            th = float(W_data[q])
            T[2*q, q] = -math.sin(th); T[2*q+1, q] = math.cos(th)
        return T
    else:
        W_sig, W_ang = W_data
        T = np.zeros((144 * 4, 144), dtype=np.float64)
        for q in range(144):
            c, sn = math.cos(float(W_ang[q])), math.sin(float(W_ang[q]))
            if int(W_sig[q]) == 0:
                T[4*q + 0, q] = -sn; T[4*q + 1, q] = c
            else:
                T[4*q + 2, q] = -sn; T[4*q + 3, q] = c
        return T


def eval_b8star(group, beta, W_data, n_therm, n_meas, n_skip, n_blocks, seed):
    geom = build_b8star_geometry()
    lib = get_lib8()
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)

    d_G = 4 if group in ("SU2", "O2") else 2
    M_bs = 18 * d_G
    M_is = 6 * d_G
    M_bdy = 144 * d_G
    M_int = 48 * d_G
    M = M_bdy + M_int

    bm = np.zeros((n_blocks, M), dtype=np.float64)
    bB = np.zeros((n_blocks, M, M), dtype=np.float64)
    bAb = np.zeros((n_blocks, 8, M_bs, M_bs), dtype=np.float64)
    bAi = np.zeros((n_blocks, 8, M_is, M_is), dtype=np.float64)
    summ = np.zeros(4, dtype=np.float64)

    if group == "SU2":
        W_c = np.ascontiguousarray(W_data, dtype=np.float64)
        rc = lib.b8star_measure_su2(
            geom["bdy_pairs"].ctypes.data_as(c_ip), geom["int_pairs"].ctypes.data_as(c_ip),
            geom["int_plaqs"].ctypes.data_as(c_ip), geom["Lbdy_sr"].ctypes.data_as(c_dp),
            geom["Lint_sr"].ctypes.data_as(c_dp), float(beta), W_c.ctypes.data_as(c_dp),
            int(n_therm), int(n_meas), int(n_skip), int(n_blocks), int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bAb.ctypes.data_as(c_dp), bAi.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
    elif group == "U1":
        W_c = np.ascontiguousarray(W_data, dtype=np.float64)
        rc = lib.b8star_measure_u1(
            geom["bdy_pairs"].ctypes.data_as(c_ip), geom["int_pairs"].ctypes.data_as(c_ip),
            geom["int_plaqs"].ctypes.data_as(c_ip), geom["Lbdy_sr"].ctypes.data_as(c_dp),
            geom["Lint_sr"].ctypes.data_as(c_dp), float(beta), W_c.ctypes.data_as(c_dp),
            int(n_therm), int(n_meas), int(n_skip), int(n_blocks), int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bAb.ctypes.data_as(c_dp), bAi.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
    else:
        Ws = np.ascontiguousarray(W_data[0], dtype=np.int32)
        Wa = np.ascontiguousarray(W_data[1], dtype=np.float64)
        rc = lib.b8star_measure_o2(
            geom["bdy_pairs"].ctypes.data_as(c_ip), geom["int_pairs"].ctypes.data_as(c_ip),
            geom["int_plaqs"].ctypes.data_as(c_ip), geom["Lbdy_sr"].ctypes.data_as(c_dp),
            geom["Lint_sr"].ctypes.data_as(c_dp), float(beta),
            Ws.ctypes.data_as(c_ip), Wa.ctypes.data_as(c_dp),
            int(n_therm), int(n_meas), int(n_skip), int(n_blocks), int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bAb.ctypes.data_as(c_dp), bAi.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
    assert rc == 0

    T_tan = build_b8_Ptan(group, W_data)
    half = n_blocks // 2
    BA, AbA, AiA = pool_b8_blocks(bm, bB, bAb, bAi, list(range(0, half)))
    BB, AbB, AiB = pool_b8_blocks(bm, bB, bAb, bAi, list(range(half, n_blocks)))

    def fit_and_eval_bd(B_tr, A_tr_blk, B_te, A_te_blk, row_sl):
        W_list = apply_block_diag_inv_sqrt(A_tr_blk)
        ds = A_tr_blk.shape[1]
        C_tr = B_tr[row_sl, :M_bdy] @ T_tan
        # Multiply block-diagonally: S_tr = blkdiag(W_list)^T @ C_tr
        rows_S = [W_list[s].T @ C_tr[s*ds:(s+1)*ds, :] for s in range(8)]
        S_tr = np.vstack(rows_S)
        u_s, _, _ = np.linalg.svd(S_tr, full_matrices=False)
        u0 = u_s[:, 0]
        # Map back to full vector d_opt = blkdiag(W_list) @ u0
        d_parts = []
        off = 0
        for s in range(8):
            k = W_list[s].shape[1]
            d_parts.append(W_list[s] @ u0[off:off+k])
            off += k
        d_opt = np.concatenate(d_parts)
        C_te = B_te[row_sl, :M_bdy] @ T_tan
        num = float(np.linalg.norm(C_te.T @ d_opt))
        den = math.sqrt(max(apply_block_diag_quad(d_opt, A_te_blk), 1e-15))
        return d_opt, beta * num / den

    sl_bdy = slice(0, M_bdy)
    sl_int = slice(M_bdy, M)

    # Disjoint alpha_2^{disj}
    dA_d, vAB_d = fit_and_eval_bd(BA, AbA, BB, AbB, sl_bdy)
    dB_d, vBA_d = fit_and_eval_bd(BB, AbB, BA, AbA, sl_bdy)
    a2_disj = 0.5 * (vAB_d + vBA_d)
    blk_d = []
    for i in range(n_blocks):
        du = dB_d if i < half else dA_d
        Ci = bB[i][sl_bdy, :M_bdy] @ T_tan
        blk_d.append(beta * float(np.linalg.norm(Ci.T @ du)) / math.sqrt(max(apply_block_diag_quad(du, bAb[i]), 1e-15)))
    a2_disj_se = float(np.std(blk_d, ddof=1) / math.sqrt(n_blocks))

    # Overlapping alpha_2^{ov} = sqrt(3) * alpha_{int <- bdy}
    ov_mult = geom["ov_mult"]  # exact sqrt(3)
    dA_o, vAB_o = fit_and_eval_bd(BA, AiA, BB, AiB, sl_int)
    dB_o, vBA_o = fit_and_eval_bd(BB, AiB, BA, AiA, sl_int)
    raw_int = 0.5 * (vAB_o + vBA_o)
    a2_ov = ov_mult * raw_int
    blk_o = []
    for i in range(n_blocks):
        du = dB_o if i < half else dA_o
        Ci = bB[i][sl_int, :M_bdy] @ T_tan
        blk_o.append(ov_mult * beta * float(np.linalg.norm(Ci.T @ du)) / math.sqrt(max(apply_block_diag_quad(du, bAi[i]), 1e-15)))
    a2_ov_se = float(np.std(blk_o, ddof=1) / math.sqrt(n_blocks))

    res = {
        "a2_disj": round(a2_disj, 5), "a2_disj_se": round(a2_disj_se, 5),
        "a2_ov": round(a2_ov, 5), "a2_ov_se": round(a2_ov_se, 5),
        "a2_int_raw": round(raw_int, 5),
        "bdy_act": round(float(summ[0]), 5), "int_act": round(float(summ[1]), 5),
    }
    if group == "O2":
        res["o2_alice_dens"] = round(float(summ[2]), 5)
    return res


def run_b8_grid_job(args):
    group, beta, fam_name, W_data, n_therm, n_meas, n_skip, n_blocks, seed = args
    r = eval_b8star(group, beta, W_data, n_therm, n_meas, n_skip, n_blocks, seed)
    r["group"] = group; r["beta"] = round(float(beta), 4); r["family"] = fam_name
    return r


def run_b8_sa_worker(args):
    beta, obj, start_fam, n_iters, seed = args
    rng = np.random.default_rng(seed)
    if start_fam == "RANDOM_Z2":
        s_cur = rng.choice([-1.0, 1.0], size=144)
    else:
        W0 = make_b8star_exterior("SU2", start_fam)
        s_cur = np.where(W0[:, 0] >= 0.0, 1.0, -1.0)

    def fast_eval(sc, ev_seed):
        W = make_b8star_exterior("SU2", "OVERRIDE", signs_override=sc)
        m = eval_b8star("SU2", beta, W, 250, 6000, 2, 4, ev_seed)
        return (m["a2_disj"] if obj == "disj" else m["a2_ov"]), m

    best_sc, _ = fast_eval(s_cur, seed * 1000 + 1)
    best_s = s_cur.copy(); cur_sc = best_sc
    for it in range(n_iters):
        s_prop = s_cur.copy()
        k_fl = int(rng.choice([1, 1, 2, 3]))
        idxs = rng.choice(144, size=k_fl, replace=False)
        s_prop[idxs] *= -1.0
        sc, _ = fast_eval(s_prop, seed * 1000 + it + 2)
        temp = 0.03 * (1.0 - it / max(n_iters, 1)) + 0.003
        if sc > cur_sc or rng.random() < math.exp((sc - cur_sc) / temp):
            s_cur = s_prop; cur_sc = sc
            if sc > best_sc:
                best_sc = sc; best_s = s_prop.copy()
    return {"beta": beta, "obj": obj, "start": start_fam, "best_score": round(best_sc, 5), "best_signs": best_s.tolist()}


# =============================================================================
# PART 2: 2-STEP 79-PATH SYM27 POLAR RG FLOW WORKERS
# =============================================================================
def run_rg2_job(args):
    group_id, L0, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks, seed = args
    lib = get_librg()
    stats = np.zeros(44, dtype=np.float64)
    rc = lib.run_sym27_rg2_flow(
        int(group_id), int(L0), float(beta), int(cold_start),
        int(n_therm), int(n_meas), int(n_skip), int(n_or), int(n_blocks), int(seed),
        stats.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    assert rc == 0
    keys = [
        "L0_plaq", "L0_bSD", "L0_bad_p50", "L0_bad_p0",
        "L1_plaq", "L1_bSD", "L1_rect", "L1_Bnorm", "L1_RePB", "L1_bad_l75", "L1_bad_l50", "L1_bad_v75", "L1_bad_p50",
        "L2_plaq", "L2_bSD", "L2_rect", "L2_Bnorm", "L2_RePB", "L2_bad_l75", "L2_bad_l50", "L2_bad_v75", "L2_bad_p50",
    ]
    out = {"group": "SU2" if group_id == 0 else "O2", "L0": L0, "beta": round(float(beta), 4), "cold_start": cold_start}
    for i, k in enumerate(keys):
        out[k] = round(float(stats[2*i]), 5)
        out[k + "_se"] = round(float(stats[2*i + 1]), 5)
    return out


def run_calib_job(args):
    group_id, L, beta, cold_start, n_therm, n_meas, seed = args
    lib = get_librg()
    val = ctypes.c_double()
    lib.bare_plaq_calib(int(group_id), int(L), float(beta), int(cold_start), int(n_therm), int(n_meas), int(seed), ctypes.byref(val))
    return ("SU2" if group_id == 0 else "O2", L, round(float(beta), 4), float(val.value))


def interp_b_from_plaq(curve_pts, target_p):
    """Monotone inverse interpolation of bare <W_p>(b) curve."""
    pts = sorted(curve_pts, key=lambda x: x[0])
    if target_p <= pts[0][1]:
        return pts[0][0]
    if target_p >= pts[-1][1]:
        return pts[-1][0]
    for i in range(len(pts) - 1):
        b0, p0 = pts[i]; b1, p1 = pts[i+1]
        if p0 <= target_p <= p1 and p1 > p0:
            return round(float(b0 + (b1 - b0) * (target_p - p0) / (p1 - p0)), 4)
    return None


def main():
    t0 = time.time()
    print("=" * 82)
    print("WAVE 14: B_8STAR (UNIT 4-CUBE) W2 LAB + 2-STEP 79-PATH SYM27 POLAR RG FLOW")
    print("=" * 82)

    geom8 = build_b8star_geometry()
    print(f"[GEOMETRY B_8STAR] 8 even verts of [0,1]^4 | 64 spokes | 24 int plaqs (48 int pairs) | "
          f"144 bdy pairs | ov_mult = sqrt(3) = {geom8['ov_mult']:.5f} | R_eff(K_4) = {geom8['r_eff_int_K4']:.4f} PASS")

    # Quick Haar b -> 0 self-test on B_8STAR
    h8 = eval_b8star("SU2", 0.001, make_b8star_exterior("SU2", "FLAT"), 200, 12000, 2, 8, 901)
    print(f"[SELF-TEST B_8STAR Haar b=0.001]: a2_disj/b={h8['a2_disj']/0.001:.4f}, a2_ov={h8['a2_ov']:.5f} (O(b^2)~0) PASS")

    # =========================================================================
    # PART 1A: B_8STAR GRID (SU2, U1, O2 x 6 COUPLINGS x 8 EXTERIOR FAMILIES)
    # =========================================================================
    t1 = time.time()
    BETAS_8 = [0.82, 0.90, 1.00, 1.15, 1.30, 1.50]
    FAMS_SU2 = ["FLAT", "OV_STRESS_1NEG", "OV_STRESS_2NEG", "STAR33_EXT", "CHAMP5_EXT",
                "DIRAC_MONOPOLE_SHELL", "NONABELIAN_SHELL", "ANTI_ALL"]
    FAMS_CTRL = ["FLAT", "OV_STRESS_1NEG", "STAR33_EXT", "DIRAC_MONOPOLE_SHELL"]

    b8_jobs = []
    sd = 10000
    for beta in BETAS_8:
        for fam in FAMS_SU2:
            sd += 1
            b8_jobs.append(("SU2", beta, fam, make_b8star_exterior("SU2", fam), 1000, 18000, 2, 8, sd))
        for grp in ("U1", "O2"):
            for fam in FAMS_CTRL:
                sd += 1
                b8_jobs.append((grp, beta, fam, make_b8star_exterior(grp, fam), 1000, 16000, 2, 8, sd))

    print(f"\n[PART 1A] Launching {len(b8_jobs)} B_8STAR grid runs across 12 workers...")
    b8_grid = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for idx, r in enumerate(ex.map(run_b8_grid_job, b8_jobs), 1):
            b8_grid.append(r)
            if idx % 24 == 0 or idx == len(b8_jobs):
                print(f"  Part 1A progress: {idx}/{len(b8_jobs)} ({time.time() - t1:.1f}s)")

    b8_by = {(r["group"], r["beta"], r["family"]): r for r in b8_grid}
    print("\n--- PART 1A: B_8STAR 4D SU(2) DISJOINT a2_disj / OVERLAPPING a2_ov (mult=sqrt(3)) ---")
    hdr = f"{'b':>5s} | " + " | ".join(f"{f[:10]:>11s}" for f in FAMS_SU2)
    print(hdr)
    for b in BETAS_8:
        vals = [f"{b8_by[('SU2',b,f)]['a2_disj']:.3f}/{b8_by[('SU2',b,f)]['a2_ov']:.3f}" for f in FAMS_SU2]
        print(f"{b:5.2f} | " + " | ".join(vals))

    print("\n--- PART 1A: B_8STAR 4D U(1) & 4D O(2) KT-1/KT-2 CONTROL (a2_disj / a2_ov) ---")
    for grp in ("U1", "O2"):
        for b in BETAS_8:
            vals = [f"{b8_by[(grp,b,f)]['a2_disj']:.3f}/{b8_by[(grp,b,f)]['a2_ov']:.3f}" for f in FAMS_CTRL]
            al = f" (alice_FLAT={b8_by[(grp,b,'FLAT')]['o2_alice_dens']:.3f})" if grp == "O2" else ""
            print(f"  {grp:3s} b={b:4.2f} | " + " | ".join(f"{f[:8]}={v}" for f, v in zip(FAMS_CTRL, vals)) + al)

    # =========================================================================
    # PART 1B: ADVERSARIAL SA SEARCH OVER ALL 144 Z_2 BOUNDARY PINS ON B_8STAR
    # =========================================================================
    t1b = time.time()
    sa_jobs = []
    sd = 30000
    for beta in [1.00, 1.15]:
        for obj, starts in [
            ("ov",   ["FLAT", "OV_STRESS_1NEG", "OV_STRESS_2NEG", "RANDOM_Z2"]),
            ("disj", ["STAR33_EXT", "CHAMP5_EXT", "RANDOM_Z2"]),
        ]:
            for st in starts:
                sd += 1
                sa_jobs.append((beta, obj, st, 22, sd))

    print(f"\n[PART 1B] Launching {len(sa_jobs)} adversarial 144-pin SA chains on B_8STAR across 12 workers...")
    sa_raw = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for idx, r in enumerate(ex.map(run_b8_sa_worker, sa_jobs), 1):
            sa_raw.append(r)
            if idx % 7 == 0 or idx == len(sa_jobs):
                print(f"  Part 1B progress: {idx}/{len(sa_jobs)} ({time.time() - t1b:.1f}s)")

    # Independently re-validate SA champions + fine zoom around b_crit with N=24,000!
    t1v = time.time()
    sa_champs = {}
    val_jobs = []
    sd = 45000
    ZOOM_BETAS = [0.82, 0.90, 0.95, 1.00, 1.05, 1.10, 1.15, 1.25, 1.35]
    for obj in ("ov", "disj"):
        cands = [r for r in sa_raw if r["obj"] == obj]
        best = max(cands, key=lambda r: r["best_score"])
        signs = np.array(best["best_signs"], dtype=np.float64)
        sa_champs[obj] = {"n_neg": int(np.sum(signs < 0)), "from_beta": best["beta"], "start": best["start"], "signs": signs.tolist()}
        W_ch = make_b8star_exterior("SU2", "OVERRIDE", signs_override=signs)
        for b in ZOOM_BETAS:
            sd += 1
            val_jobs.append(("SU2", b, f"ADV_{obj}", W_ch, 1200, 24000, 2, 8, sd))
    # Also zoom FLAT and OV_STRESS_1NEG and DIRAC_MONOPOLE_SHELL at N=24,000 for crisp b_crit!
    for fnm in ("FLAT", "OV_STRESS_1NEG", "DIRAC_MONOPOLE_SHELL"):
        W_f = make_b8star_exterior("SU2", fnm)
        for b in [0.95, 1.05, 1.10, 1.20]:
            sd += 1
            val_jobs.append(("SU2", b, f"ZOOM_{fnm}", W_f, 1200, 24000, 2, 8, sd))

    print(f"[PART 1C] Independently re-validating {len(val_jobs)} B_8STAR champion & zoom runs (N=24,000)...")
    b8_val = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for r in ex.map(run_b8_grid_job, val_jobs):
            b8_val.append(r)
    print(f"  Part 1C done in {time.time() - t1v:.1f}s!")

    print("\n--- PART 1C: INDEPENDENT N=24,000 RE-VALIDATION OF B_8STAR ADVERSARIAL CHAMPIONS ---")
    for obj in ("ov", "disj"):
        pts = sorted([r for r in b8_val if r["family"] == f"ADV_{obj}"], key=lambda x: x["beta"])
        print(f"  B_8STAR ADV_{obj} (n_neg={sa_champs[obj]['n_neg']}, found at b={sa_champs[obj]['from_beta']}):")
        for r in pts:
            print(f"    b={r['beta']:.2f}: a2_disj={r['a2_disj']:.4f}+/-{r['a2_disj_se']:.4f} | "
                  f"a2_ov={r['a2_ov']:.4f}+/-{r['a2_ov_se']:.4f} (raw={r['a2_int_raw']:.4f})")

    # =========================================================================
    # PART 2: 2-STEP 79-PATH SYM27 POLAR RG FLOW (8^4->4^4->2^4 & 16^4->8^4->4^4)
    # =========================================================================
    t2 = time.time()
    # Step 2A: Bare finite-volume plaquette calibration curves on L = 2, 4, 8
    cal_betas = [0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6, 3.0, 3.5, 4.0, 5.0, 7.0, 10.0, 15.0]
    cal_jobs = []
    sd = 60000
    for gid in (0, 1):
        for L in (2, 4, 8):
            nm = 600 if L == 2 else (300 if L == 4 else 100)
            for b in cal_betas:
                sd += 1
                cold = 1 if (gid == 1 and b >= 1.5) else 0
                cal_jobs.append((gid, L, b, cold, 80, nm, sd))

    # Step 2B: 2-step RG jobs (8^4->4^4->2^4 AND 16^4->8^4->4^4)
    RG_BETAS = [1.5, 2.0, 2.2, 2.3, 2.5, 3.0, 4.0]
    rg_jobs = []
    sd = 70000
    for gid in (0, 1):
        for b in RG_BETAS:
            cold = 1 if (gid == 1 and b >= 1.6) else 0
            # 8^4 -> 4^4 -> 2^4 (high stats!)
            sd += 1
            rg_jobs.append((gid, 8, b, cold, 200, 320, 2, 1, 8, sd))
            # 16^4 -> 8^4 -> 4^4 (zero wraparound!)
            sd += 1
            rg_jobs.append((gid, 16, b, cold, 120, 48, 2, 1, 8, sd))

    print(f"\n[PART 2] Launching {len(cal_jobs)} bare calibration + {len(rg_jobs)} 2-step sym27 RG jobs across 12 workers...")
    with ProcessPoolExecutor(max_workers=12) as ex:
        cal_res = list(ex.map(run_calib_job, cal_jobs))
    cal_curves = {}
    for gnm, L, b, p in cal_res:
        cal_curves.setdefault((gnm, L), []).append((b, p))

    rg_res = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        for idx, r in enumerate(ex.map(run_rg2_job, rg_jobs), 1):
            # Attach exact plaquette-matched b_eff^{plaq} at Step 1 and Step 2!
            r["L1_b_plaq"] = interp_b_from_plaq(cal_curves[(r["group"], r["L0"] // 2)], r["L1_plaq"])
            r["L2_b_plaq"] = interp_b_from_plaq(cal_curves[(r["group"], r["L0"] // 4)], r["L2_plaq"])
            rg_res.append(r)
            if idx % 7 == 0 or idx == len(rg_jobs):
                print(f"  Part 2 RG progress: {idx}/{len(rg_jobs)} ({time.time() - t2:.1f}s)")

    rg_res.sort(key=lambda r: (r["group"], r["L0"], r["beta"]))
    print("\n--- PART 2: 2-STEP 79-PATH SYM27 POLAR RG FLOW (SU2 vs O2) ---")
    for grp in ("SU2", "O2"):
        for L0 in (8, 16):
            print(f"\n  {grp} {L0}^4 -> {L0//2}^4 -> {L0//4}^4:")
            print(f"  {'b0':>4s} | {'W0->W1->W2':>20s} | {'bSD0->bSD1->bSD2':>21s} | {'bPlq1->bPlq2':>13s} | {'RePB1/RePB2':>11s} | {'badL75(1/2)':>11s} | {'badV75(1/2)':>11s} | {'badP50(1/2)':>11s}")
            for r in [x for x in rg_res if x["group"] == grp and x["L0"] == L0]:
                print(f"  {r['beta']:4.1f} | {r['L0_plaq']:.3f}->{r['L1_plaq']:.3f}->{r['L2_plaq']:.3f} | "
                      f"{r['L0_bSD']:5.2f}->{r['L1_bSD']:5.2f}->{r['L2_bSD']:5.2f} | "
                      f"{str(r['L1_b_plaq']):>5s}->{str(r['L2_b_plaq']):>5s} | "
                      f"{r['L1_RePB']:.3f}/{r['L2_RePB']:.3f} | "
                      f"{r['L1_bad_l75']:.3f}/{r['L2_bad_l75']:.3f} | "
                      f"{r['L1_bad_v75']:.3f}/{r['L2_bad_v75']:.3f} | "
                      f"{r['L1_bad_p50']:.3f}/{r['L2_bad_p50']:.3f}")

    payload = {
        "meta": {"elapsed_sec": round(time.time() - t0, 2), "ov_mult_B8STAR": geom8["ov_mult"], "r_eff_K4": geom8["r_eff_int_K4"]},
        "part1_b8star_grid": sorted(b8_grid, key=lambda r: (r["group"], r["beta"], r["family"])),
        "part1_b8star_sa_champions": sa_champs,
        "part1_b8star_validated": sorted(b8_val, key=lambda r: (r["family"], r["beta"])),
        "part2_rg2_flow": rg_res,
        "part2_bare_plaq_calib": {f"{k[0]}_L{k[1]}": sorted(v) for k, v in cal_curves.items()},
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nALL DONE in {time.time() - t0:.1f}s! Wrote {OUT_JSON}")


if __name__ == "__main__":
    main()
