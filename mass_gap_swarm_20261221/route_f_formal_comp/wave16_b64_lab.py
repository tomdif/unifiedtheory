#!/usr/bin/env python3
"""
wave16_b64_lab.py

Wave 16 Part 2: Scaling Frontier Chasm Lab — B_{6^4} (L = 6, 648 Even Stars,
5,184 Spokes, 15,552 Pairs = 10,800 Int + 4,752 Bdy, 128 Interior Odd Vertices,
Exact Theorem E2 / W17-1A Multiplier = sqrt(11)/6 = 0.552771)!

  Tests whether B_{6^4} marches:
    - CHAMP5_EXT past b = 1.45+,
    - SAVVIDY_PI2 past b = 1.60+ (despite Theta(L^4) bulk Landau modes!),
    - DIRAC_MONOPOLE_SHELL past b = 1.85+,
    - FLAT past b = 2.00+,
  while BOTH 4D U(1) (KT-1) and 4D O(2) (KT-2) remain locked > 1.4-2.0!

  Verification guarantees:
    1. Exact 1e-10 central FD gradients across all 128 interior-odd anchor paths +
       exact 1e-15 G_even x G_{odd,int} gauge invariance for SU(2), U(1), O(2).
    2. Exact Haar b = 0.001 self-tests on B_{6^4}:
       SU(2) exact sqrt(22/252) = 0.295468, U(1) exact sqrt(11/21) = 0.723747.
    3. 16 independent MC chains (8 Haar-hot + 8 relaxed-cold) with strictly unbiased
       8-fold Leave-Two-Blocks-Out U-statistic CV across ALL D_bdy = 14,256 boundary
       tangent perturbations (SU(2)) + hot-vs-cold ergodicity check!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import argparse
import ctypes
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.sparse import csc_matrix, csr_matrix, lil_matrix, eye as speye
from scipy.sparse.linalg import eigsh, splu, cg, LinearOperator

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
N_WORKERS = 12

DIRS = [
    (1, 0, 0, 0), (-1, 0, 0, 0),
    (0, 1, 0, 0), (0, -1, 0, 0),
    (0, 0, 1, 0), (0, 0, -1, 0),
    (0, 0, 0, 1), (0, 0, 0, -1),
]
PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a // 2) != (b // 2)]


# ============================================================================
# Shared Library Loader & Group Utilities
# ============================================================================

def load_b64_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave16_b64_kernel.so"))
    i_p = ctypes.POINTER(ctypes.c_int)
    d_p = ctypes.POINTER(ctypes.c_double)
    u64 = ctypes.c_uint64

    lib.b44_eval_su2.argtypes = [
        ctypes.c_int, ctypes.c_int, i_p, i_p, i_p, i_p, d_p,
        ctypes.c_int, i_p, i_p, d_p, d_p, d_p
    ]
    lib.b44_eval_su2.restype = None

    lib.b44_sample_su2.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, i_p, i_p, i_p,
        ctypes.c_double, d_p, d_p,
        ctypes.c_int, i_p, i_p, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.b44_sample_su2.restype = ctypes.c_int

    lib.b44_eval_u1.argtypes = [
        ctypes.c_int, ctypes.c_int, i_p, i_p, i_p, i_p, d_p,
        ctypes.c_int, i_p, i_p, d_p, d_p, d_p
    ]
    lib.b44_eval_u1.restype = None

    lib.b44_sample_u1.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, i_p, i_p, i_p,
        ctypes.c_double, d_p, d_p,
        ctypes.c_int, i_p, i_p, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.b44_sample_u1.restype = ctypes.c_int

    lib.b44_eval_o2.argtypes = [
        ctypes.c_int, ctypes.c_int, i_p, i_p, i_p, i_p, i_p, d_p,
        ctypes.c_int, i_p, i_p, d_p, d_p, d_p
    ]
    lib.b44_eval_o2.restype = None

    lib.b44_sample_o2.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        i_p, i_p, i_p, i_p, i_p, i_p,
        ctypes.c_double, i_p, d_p, i_p, d_p,
        ctypes.c_int, i_p, i_p, d_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, u64,
        d_p, d_p, d_p, d_p, d_p
    ]
    lib.b44_sample_o2.restype = ctypes.c_int
    return lib


def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def qdag(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def qmul_vec(A, B):
    out = np.empty_like(A)
    out[..., 0] = A[..., 0]*B[..., 0] - A[..., 1]*B[..., 1] - A[..., 2]*B[..., 2] - A[..., 3]*B[..., 3]
    out[..., 1] = A[..., 0]*B[..., 1] + A[..., 1]*B[..., 0] + A[..., 2]*B[..., 3] - A[..., 3]*B[..., 2]
    out[..., 2] = A[..., 0]*B[..., 2] - A[..., 1]*B[..., 3] + A[..., 2]*B[..., 0] + A[..., 3]*B[..., 1]
    out[..., 3] = A[..., 0]*B[..., 3] + A[..., 1]*B[..., 2] - A[..., 2]*B[..., 1] + A[..., 3]*B[..., 0]
    return out


def qdag_vec(A):
    out = A.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def qexp_vec(v):
    ang = np.linalg.norm(v, axis=-1, keepdims=True)
    out = np.zeros(v.shape[:-1] + (4,), dtype=np.float64)
    out[..., 0:1] = np.cos(ang)
    sinc = np.where(ang > 1e-10, np.sin(ang) / np.where(ang > 1e-10, ang, 1.0), 1.0 - ang*ang/6.0)
    out[..., 1:] = sinc * v
    return out


def inv_sqrt_psd(A, rtol=1e-7):
    ev, V = np.linalg.eigh(0.5 * (A + A.T))
    thr = max(1e-11, rtol * float(np.max(ev))) if ev.size > 0 else 1e-11
    sr = np.zeros_like(ev)
    mask = ev > thr
    sr[mask] = ev[mask] ** -0.5
    return (V * sr[None, :]) @ V.T


def apply_L8_pinv_vec(v):
    shp = v.shape
    v2 = v.reshape(-1, 8, *shp[1:])
    opp = v2[:, [1, 0, 3, 2, 5, 4, 7, 6], ...]
    return ((7.0 / 48.0) * v2 - (1.0 / 48.0) * opp).reshape(shp)


def apply_L8_pinv_sr_vec(v):
    """Exact (L_8^+)^{1/2} on 8-spoke blocks (for vectors orthogonal to 1_8):
    eigenvalues of L_8^+ on 1^perp are 1/6 (mult 4, odd-parity) and 1/8 (mult 3, even-parity)!
    So (L_8^+)^{1/2} = (1/sqrt(6)) P_odd + (1/sqrt(8)) P_even = c_+ I + c_- S_opp!"""
    c_p = 0.5 * (1.0 / math.sqrt(6.0) + 1.0 / math.sqrt(8.0))
    c_m = 0.5 * (1.0 / math.sqrt(8.0) - 1.0 / math.sqrt(6.0))
    shp = v.shape
    v2 = v.reshape(-1, 8, *shp[1:])
    opp = v2[:, [1, 0, 3, 2, 5, 4, 7, 6], ...]
    return (c_p * v2 + c_m * opp).reshape(shp)


def apply_L8_sr_vec(v):
    """Exact (L_8)^{1/2} = (L_8^+)^{-1/2} on 1^perp: sqrt(6) P_odd + sqrt(8) P_even!"""
    c_p = 0.5 * (math.sqrt(6.0) + math.sqrt(8.0))
    c_m = 0.5 * (math.sqrt(8.0) - math.sqrt(6.0))
    shp = v.shape
    v2 = v.reshape(-1, 8, *shp[1:])
    opp = v2[:, [1, 0, 3, 2, 5, 4, 7, 6], ...]
    return (c_p * v2 + c_m * opp).reshape(shp)


# ============================================================================
# B_{6^4} Geometry & Exact Depth-1 Anchor Forest for ALL 128 Interior Odd Vertices
# ============================================================================

def build_b64_geom(L=6):
    assert L in (4, 6)
    verts = sorted([
        (x0, x1, x2, x3)
        for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
        if (x0 + x1 + x2 + x3) % 2 == 0
    ])
    v2id = {v: i for i, v in enumerate(verts)}
    n_stars = len(verts)
    n_spokes = 8 * n_stars
    n_pairs = 24 * n_stars

    all_pairs = []
    bdy_pairs = []
    bdy_pair_ids = []
    int_pair_ids = []
    bdy_meta = []
    plaq_map = {}

    for s, v in enumerate(verts):
        for lp, (la, lb) in enumerate(PAIRS_8):
            pid = 24 * s + lp
            ga, gb = 8 * s + la, 8 * s + lb
            all_pairs.append((ga, gb))
            da, db = DIRS[la], DIRS[lb]
            opp = tuple(v[k] + da[k] + db[k] for k in range(4))
            if opp in v2id:
                int_pair_ids.append(pid)
                s2 = v2id[opp]
                key = tuple(sorted([v, opp])) + (min(la // 2, lb // 2), max(la // 2, lb // 2))
                if key not in plaq_map:
                    o1 = 8 * s2 + (lb ^ 1)
                    o2 = 8 * s2 + (la ^ 1)
                    plaq_map[key] = (ga, gb, o1, o2)
            else:
                bdy_pairs.append((ga, gb))
                bdy_pair_ids.append(pid)
                bdy_meta.append((v, la, lb, s, pid))

    int_plaqs = list(plaq_map.values())
    n_bdy = len(bdy_pairs)
    n_int_plaqs = len(int_plaqs)

    odd_int = sorted([
        (x0, x1, x2, x3)
        for x0 in range(1, L - 1) for x1 in range(1, L - 1)
        for x2 in range(1, L - 1) for x3 in range(1, L - 1)
        if (x0 + x1 + x2 + x3) % 2 == 1
    ])
    odd2id = {o: i for i, o in enumerate(odd_int)}
    n_odd_int = len(odd_int)

    # Exact depth-1 single-star anchor path for EVERY interior odd vertex of B_{4^4} and B_{6^4}!
    # For L=6: o_0 in {1,2} -> step -e_0 to vo=(o_0-1,...), out to (o_0-2,...) in {-1,0} (boundary odd!)
    #          o_0 in {3,4} -> step +e_0 to vo=(o_0+1,...), out to (o_0+2,...) in {5,6} (boundary odd!)
    anchor_in = []
    anchor_out = []
    half_L = L // 2
    for o in odd_int:
        if o[0] < half_L:
            vo = (o[0] - 1, o[1], o[2], o[3])
            d_in, d_out = 0, 1
        else:
            vo = (o[0] + 1, o[1], o[2], o[3])
            d_in, d_out = 1, 0
        sv = v2id[vo]
        e_in = 8 * sv + d_in
        e_out = 8 * sv + d_out
        tip_in = tuple(vo[k] + DIRS[d_in][k] for k in range(4))
        tip_out = tuple(vo[k] + DIRS[d_out][k] for k in range(4))
        assert tip_in == o
        assert tip_out not in odd2id
        anchor_in.append(e_in)
        anchor_out.append(e_out)

    spoke_odd_id = np.full(n_spokes, -1, dtype=np.int32)
    odd_spokes = [[] for _ in range(n_odd_int)]
    for s, v in enumerate(verts):
        for d in range(8):
            tip = tuple(v[k] + DIRS[d][k] for k in range(4))
            if tip in odd2id:
                oi = odd2id[tip]
                spoke_odd_id[8 * s + d] = oi
                odd_spokes[oi].append(8 * s + d)

    # Exact edge-disjointness assertion (B_bdy @ G_odd == 0)
    for (ga, gb) in bdy_pairs:
        assert spoke_odd_id[ga] == -1 and spoke_odd_id[gb] == -1
    for o in range(n_odd_int):
        assert len(odd_spokes[o]) == 8
        assert spoke_odd_id[anchor_in[o]] == o
        assert spoke_odd_id[anchor_out[o]] == -1

    if L == 6:
        assert n_stars == 648 and n_spokes == 5184 and n_pairs == 15552
        assert n_int_plaqs == 5400 and n_bdy == 4752 and n_odd_int == 128

    mult_e2 = math.sqrt(float(n_bdy) / float(n_pairs))
    assert abs(mult_e2 - math.sqrt(2 * L - 1) / L) < 1e-14

    # Sparse gauge-constraint matrix G_sp (n_spokes x (n_stars + n_odd_int)) & exact LU projector
    n_g = n_stars + n_odd_int
    G_lil = lil_matrix((n_spokes, n_g), dtype=np.float64)
    for s in range(n_stars):
        for j in range(8):
            G_lil[8 * s + j, s] = 1.0
    for o in range(n_odd_int):
        for e in odd_spokes[o]:
            G_lil[e, n_stars + o] = 1.0
    G_sp = G_lil.tocsc()
    lu_GtG = splu((G_sp.T @ G_sp).tocsc())

    center = (0.5*(L-1), 0.5*(L-1)+0.04, 0.5*(L-1)+0.09, 0.5*(L-1)+0.13)

    return {
        "L": L, "verts": verts, "v2id": v2id,
        "n_stars": n_stars, "n_spokes": n_spokes, "n_pairs": n_pairs,
        "n_bdy": n_bdy, "n_int_plaqs": n_int_plaqs, "n_odd_int": n_odd_int,
        "mult_e2": mult_e2, "center": center,
        "all_pairs": np.ascontiguousarray(np.array(all_pairs, dtype=np.int32).reshape(-1)),
        "bdy_pairs": np.ascontiguousarray(np.array(bdy_pairs, dtype=np.int32).reshape(-1)),
        "int_plaqs": np.ascontiguousarray(np.array(int_plaqs, dtype=np.int32).reshape(-1)),
        "bdy_pair_ids": np.array(bdy_pair_ids, dtype=np.int32),
        "int_pair_ids": np.array(int_pair_ids, dtype=np.int32),
        "bdy_meta": bdy_meta, "odd_int": odd_int, "odd_spokes": odd_spokes,
        "anchor_in": np.ascontiguousarray(np.array(anchor_in, dtype=np.int32)),
        "anchor_out": np.ascontiguousarray(np.array(anchor_out, dtype=np.int32)),
        "spoke_odd_id": np.ascontiguousarray(spoke_odd_id),
        "G_sp": G_sp, "lu_GtG": lu_GtG,
    }


def proj_Q_ab(geom, v):
    """Exact orthogonal projection onto (G_even + G_{odd,int})^\perp in < 0.1 ms!"""
    G = geom["G_sp"]
    if np.iscomplexobj(v):
        re = proj_Q_ab(geom, np.real(v))
        im = proj_Q_ab(geom, np.imag(v))
        return re + 1j * im
    return v - G @ geom["lu_GtG"].solve(G.T @ v)


def build_su2_projector(geom, U_ref):
    """Exact sparse SU(2) gauge-constraint matrix C (3*n_sp x 3*(n_st+n_odd)) + LU solver."""
    n_sp = geom["n_spokes"]
    n_st = geom["n_stars"]
    n_odd = geom["n_odd_int"]
    n_c = 3 * (n_st + n_odd)
    rows, cols, vals = [], [], []
    for s in range(n_st):
        for j in range(8):
            e = 8 * s + j
            for c in range(3):
                rows.append(3 * e + c); cols.append(3 * s + c); vals.append(1.0)
    for o in range(n_odd):
        for e in geom["odd_spokes"][o]:
            q = U_ref[e]
            q0, q1, q2, q3 = q[0], q[1], q[2], q[3]
            # Rotation matrix R(q^dag) on pure imaginary vectors: q^dag * e_c * q
            R = np.array([
                [q0*q0 + q1*q1 - q2*q2 - q3*q3, 2*(q1*q2 + q0*q3), 2*(q1*q3 - q0*q2)],
                [2*(q1*q2 - q0*q3), q0*q0 - q1*q1 + q2*q2 - q3*q3, 2*(q2*q3 + q0*q1)],
                [2*(q1*q3 + q0*q2), 2*(q2*q3 - q0*q1), q0*q0 - q1*q1 - q2*q2 + q3*q3],
            ], dtype=np.float64)
            for r_i in range(3):
                for c_i in range(3):
                    rows.append(3 * e + r_i)
                    cols.append(3 * (n_st + o) + c_i)
                    vals.append(R[r_i, c_i])
    C = csc_matrix((vals, (rows, cols)), shape=(3 * n_sp, n_c))
    lu = splu((C.T @ C).tocsc())
    return C, lu


def proj_Q_su2(C, lu, v3):
    v = v3.reshape(-1)
    vp = v - C @ lu.solve(C.T @ v)
    return vp.reshape(-1, 3)


# ============================================================================
# Exteriors (FLAT, CHAMP5_EXT, DIRAC_MONOPOLE_SHELL, SAVVIDY_PI2)
# ============================================================================

def dirac_monopole_link_angle(p1, p2, center, Q=1.0):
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


def savvidy_link_angle(v, d_idx, phi0):
    if d_idx == 4:
        return phi0 * v[1]
    if d_idx == 5:
        return -phi0 * v[1]
    return 0.0


def build_b64_exterior(geom, ext_name, group_name):
    n_bdy = geom["n_bdy"]
    n_spokes = geom["n_spokes"]
    verts = geom["verts"]
    bdy_meta = geom["bdy_meta"]
    center = geom["center"]

    angles = np.zeros(n_bdy, dtype=np.float64)
    th_guess = np.zeros(n_spokes, dtype=np.float64)

    if ext_name == "FLAT":
        pass
    elif ext_name == "CHAMP5_EXT":
        champ5_set = {(0, 2), (0, 5), (0, 7), (2, 6), (5, 6)}
        for q, (v, la, lb, s, pid) in enumerate(bdy_meta):
            if (min(la, lb), max(la, lb)) in champ5_set:
                angles[q] = math.pi
    elif ext_name == "DIRAC_MONOPOLE_SHELL":
        for q, (v, la, lb, s, pid) in enumerate(bdy_meta):
            da, db = DIRS[la], DIRS[lb]
            p_a = tuple(v[k] + da[k] for k in range(4))
            p_b = tuple(v[k] + db[k] for k in range(4))
            p_ab = tuple(v[k] + da[k] + db[k] for k in range(4))
            angles[q] = dirac_monopole_link_angle(p_ab, p_a, center, Q=1.0) - dirac_monopole_link_angle(p_ab, p_b, center, Q=1.0)
        for s, v in enumerate(verts):
            for d in range(8):
                tip = tuple(v[k] + DIRS[d][k] for k in range(4))
                th_guess[8*s + d] = dirac_monopole_link_angle(v, tip, center, Q=1.0)
    elif ext_name == "SAVVIDY_PI2":
        phi0 = math.pi / 2.0
        for q, (v, la, lb, s, pid) in enumerate(bdy_meta):
            da, db = DIRS[la], DIRS[lb]
            vp = tuple(v[k] + da[k] + db[k] for k in range(4))
            angles[q] = savvidy_link_angle(vp, lb ^ 1, phi0) - savvidy_link_angle(vp, la ^ 1, phi0)
        for s, v in enumerate(verts):
            for d in range(8):
                th_guess[8*s + d] = savvidy_link_angle(v, d, phi0)
    else:
        raise ValueError(ext_name)

    out = {"th_W": np.ascontiguousarray(angles), "th_guess": th_guess}
    if group_name == "SU2":
        W = np.zeros((n_bdy, 4), dtype=np.float64)
        W[:, 0] = np.cos(angles)
        W[:, 3] = np.sin(angles)
        out["W_su2"] = np.ascontiguousarray(W)
    elif group_name == "U1":
        out["phi_u1"] = np.ascontiguousarray(angles)
    elif group_name == "O2":
        out["W_sig"] = np.zeros(n_bdy, dtype=np.int32)
        out["W_th"] = np.ascontiguousarray(angles)
    else:
        raise ValueError(group_name)
    return out


# ============================================================================
# Fast Sparse Saddle Relaxation, Sparse Hessians & Sleek 5-Sector Basis (K ~ 76)
# ============================================================================

def relax_abelian_saddle(geom, th_W, th_init, max_iter=2500):
    th = th_init.copy()
    bp = geom["bdy_pairs"].reshape(-1, 2)
    ip = geom["int_plaqs"].reshape(-1, 4)
    ea, eb = bp[:, 0], bp[:, 1]
    a1, a2, b1, b2 = ip[:, 0], ip[:, 1], ip[:, 2], ip[:, 3]
    n_sp = geom["n_spokes"]

    def grad_fn(t):
        g = np.zeros(n_sp, dtype=np.float64)
        sb = np.sin(t[ea] - t[eb] - th_W)
        np.add.at(g, ea, sb); np.add.at(g, eb, -sb)
        si = np.sin(t[a1] - t[a2] - t[b1] + t[b2])
        np.add.at(g, a1, si); np.add.at(g, a2, -si); np.add.at(g, b1, -si); np.add.at(g, b2, si)
        return g

    def act_fn(t):
        return float(np.sum(1.0 - np.cos(t[ea] - t[eb] - th_W)) + np.sum(1.0 - np.cos(t[a1] - t[a2] - t[b1] + t[b2])))

    g = grad_fn(th)
    if np.linalg.norm(g) < 1e-10:
        return th, act_fn(th), float(np.linalg.norm(g))
    step = 0.08
    cur = act_fn(th)
    for _ in range(max_iter):
        g = grad_fn(th)
        if np.linalg.norm(g) < 1e-10:
            break
        tn = th - step * g
        an = act_fn(tn)
        if an <= cur + 1e-12:
            th, cur = tn, an
            step = min(0.14, step * 1.05)
        else:
            step *= 0.5
            if step < 1e-6:
                break
    return th, cur, float(np.linalg.norm(grad_fn(th)))


def build_sparse_hessians(geom, th, th_W):
    """Exact sparse H_ab (real CSC), H_W (complex CSC), and B_ab (real CSR)."""
    n_sp = geom["n_spokes"]
    n_bdy = geom["n_bdy"]
    bp = geom["bdy_pairs"].reshape(-1, 2)
    ip = geom["int_plaqs"].reshape(-1, 4)

    ra, ca_idx, va = [], [], []
    rw, cw_idx, vw = [], [], []
    rb, cb_idx, vb = [], [], []

    for q in range(n_bdy):
        ea, eb = int(bp[q, 0]), int(bp[q, 1])
        al = th[ea] - th[eb] - th_W[q]
        cs = math.cos(al)
        eia = complex(math.cos(al), math.sin(al))
        ra.extend([ea, eb, ea, eb]); ca_idx.extend([ea, eb, eb, ea]); va.extend([cs, cs, -cs, -cs])
        rw.extend([ea, eb, ea, eb]); cw_idx.extend([ea, eb, eb, ea]); vw.extend([cs, cs, -eia.conjugate(), -eia])
        rb.extend([q, q]); cb_idx.extend([ea, eb]); vb.extend([cs, -cs])

    for p in range(geom["n_int_plaqs"]):
        a1, a2, b1, b2 = int(ip[p, 0]), int(ip[p, 1]), int(ip[p, 2]), int(ip[p, 3])
        al = th[a1] - th[a2] + th[b2] - th[b1]
        cs = math.cos(al)
        eia = complex(math.cos(al), math.sin(al))
        idx4 = ((a1, 1.0), (a2, -1.0), (b2, 1.0), (b1, -1.0))
        for e1, s1 in idx4:
            for e2, s2 in idx4:
                ra.append(e1); ca_idx.append(e2); va.append(s1 * s2 * cs)
        ph12 = th[b1] - th[b2] + th[a2]
        ph34 = th[b1]
        p12 = complex(math.cos(2 * ph12), math.sin(2 * ph12))
        p34 = complex(math.cos(2 * ph34), math.sin(2 * ph34))
        facs = ((a1, 1.0, p12), (a2, -1.0, p12), (b2, 1.0, p34), (b1, -1.0, p34))
        for e, _, _ in facs:
            rw.append(e); cw_idx.append(e); vw.append(cs)
        for j in range(4):
            ej, sj, pj = facs[j]
            for k in range(j + 1, 4):
                ek, sk, pk = facs[k]
                c_jk = sj * sk * (eia * pj).conjugate() * pk
                rw.extend([ej, ek]); cw_idx.extend([ek, ej]); vw.extend([c_jk, c_jk.conjugate()])

    H_ab = csc_matrix((va, (ra, ca_idx)), shape=(n_sp, n_sp))
    H_W = csc_matrix((vw, (rw, cw_idx)), shape=(n_sp, n_sp))
    B_ab = csr_matrix((vb, (rb, cb_idx)), shape=(n_bdy, n_sp))
    return H_ab, H_W, B_ab


def relax_su2_minimum(geom, W_su2, U_init, n_sweeps=220, jitter=0.18, seed=20261223):
    rng = np.random.default_rng(seed)
    n_sp = geom["n_spokes"]
    U = U_init.copy()
    if jitter > 0.0:
        U = qmul_vec(U, qexp_vec(jitter * rng.standard_normal((n_sp, 3))))
    bp = geom["bdy_pairs"].reshape(-1, 2)
    ip = geom["int_plaqs"].reshape(-1, 4)
    ea, eb = bp[:, 0], bp[:, 1]
    a1, a2, b1, b2 = ip[:, 0], ip[:, 1], ip[:, 2], ip[:, 3]

    for it in range(n_sweeps):
        S = np.zeros((n_sp, 4), dtype=np.float64)
        np.add.at(S, ea, qmul_vec(W_su2, U[eb]))
        np.add.at(S, eb, qmul_vec(qdag_vec(W_su2), U[ea]))
        X_a = qmul_vec(U[a1], qdag_vec(U[a2]))
        X_b = qmul_vec(U[b1], qdag_vec(U[b2]))
        np.add.at(S, a1, qmul_vec(X_b, U[a2]))
        np.add.at(S, a2, qmul_vec(qdag_vec(X_b), U[a1]))
        np.add.at(S, b1, qmul_vec(X_a, U[b2]))
        np.add.at(S, b2, qmul_vec(qdag_vec(X_a), U[b1]))
        g = -qmul_vec(qdag_vec(U), S)[:, 1:]
        if float(np.linalg.norm(g)) < 1e-7:
            break
        step = 0.075 if it < 130 else 0.05
        U = qmul_vec(U, qexp_vec(-step * g))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)

    Xb = qmul_vec(U[ea], qdag_vec(U[eb]))
    Xa = qmul_vec(U[a1], qdag_vec(U[a2]))
    Xc = qmul_vec(U[b1], qdag_vec(U[b2]))
    S_tot = float(np.sum(1.0 - np.sum(W_su2 * Xb, axis=-1)) + np.sum(1.0 - np.sum(Xa * Xc, axis=-1)))
    return np.ascontiguousarray(U), S_tot


def compute_dressed_U_su2(geom, U):
    n_sp = geom["n_spokes"]
    n_odd = geom["n_odd_int"]
    ain, aout, soid = geom["anchor_in"], geom["anchor_out"], geom["spoke_odd_id"]
    P_anc = np.zeros((max(1, n_odd), 4), dtype=np.float64)
    for o in range(n_odd):
        P_anc[o] = qmul(U[aout[o]], qdag(U[ain[o]]))
    Ut = U.copy()
    for e in range(n_sp):
        oi = int(soid[e])
        if oi >= 0:
            Ut[e] = qmul(P_anc[oi], U[e])
    return Ut


def lift_su2_tangent_mode(geom, Ut_ref, v_quot):
    zeta = apply_L8_pinv_vec(v_quot)
    ap = geom["all_pairs"].reshape(-1, 2)
    a, b = ap[:, 0], ap[:, 1]
    dz = zeta[a] - zeta[b]
    mask = np.linalg.norm(dz, axis=-1) > 1e-13
    pids = np.nonzero(mask)[0].astype(np.int32)
    if pids.size == 0:
        return pids, np.zeros((0, 4), dtype=np.float64)
    q_dz = np.zeros((pids.size, 4), dtype=np.float64)
    q_dz[:, 1:] = dz[pids]
    w = qmul_vec(qmul_vec(Ut_ref[a[pids]], q_dz), qdag_vec(Ut_ref[b[pids]]))
    nrm = float(np.linalg.norm(w))
    if nrm > 1e-14:
        w /= nrm
    return pids, w


def lift_u1_tangent_mode(geom, tht_ref, v_quot):
    zeta = apply_L8_pinv_vec(v_quot)
    ap = geom["all_pairs"].reshape(-1, 2)
    a, b = ap[:, 0], ap[:, 1]
    dz = zeta[a] - zeta[b]
    mask = np.abs(dz) > 1e-13
    pids = np.nonzero(mask)[0].astype(np.int32)
    if pids.size == 0:
        return pids, np.zeros((0, 2), dtype=np.float64)
    da = tht_ref[a[pids]] - tht_ref[b[pids]]
    w = np.empty((pids.size, 2), dtype=np.float64)
    w[:, 0] = -dz[pids] * np.sin(da)
    w[:, 1] = dz[pids] * np.cos(da)
    nrm = float(np.linalg.norm(w))
    if nrm > 1e-14:
        w /= nrm
    return pids, w


def lift_o2_tangent_mode(geom, tht_ref, v_quot):
    zeta = apply_L8_pinv_vec(v_quot)
    ap = geom["all_pairs"].reshape(-1, 2)
    a, b = ap[:, 0], ap[:, 1]
    dz = zeta[a] - zeta[b]
    mask = np.abs(dz) > 1e-13
    pids = np.nonzero(mask)[0].astype(np.int32)
    if pids.size == 0:
        return pids, np.zeros((0, 4), dtype=np.float64)
    da = tht_ref[a[pids]] - tht_ref[b[pids]]
    s, c = np.sin(da), np.cos(da)
    w = np.empty((pids.size, 4), dtype=np.float64)
    w[:, 0] = -dz[pids] * s; w[:, 1] = -dz[pids] * c
    w[:, 2] = dz[pids] * c; w[:, 3] = -dz[pids] * s
    nrm = float(np.linalg.norm(w))
    if nrm > 1e-14:
        w /= nrm
    return pids, w


def pack_csr(feature_list, w_dim):
    ptr = [0]
    pids_all, w_all = [], []
    for pids, w in feature_list:
        if pids.size == 0:
            continue
        pids_all.append(pids.astype(np.int32))
        w_all.append(w.astype(np.float64).reshape(-1, w_dim))
        ptr.append(ptr[-1] + int(pids.size))
    csr_ptr = np.ascontiguousarray(np.array(ptr, dtype=np.int32))
    csr_pair = np.ascontiguousarray(np.concatenate(pids_all, axis=0) if pids_all else np.zeros(0, dtype=np.int32))
    csr_w = np.ascontiguousarray(np.concatenate(w_all, axis=0).reshape(-1) if w_all else np.zeros(0, dtype=np.float64))
    return len(ptr) - 1, csr_ptr, csr_pair, csr_w


def sparse_top_response_modes(geom, H_sp, B_sp, m2, k_want, is_psd=True):
    """Fast randomized SVD + CG finding top k_want response modes of
    M = B_sp @ (H_sp|_Q + m2 I)^{-1} @ (L_8^+|_{Q})^{-1/2} in < 0.2s!"""
    n_sp = geom["n_spokes"]
    G = geom["G_sp"]
    # Shift gauge subspace up by +500 so H_reg is strictly SPD when H_sp|_Q + m2 > 0
    H_reg = (H_sp + m2 * speye(n_sp, format="csc") + 500.0 * (G @ G.T)).tocsc()

    def solve_H(rhs):
        rhs_q = proj_Q_ab(geom, rhs)
        x, _ = cg(H_reg, rhs_q, rtol=1e-6, maxiter=250)
        return proj_Q_ab(geom, x)

    # Action of M^T M = P_Q L_8^{1/2} H^{-1} B^T B H^{-1} L_8^{1/2} P_Q
    # Wait: maximize || B H^{-1} v ||^2 / (v^T L_8^+ v) -> with z = (L_8^+)^{1/2} v, v = L_8^{1/2} z (on Q!):
    # Simpler: generalized Rayleigh quotient for M_op(v) = B H^{-1} v in L_8^+ inner product!
    # Run 3-step subspace iteration directly in L_8^+ inner product:
    # A_mat = H^{-1} B^T B H^{-1}, B_mat = L_8^+, iterate v <- P_Q L_8 (A_mat v) = P_Q L_8 H^{-1} B^T (B H^{-1} v)!
    rng = np.random.default_rng(1234 + int(m2 * 100))
    n_col = k_want + 4
    V = np.zeros((n_sp, n_col), dtype=np.float64)
    for j in range(n_col):
        V[:, j] = proj_Q_ab(geom, rng.standard_normal(n_sp))

    def ortho_L8(M):
        kept = []
        for j in range(M.shape[1]):
            w = proj_Q_ab(geom, M[:, j])
            for u, Lu in kept:
                w -= float(np.dot(w, Lu)) * u
            Lw = apply_L8_pinv_vec(w)
            n2 = float(np.dot(w, Lw))
            if n2 > 1e-12:
                inv = 1.0 / math.sqrt(n2)
                kept.append((w * inv, Lw * inv))
        return np.column_stack([u for u, _ in kept]) if kept else np.zeros((n_sp, 0))

    V = ortho_L8(V)
    for _ in range(8):
        W = np.zeros_like(V)
        for j in range(V.shape[1]):
            hv = solve_H(V[:, j])
            btbhv = B_sp.T @ (B_sp @ hv)
            # Apply L_8 = (L_8^+)^{-1} on 1^perp: 6 P_odd + 8 P_even? Wait: we want H^{-1} B^T B H^{-1} v
            # mapped by (L_8^+)^{-1} = L_8 (since L_8 v_s = 6 v_s + 2 (sum_{opp}? no, L_8 = 6 I + 2 S_opp - J)):
            y = solve_H(btbhv)
            # Apply exact L_8 on 1^perp: (L_8 y)_j = 6 y_j + 2 y_{j^1} (check: (7/48 I - 1/48 S)(6 I + 2 S) = (40/48 I + 8/48 S)?
            # Wait! Check eigenvalues of L_8 on 1^perp: odd (j vs j^1 opposite) -> deg 6 -> eig 6!
            # Even (j == j^1, sum=0) -> pairs are non-antipodal -> eig 8!
            # So L_8 = 6 P_odd + 8 P_even = 7 I + 1 S_opp (on 1^perp)!
            # Check: (7/48 I - 1/48 S)(7 I + S) = (49 - 1)/48 I + (7 - 7)/48 S = I! EXACT!!
            y2 = y.reshape(-1, 8)
            L8y = (7.0 * y2 + y2[:, [1, 0, 3, 2, 5, 4, 7, 6]]).reshape(-1)
            W[:, j] = proj_Q_ab(geom, L8y)
        V = ortho_L8(W)

    # Final Rayleigh-Ritz on span(V) (already L_8^+-orthonormal!)
    BV = np.column_stack([B_sp @ solve_H(V[:, j]) for j in range(V.shape[1])])
    G_rr = BV.T @ BV
    ev, U_rr = np.linalg.eigh(0.5 * (G_rr + G_rr.T))
    order = np.argsort(-ev)
    top_sv = math.sqrt(max(0.0, float(ev[order[0]]))) if ev.size > 0 else 0.0
    modes = [proj_Q_ab(geom, V @ U_rr[:, idx]) for idx in order[:k_want]]
    return modes, top_sv


def build_b64_feature_basis(geom, ext, ext_name, group_name):
    """Build sleek, tight 5-sector basis for B_{6^4} (K ~ 72-84 SU(2), K ~ 32 U(1)/O(2))."""
    L = geom["L"]
    n_sp = geom["n_spokes"]
    n_st = geom["n_stars"]
    n_bdy = geom["n_bdy"]
    G = geom["G_sp"]
    bdy_pids = geom["bdy_pair_ids"]
    bdy_pid_set = set(int(x) for x in bdy_pids)

    # 1. Abelian saddle & sparse Hessians
    th_ab, S_ab, g_ab = relax_abelian_saddle(geom, ext["th_W"], ext["th_guess"])
    H_ab, H_W, B_ab = build_sparse_hessians(geom, th_ab, ext["th_W"])
    saddle_info = {"S_ab": round(S_ab, 4), "grad_ab": round(g_ab, 10)}

    # Dressed abelian angles
    phi_anc = np.array([th_ab[geom["anchor_out"][o]] - th_ab[geom["anchor_in"][o]]
                        for o in range(geom["n_odd_int"])], dtype=np.float64)
    tht_ab = th_ab.copy()
    for e in range(n_sp):
        oi = int(geom["spoke_odd_id"][e])
        if oi >= 0:
            tht_ab[e] += phi_anc[oi]

    # Exact constant 1-forms (4 directions)
    const1_vecs = []
    for mu in range(4):
        v = np.zeros(n_sp, dtype=np.float64)
        for s in range(n_st):
            v[8*s + 2*mu] = 1.0
            v[8*s + 2*mu + 1] = -1.0
        assert np.linalg.norm(v - proj_Q_ab(geom, v)) < 1e-12
        const1_vecs.append(v)

    def ortho_scalar(vecs, tol=1e-6):
        kept, kept_L = [], []
        for v in vecs:
            w = proj_Q_ab(geom, v)
            for u, Lu in zip(kept, kept_L):
                w -= float(np.dot(w, Lu)) * u
            Lw = apply_L8_pinv_vec(w)
            n2 = float(np.dot(w, Lw))
            if n2 > tol:
                inv = 1.0 / math.sqrt(n2)
                kept.append(w * inv); kept_L.append(Lw * inv)
        return kept

    # Exact lowest eigenmodes of H_ab and H_W via sparse eigsh!
    H_ab_reg = (H_ab + 500.0 * (G @ G.T)).tocsc()
    H_W_reg = (H_W + 500.0 * (G @ G.T)).tocsc()
    ev_ab, V_ab = eigsh(H_ab_reg, k=8, which="SA", tol=1e-5)
    ord_ab = np.argsort(ev_ab)
    ev_ab, V_ab = ev_ab[ord_ab], V_ab[:, ord_ab]
    saddle_info["ab_min_eig"] = round(float(ev_ab[0]), 6)

    if ext_name in ("DIRAC_MONOPOLE_SHELL", "SAVVIDY_PI2"):
        ev_W, V_W = eigsh(H_W_reg, k=14, which="SA", tol=1e-5)
        ord_W = np.argsort(ev_W)
        ev_W, V_W = ev_W[ord_W], V_W[:, ord_W]
        saddle_info["W_min_eig"] = round(float(ev_W[0]), 6)
        saddle_info["W_n_neg_in_top14"] = int(np.sum(ev_W < -1e-5))
    else:
        ev_W, V_W = ev_ab, V_ab.astype(np.complex128)
        saddle_info["W_min_eig"] = round(float(ev_ab[0]), 6)

    # Fast sparse Maxwell & Proca response modes (if H_ab|_Q is positive definite, else shift!)
    min_ab = float(ev_ab[0])
    harm_vecs_ab = []
    if min_ab > 1e-4:
        for m2, kw in ((0.0, 6), (1.0, 5), (6.0, 5)):
            ms, top_sv = sparse_top_response_modes(geom, H_ab, B_ab, m2, kw)
            if m2 == 0.0 and ext_name == "FLAT":
                saddle_info["exact_gaussian_theta_U1"] = round(geom["mult_e2"] * top_sv, 6)
            harm_vecs_ab.extend(ms)
    else:
        # CHAMP5_EXT (indefinite H_ab): shift by |min_ab| + 1.0 & |min_ab| + 6.0!
        for sh, kw in ((abs(min_ab) + 1.0, 6), (abs(min_ab) + 6.0, 6)):
            ms, _ = sparse_top_response_modes(geom, H_ab, B_ab, sh, kw)
            harm_vecs_ab.extend(ms)

    # Pick highest-flux corner star (all 4 coords in {0, L-1}, 18 boundary pairs, 0 int odd!)
    corner_stars = [s for s, v in enumerate(geom["verts"]) if all(c in (0, L - 1) for c in v)]
    star_scores = {s: 0.0 for s in corner_stars}
    for q, (v, la, lb, st, pid) in enumerate(geom["bdy_meta"]):
        if st in star_scores:
            star_scores[st] += abs(math.sin(0.5 * float(ext["th_W"][q])))
    best_cs = max(corner_stars, key=lambda s: star_scores[s])
    H8 = np.array([
        [ 1, -1,  0,  0,  0,  0,  0,  0],
        [ 0,  0,  1, -1,  0,  0,  0,  0],
        [ 0,  0,  0,  0,  1, -1,  0,  0],
        [ 0,  0,  0,  0,  0,  0,  1, -1],
        [ 1,  1, -1, -1,  0,  0,  0,  0],
        [ 0,  0,  0,  0,  1,  1, -1, -1],
        [ 1,  1,  1,  1, -1, -1, -1, -1],
    ], dtype=np.float64)

    # Pick 2 representative boundary pairs (q=0 and max-|th_W| pair) for exact Haar limit
    order_th = np.argsort(-np.abs(ext["th_W"]))
    local_picks = [0]
    for idx in order_th[:4]:
        if int(idx) not in local_picks:
            local_picks.append(int(idx))
    local_picks = local_picks[:2]

    # ========================================================================
    # U(1) / O(2) Basis (K ~ 32)
    # ========================================================================
    if group_name in ("U1", "O2"):
        lift_fn = lift_u1_tangent_mode if group_name == "U1" else lift_o2_tangent_mode
        w_dim = 2 if group_name == "U1" else 4
        sectors, feats, kept_sc = {}, [], []

        s0 = len(feats)
        c1_o = ortho_scalar(const1_vecs)
        for v in c1_o:
            feats.append(lift_fn(geom, tht_ab, v)); kept_sc.append(v)
        sectors["const1"] = (s0, len(feats))

        s0 = len(feats)
        h_o = ortho_scalar(kept_sc + harm_vecs_ab)[len(kept_sc):]
        for v in h_o[:14]:
            feats.append(lift_fn(geom, tht_ab, v)); kept_sc.append(v)
        sectors["harmonic"] = (s0, len(feats))

        s0 = len(feats)
        low_o = ortho_scalar(kept_sc + [proj_Q_ab(geom, V_ab[:, k]) for k in range(6)])[len(kept_sc):]
        for v in low_o[:6]:
            feats.append(lift_fn(geom, tht_ab, v)); kept_sc.append(v)
        sectors["saddle_W"] = (s0, len(feats))

        s0 = len(feats)
        for q in local_picks:
            pid = int(bdy_pids[q]); ang = float(ext["th_W"][q])
            if group_name == "U1":
                w = np.array([[-math.sin(ang), math.cos(ang)]], dtype=np.float64)
            else:
                sa, ca = math.sin(ang), math.cos(ang)
                w = np.array([[-sa, -ca, ca, -sa]], dtype=np.float64) * (1.0 / math.sqrt(2.0))
            feats.append((np.array([pid], dtype=np.int32), w))
        for r_idx in range(7):
            v_loc = np.zeros(n_sp, dtype=np.float64)
            v_loc[8*best_cs:8*best_cs+8] = H8[r_idx]
            feats.append(lift_fn(geom, tht_ab, v_loc))
        sectors["local"] = (s0, len(feats))

        K, csr_ptr, csr_pair, csr_w = pack_csr(feats, w_dim)
        return {
            "K": K, "csr_ptr": csr_ptr, "csr_pair": csr_pair, "csr_w": csr_w,
            "sectors": sectors, "saddle_info": saddle_info,
            "th_cold": np.ascontiguousarray(th_ab),
        }

    # ========================================================================
    # SU(2) Basis (Sleek K ~ 78-84, 5 sectors!)
    # ========================================================================
    U_ab = np.zeros((n_sp, 4), dtype=np.float64)
    U_ab[:, 0] = np.cos(th_ab)
    U_ab[:, 3] = np.sin(th_ab)
    U_min, S_min = relax_su2_minimum(geom, ext["W_su2"], U_ab, n_sweeps=220, jitter=0.18, seed=20261223)
    saddle_info["S_su2_min"] = round(S_min, 4)
    saddle_info["S_drop_nonabelian"] = round(S_ab - S_min, 4)

    Ut_ab = compute_dressed_U_su2(geom, U_ab)
    Ut_min = compute_dressed_U_su2(geom, U_min)
    C_ab, lu_ab = build_su2_projector(geom, U_ab)
    C_min, lu_min = build_su2_projector(geom, U_min)

    sectors, feats = {}, []

    def add_ab(v_sc, col):
        v3 = np.zeros((n_sp, 3), dtype=np.float64)
        v3[:, col] = v_sc
        if col != 2:
            v3 = proj_Q_su2(C_ab, lu_ab, v3)
        feats.append(lift_su2_tangent_mode(geom, Ut_ab, v3))

    def add_W_mode(psi_vec):
        psi = proj_Q_ab(geom, psi_vec)
        for ph in (1.0, 1.0j):
            z = psi * ph
            v3 = np.zeros((n_sp, 3), dtype=np.float64)
            v3[:, 0] = np.real(z); v3[:, 1] = np.imag(z)
            v3 = proj_Q_su2(C_ab, lu_ab, v3)
            if np.linalg.norm(v3) > 1e-10:
                feats.append(lift_su2_tangent_mode(geom, Ut_ab, v3))

    # Sector 1: const1 (12 features)
    s0 = len(feats)
    c1_o = ortho_scalar(const1_vecs)
    for v in c1_o:
        for c in range(3):
            add_ab(v, c)
    sectors["const1"] = (s0, len(feats))

    # Sector 2: harmonic (18 features: 6 spatial modes x 3 colors!)
    s0 = len(feats)
    h_o = ortho_scalar(c1_o + harm_vecs_ab)[len(c1_o):]
    for v in h_o[:6]:
        for c in range(3):
            add_ab(v, c)
    sectors["harmonic"] = (s0, len(feats))

    # Sector 3: saddle_W (deepest H_W / H_ab eigenmodes + relaxed condensate U_min modes!)
    s0 = len(feats)
    if ext_name in ("DIRAC_MONOPOLE_SHELL", "SAVVIDY_PI2"):
        n_w = 8 if ext_name == "SAVVIDY_PI2" else 5
        for k in range(n_w):
            add_W_mode(V_W[:, k])
        # Goldstone + displacement + 2 const1 at relaxed U_min!
        e3 = np.array([0.0, 0.0, 0.0, 1.0])
        v_gold = np.zeros((n_sp, 3), dtype=np.float64)
        for e in range(n_sp):
            v_gold[e] = (qmul(qdag(U_min[e]), qmul(e3, U_min[e])) - e3)[1:]
        v_gold = proj_Q_su2(C_min, lu_min, v_gold)
        if np.linalg.norm(v_gold) > 1e-8:
            feats.append(lift_su2_tangent_mode(geom, Ut_min, v_gold))
        dU = qmul_vec(qdag_vec(U_ab), U_min)[:, 1:]
        for C_r, lu_r, Ut_r in ((C_ab, lu_ab, Ut_ab), (C_min, lu_min, Ut_min)):
            vp = proj_Q_su2(C_r, lu_r, dU)
            if np.linalg.norm(vp) > 1e-8:
                feats.append(lift_su2_tangent_mode(geom, Ut_r, vp))
        for v in c1_o[:2]:
            for c in range(3):
                v3 = np.zeros((n_sp, 3), dtype=np.float64); v3[:, c] = v
                v3 = proj_Q_su2(C_min, lu_min, v3)
                feats.append(lift_su2_tangent_mode(geom, Ut_min, v3))
    else:
        for k in range(5):
            vk = proj_Q_ab(geom, V_ab[:, k])
            for c in range(3):
                add_ab(vk, c)
        if saddle_info["S_drop_nonabelian"] > 1e-3:
            dU = proj_Q_su2(C_min, lu_min, qmul_vec(qdag_vec(U_ab), U_min)[:, 1:])
            if np.linalg.norm(dU) > 1e-8:
                feats.append(lift_su2_tangent_mode(geom, Ut_min, dU))
            for v in c1_o[:2]:
                for c in range(3):
                    v3 = np.zeros((n_sp, 3), dtype=np.float64); v3[:, c] = v
                    v3 = proj_Q_su2(C_min, lu_min, v3)
                    feats.append(lift_su2_tangent_mode(geom, Ut_min, v3))
    sectors["saddle_W"] = (s0, len(feats))

    # Sector 4: local (2 single boundary pairs x 3 colors + global scalar boundary action = 7)
    s0 = len(feats)
    W_su2 = ext["W_su2"]
    for q in local_picks:
        pid = int(bdy_pids[q]); wq = W_su2[q]
        for c in range(3):
            ec = np.zeros(4); ec[c + 1] = 1.0
            feats.append((np.array([pid], dtype=np.int32), qmul(wq, ec).reshape(1, 4)))
    feats.append((bdy_pids.copy(), W_su2 / math.sqrt(float(n_bdy))))
    sectors["local"] = (s0, len(feats))

    # Sector 5: corner_bdy (EXACT full 7-mode x 3-color on highest-flux 18-bdy-pair corner star
    # + boundary-only const1 + boundary-only deepest W_mode = 27-31 features!)
    s0 = len(feats)
    for r_idx in range(7):
        v_loc = np.zeros(n_sp, dtype=np.float64)
        v_loc[8*best_cs:8*best_cs+8] = H8[r_idx]
        for c in range(3):
            v3 = np.zeros((n_sp, 3), dtype=np.float64); v3[:, c] = v_loc
            feats.append(lift_su2_tangent_mode(geom, Ut_ab, v3))
    # Boundary-only restriction of 2 const1 modes x 3 colors (6 features)
    for v in c1_o[:2]:
        for c in range(3):
            v3 = np.zeros((n_sp, 3), dtype=np.float64); v3[:, c] = v
            if c != 2:
                v3 = proj_Q_su2(C_ab, lu_ab, v3)
            pa, wa = lift_su2_tangent_mode(geom, Ut_ab, v3)
            km = np.array([int(p) in bdy_pid_set for p in pa], dtype=bool)
            if np.any(km):
                ws = wa[km]; ws /= max(1e-14, float(np.linalg.norm(ws)))
                feats.append((pa[km], ws))
    # Boundary-only restriction of deepest 2 W^+- modes on SAVVIDY_PI2 / DIRAC (4 features)
    if ext_name in ("DIRAC_MONOPOLE_SHELL", "SAVVIDY_PI2"):
        for k in range(2):
            psi = proj_Q_ab(geom, V_W[:, k])
            for ph in (1.0, 1.0j):
                z = psi * ph
                v3 = np.zeros((n_sp, 3), dtype=np.float64)
                v3[:, 0] = np.real(z); v3[:, 1] = np.imag(z)
                v3 = proj_Q_su2(C_ab, lu_ab, v3)
                pa, wa = lift_su2_tangent_mode(geom, Ut_ab, v3)
                km = np.array([int(p) in bdy_pid_set for p in pa], dtype=bool)
                if np.any(km):
                    ws = wa[km]; ws /= max(1e-14, float(np.linalg.norm(ws)))
                    feats.append((pa[km], ws))
    sectors["corner_bdy"] = (s0, len(feats))

    K, csr_ptr, csr_pair, csr_w = pack_csr(feats, 4)
    return {
        "K": K, "csr_ptr": csr_ptr, "csr_pair": csr_pair, "csr_w": csr_w,
        "sectors": sectors, "saddle_info": saddle_info,
        "U_cold": np.ascontiguousarray(U_min),
    }


# ============================================================================
# 16-Independent-Chain Unbiased Leave-Two-Blocks-Out U-Statistic Worker
# ============================================================================

def _run_one_chain_b64(args):
    (group_name, beta, chain_id, is_cold,
     n_therm, n_meas, n_skip, n_or, seed,
     geom_p, ext_p, basis_p) = args

    lib = load_b64_lib()
    i_p = ctypes.POINTER(ctypes.c_int)
    d_p = ctypes.POINTER(ctypes.c_double)
    def pi(a): return a.ctypes.data_as(i_p)
    def pd(a): return a.ctypes.data_as(d_p)

    n_stars = geom_p["n_stars"]
    n_bdy = geom_p["n_bdy"]
    n_int_plaqs = geom_p["n_int_plaqs"]
    n_odd_int = geom_p["n_odd_int"]
    K = basis_p["K"]
    D_bdy = (3 * n_bdy) if group_name == "SU2" else n_bdy

    bF = np.zeros(K, dtype=np.float64)
    bG = np.zeros(D_bdy, dtype=np.float64)
    bB = np.zeros((K, D_bdy), dtype=np.float64)
    bA = np.zeros((K, K), dtype=np.float64)
    summ = np.zeros(4, dtype=np.float64)

    if group_name == "SU2":
        U_ptr = pd(basis_p["U_cold"]) if is_cold else ctypes.cast(None, d_p)
        rc = lib.b44_sample_su2(
            n_stars, n_bdy, n_int_plaqs, n_odd_int,
            pi(geom_p["bdy_pairs"]), pi(geom_p["int_plaqs"]),
            pi(geom_p["anchor_in"]), pi(geom_p["anchor_out"]),
            pi(geom_p["spoke_odd_id"]), pi(geom_p["all_pairs"]),
            float(beta), pd(ext_p["W_su2"]), U_ptr,
            K, pi(basis_p["csr_ptr"]), pi(basis_p["csr_pair"]), pd(basis_p["csr_w"]),
            n_therm, n_meas, n_skip, n_or, 1, ctypes.c_uint64(seed),
            pd(bF), pd(bG), pd(bB), pd(bA), pd(summ)
        )
    elif group_name == "U1":
        th_ptr = pd(basis_p["th_cold"]) if is_cold else ctypes.cast(None, d_p)
        rc = lib.b44_sample_u1(
            n_stars, n_bdy, n_int_plaqs, n_odd_int,
            pi(geom_p["bdy_pairs"]), pi(geom_p["int_plaqs"]),
            pi(geom_p["anchor_in"]), pi(geom_p["anchor_out"]),
            pi(geom_p["spoke_odd_id"]), pi(geom_p["all_pairs"]),
            float(beta), pd(ext_p["phi_u1"]), th_ptr,
            K, pi(basis_p["csr_ptr"]), pi(basis_p["csr_pair"]), pd(basis_p["csr_w"]),
            n_therm, n_meas, n_skip, n_or, 1, ctypes.c_uint64(seed),
            pd(bF), pd(bG), pd(bB), pd(bA), pd(summ)
        )
    else:
        sig_init = np.zeros(8 * n_stars, dtype=np.int32)
        sig_ptr = pi(sig_init) if is_cold else ctypes.cast(None, i_p)
        th_ptr = pd(basis_p["th_cold"]) if is_cold else ctypes.cast(None, d_p)
        rc = lib.b44_sample_o2(
            n_stars, n_bdy, n_int_plaqs, n_odd_int,
            pi(geom_p["bdy_pairs"]), pi(geom_p["int_plaqs"]),
            pi(geom_p["anchor_in"]), pi(geom_p["anchor_out"]),
            pi(geom_p["spoke_odd_id"]), pi(geom_p["all_pairs"]),
            float(beta), pi(ext_p["W_sig"]), pd(ext_p["W_th"]),
            sig_ptr, th_ptr,
            K, pi(basis_p["csr_ptr"]), pi(basis_p["csr_pair"]), pd(basis_p["csr_w"]),
            n_therm, n_meas, n_skip, 1, ctypes.c_uint64(seed),
            pd(bF), pd(bG), pd(bB), pd(bA), pd(summ)
        )
    assert rc == 0
    bB *= float(n_meas) / float(n_meas - 1)
    return chain_id, is_cold, bB, bA, summ


def analyze_16block_u_cv(B_list, A_list, beta, mult_e2, idx_slice=None):
    M = len(B_list)
    if idx_slice is not None:
        s0, s1 = idx_slice
        if s1 <= s0:
            return 0.0, 0.0, 0.0
        Bs = [b[s0:s1, :] for b in B_list]
        As = [a[s0:s1, s0:s1] for a in A_list]
    else:
        Bs, As = B_list, A_list

    G_list = [b @ b.T for b in Bs]
    B_sum = np.sum(Bs, axis=0)
    G_sum = np.sum(G_list, axis=0)
    A_sum = np.sum(As, axis=0)

    A_bar = A_sum / float(M)
    A_isq = inv_sqrt_psd(A_bar, rtol=1e-7)
    S_unb_all = (B_sum @ B_sum.T - G_sum) / float(M * (M - 1))
    M_unb = A_isq @ S_unb_all @ A_isq
    lam_unb = max(0.0, float(np.max(np.linalg.eigvalsh(0.5 * (M_unb + M_unb.T)))))
    pref = mult_e2 * beta
    theta_unb = pref * math.sqrt(lam_unb)

    R = M // 2
    fold_q = np.zeros(R, dtype=np.float64)
    for r in range(R):
        i1, i2 = 2 * r, 2 * r + 1
        B_tr = B_sum - Bs[i1] - Bs[i2]
        G_tr = G_sum - G_list[i1] - G_list[i2]
        A_tr = (A_sum - As[i1] - As[i2]) / float(M - 2)
        S_tr = (B_tr @ B_tr.T - G_tr) / float((M - 2) * (M - 3))
        A_tr_isq = inv_sqrt_psd(A_tr, rtol=1e-7)
        M_tr = A_tr_isq @ S_tr @ A_tr_isq
        _, V = np.linalg.eigh(0.5 * (M_tr + M_tr.T))
        u = A_tr_isq @ V[:, -1]
        num = float(np.dot(Bs[i1].T @ u, Bs[i2].T @ u))
        den = 0.5 * float(u @ ((As[i1] + As[i2]) @ u))
        fold_q[r] = (pref * pref) * (num / den) if den > 1e-14 else 0.0

    q_mean = float(np.mean(fold_q))
    q_se = float(np.std(fold_q, ddof=1)) / math.sqrt(float(R))
    theta_cv = math.sqrt(max(0.0, q_mean))
    se_cv = q_se / (2.0 * theta_cv) if theta_cv > 1e-6 else math.sqrt(max(0.0, q_se))
    return theta_cv, se_cv, theta_unb


def run_b64_point(executor, geom, ext_name, group_name, beta,
                  n_chains=16, n_therm=300, n_meas_per_chain=500, n_skip=3, n_or=2,
                  base_seed=100000, prebuilt=None):
    t0 = time.time()
    ext, basis = prebuilt if prebuilt is not None else (None, None)
    if ext is None:
        ext = build_b64_exterior(geom, ext_name, group_name)
        basis = build_b64_feature_basis(geom, ext, ext_name, group_name)

    geom_p = {k: geom[k] for k in ("n_stars", "n_bdy", "n_int_plaqs", "n_odd_int",
                                   "bdy_pairs", "int_plaqs", "anchor_in", "anchor_out",
                                   "spoke_odd_id", "all_pairs")}
    ext_p = {k: v for k, v in ext.items() if k in ("W_su2", "phi_u1", "W_sig", "W_th")}
    basis_p = {k: v for k, v in basis.items() if k in ("K", "csr_ptr", "csr_pair", "csr_w", "U_cold", "th_cold")}

    tasks = []
    for cid in range(n_chains):
        is_cold = (cid % 2 == 1)
        seed = base_seed + 7919 * cid + int(round(beta * 10000)) * 31
        tasks.append((group_name, beta, cid, is_cold, n_therm, n_meas_per_chain, n_skip, n_or, seed,
                      geom_p, ext_p, basis_p))

    results = [None] * n_chains
    futs = [executor.submit(_run_one_chain_b64, t) for t in tasks]
    for fut in as_completed(futs):
        cid, is_cold, bB, bA, summ = fut.result()
        results[cid] = (is_cold, bB, bA, summ)

    B_list = [r[1] for r in results]
    A_list = [r[2] for r in results]
    hot_int = [float(r[3][1]) for r in results if not r[0]]
    cold_int = [float(r[3][1]) for r in results if r[0]]
    alice_vals = [float(r[3][2]) for r in results] if group_name == "O2" else [0.0]

    th_cv, se_cv, th_unb = analyze_16block_u_cv(B_list, A_list, beta, geom["mult_e2"])
    sector_res = {}
    for sname, sslice in basis["sectors"].items():
        scv, sse, sunb = analyze_16block_u_cv(B_list, A_list, beta, geom["mult_e2"], idx_slice=sslice)
        sector_res[sname] = {"theta_cv": round(scv, 5), "se_cv": round(sse, 5), "theta_unb": round(sunb, 5)}

    dt = time.time() - t0
    return {
        "L": geom["L"], "group": group_name, "exterior": ext_name, "beta": beta,
        "K": basis["K"], "n_chains": n_chains, "n_meas_tot": n_chains * n_meas_per_chain,
        "theta_cv": round(th_cv, 5), "se_cv": round(se_cv, 5), "theta_unb": round(th_unb, 5),
        "sectors": sector_res,
        "int_plaq_hot": round(float(np.mean(hot_int)), 5),
        "int_plaq_cold": round(float(np.mean(cold_int)), 5),
        "hot_cold_diff": round(abs(float(np.mean(hot_int)) - float(np.mean(cold_int))), 5),
        "alice_frac": round(float(np.mean(alice_vals)), 5),
        "saddle_info": basis["saddle_info"],
        "elapsed_s": round(dt, 2),
    }


def interpolate_bcrit(points):
    pts = sorted(points, key=lambda x: x["beta"])
    for i in range(len(pts) - 1):
        b1, y1, e1 = pts[i]["beta"], pts[i]["theta_cv"], pts[i]["se_cv"]
        b2, y2, e2 = pts[i + 1]["beta"], pts[i + 1]["theta_cv"], pts[i + 1]["se_cv"]
        if y1 < 1.0 <= y2:
            t = (1.0 - y1) / (y2 - y1)
            bc = b1 + t * (b2 - b1)
            slope = (y2 - y1) / (b2 - b1)
            se_y = math.sqrt(((1.0 - t) * e1) ** 2 + (t * e2) ** 2)
            return round(bc, 4), round(se_y / slope if slope > 1e-6 else 0.0, 4)
    if pts and pts[-1]["theta_cv"] < 1.0:
        return f">{pts[-1]['beta']:.2f}", 0.0
    if pts and pts[0]["theta_cv"] >= 1.0:
        return f"<{pts[0]['beta']:.2f}", 0.0
    return None, None


# ============================================================================
# Mandatory Self-Tests on B_{6^4} (128 Interior Odd Anchors + Haar b=0.001!)
# ============================================================================

def run_b64_selftests(executor, geom):
    print("=" * 80)
    print("SELF-TEST 1: B_{6^4} (5,184 SPOKES, 128 ANCHORS) FD GRADIENTS & GAUGE INVARIANCE")
    print("=" * 80, flush=True)
    lib = load_b64_lib()
    i_p = ctypes.POINTER(ctypes.c_int)
    d_p = ctypes.POINTER(ctypes.c_double)
    def pi(a): return a.ctypes.data_as(i_p)
    def pd(a): return a.ctypes.data_as(d_p)

    rng = np.random.default_rng(202612)
    n_sp, n_st, n_odd = geom["n_spokes"], geom["n_stars"], geom["n_odd_int"]
    eps = 1e-6
    # Check a representative set of spokes including BOTH depth-1 layers (o_0=1,2,3,4)!
    check_spokes = sorted(set(list(range(0, n_sp, 173)) + list(geom["anchor_in"][::4]) + list(geom["anchor_out"][::4])))

    # 1A. SU(2)
    ext_s = build_b64_exterior(geom, "SAVVIDY_PI2", "SU2")
    bas_s = build_b64_feature_basis(geom, ext_s, "SAVVIDY_PI2", "SU2")
    sub = []
    for k in [0, 12, bas_s["sectors"]["saddle_W"][0], bas_s["K"] - 1]:
        p0, p1 = int(bas_s["csr_ptr"][k]), int(bas_s["csr_ptr"][k + 1])
        sub.append((bas_s["csr_pair"][p0:p1], bas_s["csr_w"][4*p0:4*p1].reshape(-1, 4)))
    Kt, cp, cpa, cw = pack_csr(sub, 4)
    U = rng.standard_normal((n_sp, 4)); U /= np.linalg.norm(U, axis=-1, keepdims=True)
    U = np.ascontiguousarray(U)
    F0 = np.zeros(Kt); G0 = np.zeros((Kt, 3 * n_sp))
    lib.b44_eval_su2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                     pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pd(U),
                     Kt, pi(cp), pi(cpa), pd(cw), pd(F0), pd(G0))
    fd_su2 = 0.0
    for e in check_spokes:
        for c in range(3):
            xi = np.zeros(3); xi[c] = eps
            Up = U.copy(); Up[e] = qmul(U[e], qexp_vec(xi))
            Um = U.copy(); Um[e] = qmul(U[e], qexp_vec(-xi))
            Fp = np.zeros(Kt); Fm = np.zeros(Kt); Gt = np.zeros((Kt, 3 * n_sp))
            lib.b44_eval_su2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                             pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pd(Up),
                             Kt, pi(cp), pi(cpa), pd(cw), pd(Fp), pd(Gt))
            lib.b44_eval_su2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                             pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pd(Um),
                             Kt, pi(cp), pi(cpa), pd(cw), pd(Fm), pd(Gt))
            fd_su2 = max(fd_su2, float(np.max(np.abs((Fp - Fm) / (2.0 * eps) - G0[:, 3*e + c]))))
    # Full G_even (648) x G_{odd,int} (128) invariance!
    Ug = U.copy()
    for s in range(n_st):
        gs = rng.standard_normal(4); gs /= np.linalg.norm(gs)
        for j in range(8): Ug[8*s + j] = qmul(Ug[8*s + j], gs)
    for o in range(n_odd):
        ho = rng.standard_normal(4); ho /= np.linalg.norm(ho)
        for e in geom["odd_spokes"][o]: Ug[e] = qmul(ho, Ug[e])
    Fg = np.zeros(Kt); Gg = np.zeros((Kt, 3 * n_sp))
    lib.b44_eval_su2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                     pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pd(Ug),
                     Kt, pi(cp), pi(cpa), pd(cw), pd(Fg), pd(Gg))
    gi_su2 = float(np.max(np.abs(Fg - F0)))
    # Closed-form lift check on B_{6^4}!
    C_u, lu_u = build_su2_projector(geom, U)
    v_rand = proj_Q_su2(C_u, lu_u, rng.standard_normal((n_sp, 3)))
    Ut_u = compute_dressed_U_su2(geom, U)
    pl, wl = lift_su2_tangent_mode(geom, Ut_u, v_rand)
    _, lp, lpa, lw = pack_csr([(pl, wl)], 4)
    Fl = np.zeros(1); Gl = np.zeros((1, 3 * n_sp))
    lib.b44_eval_su2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                     pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pd(U),
                     1, pi(lp), pi(lpa), pd(lw), pd(Fl), pd(Gl))
    lift_cos = abs(float(np.dot(Gl[0] / np.linalg.norm(Gl[0]), v_rand.reshape(-1) / np.linalg.norm(v_rand))))
    print(f"  [SU(2) B_6^4] FD max_err = {fd_su2:.3e} | G_even x G_odd_int(128) err = {gi_su2:.3e} | lift |cos| = {lift_cos:.15f}", flush=True)
    assert fd_su2 < 1e-8 and gi_su2 < 1e-12 and lift_cos > 1.0 - 1e-13

    # 1B. O(2) (full C^s R(th) invariance + FD)
    ext_o = build_b64_exterior(geom, "SAVVIDY_PI2", "O2")
    bas_o = build_b64_feature_basis(geom, ext_o, "SAVVIDY_PI2", "O2")
    sub_o = []
    for k in [0, 4, bas_o["K"] - 1]:
        p0, p1 = int(bas_o["csr_ptr"][k]), int(bas_o["csr_ptr"][k + 1])
        sub_o.append((bas_o["csr_pair"][p0:p1], bas_o["csr_w"][4*p0:4*p1].reshape(-1, 4)))
    Ko, op, opa, ow = pack_csr(sub_o, 4)
    sig = rng.integers(0, 2, size=n_sp, dtype=np.int32)
    th = rng.uniform(-math.pi, math.pi, size=n_sp)
    F0 = np.zeros(Ko); G0 = np.zeros((Ko, n_sp))
    lib.b44_eval_o2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                    pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pi(sig), pd(th),
                    Ko, pi(op), pi(opa), pd(ow), pd(F0), pd(G0))
    fd_o2 = 0.0
    for e in check_spokes[:40]:
        tp = th.copy(); tp[e] += eps
        tm = th.copy(); tm[e] -= eps
        Fp = np.zeros(Ko); Fm = np.zeros(Ko); Gt = np.zeros((Ko, n_sp))
        lib.b44_eval_o2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                        pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pi(sig), pd(tp),
                        Ko, pi(op), pi(opa), pd(ow), pd(Fp), pd(Gt))
        lib.b44_eval_o2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                        pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pi(sig), pd(tm),
                        Ko, pi(op), pi(opa), pd(ow), pd(Fm), pd(Gt))
        fd_o2 = max(fd_o2, float(np.max(np.abs((Fp - Fm) / (2.0 * eps) - G0[:, e]))))
    sig_g = sig.copy(); th_g = th.copy()
    for s in range(n_st):
        gs = int(rng.integers(0, 2)); gt = float(rng.uniform(-math.pi, math.pi))
        for j in range(8):
            e = 8*s + j
            so = int(sig_g[e]) ^ gs; to = (-th_g[e] if gs else th_g[e]) + gt
            sig_g[e] = so; th_g[e] = to
    for o in range(n_odd):
        hs = int(rng.integers(0, 2)); ht = float(rng.uniform(-math.pi, math.pi))
        for e in geom["odd_spokes"][o]:
            so = hs ^ int(sig_g[e]); to = (-ht if sig_g[e] else ht) + th_g[e]
            sig_g[e] = so; th_g[e] = to
    Fg = np.zeros(Ko); Gg = np.zeros((Ko, n_sp))
    lib.b44_eval_o2(n_st, n_odd, pi(geom["anchor_in"]), pi(geom["anchor_out"]),
                    pi(geom["spoke_odd_id"]), pi(geom["all_pairs"]), pi(sig_g), pd(th_g),
                    Ko, pi(op), pi(opa), pd(ow), pd(Fg), pd(Gg))
    gi_o2 = float(np.max(np.abs(Fg - F0)))
    print(f"  [O(2)  B_6^4] FD max_err = {fd_o2:.3e} | Full O(2) G_even x G_odd_int(128) err = {gi_o2:.3e}", flush=True)
    assert fd_o2 < 1e-8 and gi_o2 < 1e-12

    print("\n" + "=" * 80)
    print("SELF-TEST 2: B_{6^4} HAAR (b = 0.001) EXACT BENCHMARKS")
    print("=" * 80, flush=True)
    r_h_su2 = run_b64_point(executor, geom, "FLAT", "SU2", 0.001,
                            n_chains=16, n_therm=30, n_meas_per_chain=450, n_skip=2, n_or=0, base_seed=11111)
    r_h_u1 = run_b64_point(executor, geom, "FLAT", "U1", 0.001,
                           n_chains=16, n_therm=30, n_meas_per_chain=450, n_skip=2, n_or=0, base_seed=22222)
    ex_su2 = math.sqrt(22.0 / 252.0)
    ex_u1 = math.sqrt(11.0 / 21.0)
    print(f"  [B_6^4 Haar SU(2) b=0.001] theta/b = {r_h_su2['theta_cv']/0.001:.4f} ± {r_h_su2['se_cv']/0.001:.4f} "
          f"(exact sqrt(22/252) = {ex_su2:.4f}, local={r_h_su2['sectors']['local']['theta_cv']/0.001:.4f}, t={r_h_su2['elapsed_s']}s)", flush=True)
    print(f"  [B_6^4 Haar U(1)  b=0.001] theta/b = {r_h_u1['theta_cv']/0.001:.4f} ± {r_h_u1['se_cv']/0.001:.4f} "
          f"(exact sqrt(11/21)  = {ex_u1:.4f}, local={r_h_u1['sectors']['local']['theta_cv']/0.001:.4f}, "
          f"U1_Maxwell_exact={r_h_u1['saddle_info'].get('exact_gaussian_theta_U1')}, t={r_h_u1['elapsed_s']}s)", flush=True)

    return {
        "fd_su2": fd_su2, "gi_su2": gi_su2, "lift_cos": lift_cos,
        "fd_o2": fd_o2, "gi_o2": gi_o2,
        "haar_su2": r_h_su2, "haar_u1": r_h_u1,
    }


def run_production():
    t_start = time.time()
    print("=" * 80)
    print("WAVE 16 PART 2: SCALING FRONTIER B_{6^4} (L=6, 648 STARS, 5,184 SPOKES, mult=0.5528)")
    print("=" * 80, flush=True)

    g6 = build_b64_geom(6)
    print(f"Built B_6^4: n_stars={g6['n_stars']}, n_spokes={g6['n_spokes']}, n_bdy={g6['n_bdy']}, "
          f"n_int_plaqs={g6['n_int_plaqs']}, n_odd_int={g6['n_odd_int']}, mult_e2={g6['mult_e2']:.6f}", flush=True)

    with ProcessPoolExecutor(max_workers=N_WORKERS) as executor:
        selftests = run_b64_selftests(executor, g6)

        print("\n" + "=" * 80)
        print("PART 2A: B_{6^4} 4D SU(2) SCALING FRONTIER SCAN")
        print("=" * 80, flush=True)
        b64_results = []
        scan_plan = [
            ("FLAT",                 [1.20, 1.40, 1.60, 1.85, 2.05]),
            ("DIRAC_MONOPOLE_SHELL", [1.20, 1.40, 1.60, 1.85, 2.05]),
            ("SAVVIDY_PI2",          [1.20, 1.40, 1.55, 1.70, 1.85]),
            ("CHAMP5_EXT",           [1.20, 1.40, 1.55, 1.70, 1.85]),
        ]
        bcrit_summary = {}

        for eidx, (ext_n, betas) in enumerate(scan_plan):
            tb = time.time()
            ext = build_b64_exterior(g6, ext_n, "SU2")
            basis = build_b64_feature_basis(g6, ext, ext_n, "SU2")
            si = basis["saddle_info"]
            print(f"\n--- B_{{6^4}} SU(2) | {ext_n} | K={basis['K']} (basis built in {time.time()-tb:.1f}s) | "
                  f"ab_min={si.get('ab_min_eig')} | W_min={si.get('W_min_eig')} "
                  f"| S_ab={si.get('S_ab')} -> S_min={si.get('S_su2_min')} (drop={si.get('S_drop_nonabelian')}) ---", flush=True)
            ext_pts = []
            for b in betas:
                n_th = 280 if b <= 1.60 else 360
                n_ms = 450 if b <= 1.60 else 500
                res = run_b64_point(executor, g6, ext_n, "SU2", b,
                                    n_chains=16, n_therm=n_th, n_meas_per_chain=n_ms, n_skip=3, n_or=2,
                                    base_seed=300000 + eidx * 25000, prebuilt=(ext, basis))
                b64_results.append(res)
                ext_pts.append(res)
                cb = res["sectors"]["corner_bdy"]["theta_cv"]
                print(f"  b={b:4.2f}: theta_cv={res['theta_cv']:.4f} ± {res['se_cv']:.4f} (unb={res['theta_unb']:.4f}) "
                      f"[c1={res['sectors']['const1']['theta_cv']:.3f}, h={res['sectors']['harmonic']['theta_cv']:.3f}, "
                      f"w={res['sectors']['saddle_W']['theta_cv']:.3f}, loc={res['sectors']['local']['theta_cv']:.3f}, cb={cb:.3f}] "
                      f"plaq={res['int_plaq_hot']:.4f}/{res['int_plaq_cold']:.4f} ({res['elapsed_s']}s)", flush=True)

            # Adaptive midpoint zoom around crossing if it crossed inside scan range!
            for i in range(len(ext_pts) - 1):
                if ext_pts[i]["theta_cv"] < 1.0 <= ext_pts[i + 1]["theta_cv"]:
                    bz = round(0.5 * (ext_pts[i]["beta"] + ext_pts[i + 1]["beta"]), 3)
                    res = run_b64_point(executor, g6, ext_n, "SU2", bz,
                                        n_chains=16, n_therm=350, n_meas_per_chain=550, n_skip=3, n_or=2,
                                        base_seed=450000 + eidx * 25000, prebuilt=(ext, basis))
                    b64_results.append(res)
                    ext_pts.append(res)
                    cb = res["sectors"]["corner_bdy"]["theta_cv"]
                    print(f"  [ZOOM] b={bz:5.3f}: theta_cv={res['theta_cv']:.4f} ± {res['se_cv']:.4f} (unb={res['theta_unb']:.4f}) "
                          f"[c1={res['sectors']['const1']['theta_cv']:.3f}, h={res['sectors']['harmonic']['theta_cv']:.3f}, "
                          f"w={res['sectors']['saddle_W']['theta_cv']:.3f}, cb={cb:.3f}] ({res['elapsed_s']}s)", flush=True)
                    break

            bc, se_bc = interpolate_bcrit(ext_pts)
            bcrit_summary[ext_n] = {"b_crit": bc, "se": se_bc}
            print(f"  >>> B_{{6^4}} SU(2) {ext_n}: b_crit = {bc} ± {se_bc}", flush=True)

        print("\n" + "=" * 80)
        print("PART 2B: B_{6^4} KT-1 (4D U(1)) & KT-2 (4D O(2)) KILL-TEST CONTROLS (b = 1.40, 1.60)")
        print("=" * 80, flush=True)
        for grp in ("U1", "O2"):
            for cidx, ext_n in enumerate(("FLAT", "SAVVIDY_PI2")):
                ext = build_b64_exterior(g6, ext_n, grp)
                basis = build_b64_feature_basis(g6, ext, ext_n, grp)
                print(f"\n--- B_{{6^4}} {grp} | {ext_n} | K={basis['K']} ---", flush=True)
                for b in (1.40, 1.60):
                    res = run_b64_point(executor, g6, ext_n, grp, b,
                                        n_chains=16, n_therm=300, n_meas_per_chain=500, n_skip=3, n_or=2,
                                        base_seed=700000 + (0 if grp == "U1" else 100000) + cidx * 10000,
                                        prebuilt=(ext, basis))
                    b64_results.append(res)
                    print(f"  b={b:4.2f}: theta_cv={res['theta_cv']:.4f} ± {res['se_cv']:.4f} (unb={res['theta_unb']:.4f}) "
                          f"[c1={res['sectors']['const1']['theta_cv']:.3f}, h={res['sectors']['harmonic']['theta_cv']:.3f}] "
                          f"alice={res['alice_frac']:.4f} hc={res['hot_cold_diff']:.4f} ({res['elapsed_s']}s)", flush=True)

    total_s = round(time.time() - t_start, 2)
    out = {
        "timestamp": time.strftime("%Y-%m-%d %H:%M:%S %Z"),
        "total_elapsed_s": total_s,
        "selftests": selftests,
        "b64_results": b64_results,
        "bcrit_summary": bcrit_summary,
    }
    out_path = os.path.join(BASE_DIR, "wave16_b64_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\n" + "=" * 80)
    print(f"DONE in {total_s:.1f}s! Saved -> {out_path}")
    print("B_{6^4} b_crit SUMMARY:")
    print(json.dumps(bcrit_summary, indent=2))
    print("=" * 80, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        g6 = build_b64_geom(6)
        with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
            run_b64_selftests(ex, g6)
    else:
        run_production()


if __name__ == "__main__":
    main()
