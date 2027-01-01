#!/usr/bin/env python3
"""
wave55_mechanism_discovery_lab.py

Wave 55 Mechanism Discovery Lab (12-Core C-Accelerated, spawn):
  Phase 0: Full Pre-Production Self-Tests (ST1a/b/c, ST2, ST3)
  Exp 1:   Exact Purely-3D 5^3 Ground Truth of Route A's Q_1(b; 5^3)
           (Theorem MH1D-1, Open Lemma 3D-Q1-SEED) across:
             - Wilson b_W in {0.842, 1.0111, 1.05, 1.15, 1.25, 1.35, 1.40, 1.50}
               for SU(2), KT-1 U(1), KT-2 TRUE O(2), plus MH5B-2 (0.2 cos + 10 cos 2)
             - Heat-Kernel b_HK in {0.92, 1.00, 1.15, 1.30, 1.40}
               for SU(2) exact HK & U(1) exact Villain HK
           Full shell-by-shell zero-bias Parseval all-pairs decomposition across
           ALL 3,500 unique simple loops + 75 P_5 + j=2,3 + 2,250 j=2-bridges
           + 2-plaq connected 4th cumulant + 3D correlation length xi_3D!
  Exp 2:   UV-to-IR Crossover Diagnostic of OpenAI #193 (WILSON_MAXWELL_WINDOW.md)
           on 8^4 (n=1,2,3,4; b=2.00,2.30,3.00,4.00,6.00) and
           12^4 (n=1,2,3,4,6; b=2.30,3.00,4.00,6.00) across SU(2) vs KT-1 U(1)
           vs KT-2 TRUE O(2), compared head-to-head against the EXACT finite-volume
           lattice free-Maxwell reference curves C_n^{free,loc}(k) & C_n^{free,P=0}(k).

Strictly self-contained inside mass_gap_swarm_20261221/route_f_formal_comp/.
All Monte Carlo measurements are strictly tagged EMPIRICAL DIAGNOSTIC.
"""

import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_NUM_THREADS"):
    os.environ[_v] = "1"

import ctypes
import json
import math
import multiprocessing as mp
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import iv as bessel_iv

HERE = os.path.dirname(os.path.abspath(__file__))
SO_EXP1 = os.path.join(HERE, "_wave55_3d_q1_seed_kernel.so")
SO_EXP2 = os.path.join(HERE, "_wave55_maxwell_window_kernel.so")
OUT_JSON = os.path.join(HERE, "wave55_mechanism_discovery_results.json")

# Thresholds from Route A Theorem MH1D-1 (Eq. 1.6)
Q1_THR_176 = math.sqrt(0.00267929)   # 0.0517618585...
Q1_THR_TAN = math.sqrt(0.003100)     # 0.0556776436...

# =============================================================================
# C Library Loaders
# =============================================================================
def _load_exp1_lib():
    lib = ctypes.CDLL(SO_EXP1)
    dp = ctypes.POINTER(ctypes.c_double)
    lib.get_num_orbits.argtypes = [ctypes.c_int]
    lib.get_num_orbits.restype = ctypes.c_int
    lib.st1_eval_orbits_and_gauge_check.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int,
        dp, dp, dp, dp
    ]
    lib.st1_parseval_verify.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int, dp, dp
    ]
    lib.run_3d_5cube_chain.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        dp, dp, dp, dp, dp, dp
    ]
    return lib

def _load_exp2_lib():
    lib = ctypes.CDLL(SO_EXP2)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st2_maxwell_gauge_check.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ip, dp
    ]
    lib.st3_measure_external_config.argtypes = [
        ctypes.c_int, dp, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ip, dp, dp, dp, dp
    ]
    lib.run_maxwell_window_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ip, dp, dp, dp, dp
    ]
    return lib

# =============================================================================
# Exact Character Weights & Orbit Classification for Exp 1 (3D 5^3)
# =============================================================================
LEN_31 = (
    [4] * 3 +    # 0..2:   1x1
    [6] * 6 +    # 3..8:   1x2
    [6] * 12 +   # 9..20:  L-bent
    [6] * 4 +    # 21..24: Petrie chair
    [8] * 3 +    # 25..27: 2x2
    [5] * 3      # 28..30: P_5
)

def exact_char_coeffs(grp, b):
    """Returns dict of normalized character convolution weights c_r(b)."""
    if grp == 0:
        # SU(2) Wilson: c_j = I_{j+1}(b) / I_1(b)
        i1 = float(bessel_iv(1, b))
        return {
            "c1": float(bessel_iv(2, b)) / i1,
            "c2": float(bessel_iv(3, b)) / i1,
            "c3": float(bessel_iv(4, b)) / i1,
        }
    elif grp == 4:
        # SU(2) exact Heat-Kernel: c_j = exp(-j(j+2)/(2 b_HK))
        return {
            "c1": math.exp(-3.0 / (2.0 * b)),
            "c2": math.exp(-8.0 / (2.0 * b)),
            "c3": math.exp(-15.0 / (2.0 * b)),
        }
    elif grp == 1:
        # U(1) Wilson: c_q = I_q(b) / I_0(b)
        i0 = float(bessel_iv(0, b))
        return {f"c{q}": float(bessel_iv(q, b)) / i0 for q in (1, 2, 3, 4)}
    elif grp == 5:
        # U(1) Villain HK: c_q = exp(-q^2 / (2 b_HK))
        return {f"c{q}": math.exp(-(q * q) / (2.0 * b)) for q in (1, 2, 3, 4)}
    elif grp == 2:
        # TRUE O(2) Wilson: c_det = (I_0-1)/(I_0+1), c_q = I_q/(I_0+1)
        i0 = float(bessel_iv(0, b))
        return {
            "cdet": (i0 - 1.0) / (i0 + 1.0),
            "c1": float(bessel_iv(1, b)) / (i0 + 1.0),
            "c2": float(bessel_iv(2, b)) / (i0 + 1.0),
            "c3": float(bessel_iv(3, b)) / (i0 + 1.0),
        }
    elif grp == 3:
        # MH5B-2: exp(0.2 cos t + 10.0 cos 2t) via 4096-pt exact midpoint rule on [0, pi]
        th = (np.arange(4096) + 0.5) * (math.pi / 4096.0)
        lw = 0.2 * np.cos(th) + 10.0 * np.cos(2.0 * th)
        lw -= np.max(lw)
        w = np.exp(lw)
        z0 = float(np.sum(w))
        return {f"c{q}": float(np.sum(w * np.cos(q * th))) / z0 for q in (1, 2, 3, 4)}
    raise ValueError(f"Unknown grp {grp}")

def orbit_weights_and_tags(grp, b):
    """
    Returns (d_vec[M], tags[M], is_p5[M], is_l4_fund[M]) matching _wave55_3d_q1_seed_kernel.c!
    Tags: 'L4', 'L6_1x2', 'L6_Lbent', 'L6_chair', 'L8_2x2', 'P5', 'j2_adj', 'j3_spin32', 'bridge_j2'
    """
    cc = exact_char_coeffs(grp, b)
    base_tag = (
        ["L4"] * 3 + ["L6_1x2"] * 6 + ["L6_Lbent"] * 12 +
        ["L6_chair"] * 4 + ["L8_2x2"] * 3 + ["P5"] * 3
    )
    d_list, tags, is_p5 = [], [], []
    if grp in (0, 4):
        c1, c2, c3 = cc["c1"], cc["c2"], cc["c3"]
        for k in range(31):
            d_list.append(c1 ** LEN_31[k])
            tags.append(base_tag[k])
            is_p5.append(k >= 28)
        for _ in range(3):
            d_list.append(c2 ** 4); tags.append("j2_adj"); is_p5.append(False)
        for _ in range(3):
            d_list.append(c3 ** 4); tags.append("j3_spin32"); is_p5.append(False)
        for _ in range(18):
            d_list.append(c2 * (c1 ** 6)); tags.append("bridge_j2"); is_p5.append(False)
    elif grp == 2:
        cd, c1, c2, c3 = cc["cdet"], cc["c1"], cc["c2"], cc["c3"]
        # 0..30: chi_det on all 31 loops; 31..61: chi_1 on all 31 loops
        for k in range(31):
            d_list.append(cd ** LEN_31[k])
            tags.append(base_tag[k])
            is_p5.append(k >= 28)
        for k in range(31):
            d_list.append(c1 ** LEN_31[k])
            tags.append(base_tag[k])
            is_p5.append(k >= 28)
        for _ in range(3):
            d_list.append(c2 ** 4); tags.append("j2_adj"); is_p5.append(False)
        for _ in range(3):
            d_list.append(c2 ** 5); tags.append("j2_adj"); is_p5.append(True)
        for _ in range(3):
            d_list.append(c3 ** 4); tags.append("j3_spin32"); is_p5.append(False)
    else:
        c1, c2, c3, c4 = cc["c1"], cc["c2"], cc["c3"], cc["c4"]
        # 0..61: q=1 (c,s) on 31 orbits
        for k in range(31):
            for _ in range(2):
                d_list.append(c1 ** LEN_31[k])
                tags.append(base_tag[k])
                is_p5.append(k >= 28)
        # 62..123: q=2 (c,s) on 31 orbits -> tag 'j2_adj' (charge-2 neutral photon sector!)
        for k in range(31):
            for _ in range(2):
                d_list.append(c2 ** LEN_31[k])
                tags.append("j2_adj")
                is_p5.append(k >= 28)
        # 124..129: q=3 on 1x1; 130..135: q=4 on 1x1
        for _ in range(6):
            d_list.append(c3 ** 4); tags.append("j3_spin32"); is_p5.append(False)
        for _ in range(6):
            d_list.append(c4 ** 4); tags.append("j3_spin32"); is_p5.append(False)
    return np.array(d_list, dtype=np.float64), tags, np.array(is_p5, dtype=bool)

def decompose_P_matrix_shells(P_mat, orb_var_diag, d_vec, tags, is_p5):
    """
    Exact non-overlapping shell partition of S1 = sum_{a,b} d_a d_b P_mat[a,b]
    so sum(shells) == S1_all_orbits to 1e-15!
    Priority hierarchy (higher shell absorbs cross-terms with lower shells):
      L4 -> L6_1x2/L6_Lbent/L6_chair -> L8_2x2 -> P5 -> j2_adj -> j3_spin32 -> bridge_j2
    And L4x6_{1x2, Lbent, chair} explicitly splits out the (L4, L6_*) cross-terms!
    """
    M = len(d_vec)
    W = np.outer(d_vec, d_vec) * P_mat
    total = float(np.sum(W))

    idx_by_tag = {}
    for i, t in enumerate(tags):
        idx_by_tag.setdefault(t, []).append(i)

    def block_sum(t1, t2):
        i1 = idx_by_tag.get(t1, [])
        i2 = idx_by_tag.get(t2, [])
        if not i1 or not i2:
            return 0.0
        return float(np.sum(W[np.ix_(i1, i2)]))

    # Exact L4 same-plaquette diagonal vs off-diagonal (distinct plaquettes)
    l4_idx = idx_by_tag.get("L4", [])
    l4_all = block_sum("L4", "L4")
    # Note: for O(2), L4 has BOTH chi_det and chi_1 on the same plaquette -> same-site 2x2 block!
    # orb_var_diag[a] is raw vA*vB; multiply by 125 (all L4 are 125-site orbits) for pure diag
    l4_diag = float(sum((d_vec[a] ** 2) * 125.0 * orb_var_diag[a] for a in l4_idx))
    l4_offdiag = l4_all - l4_diag

    l4x6_1x2 = 2.0 * block_sum("L4", "L6_1x2")
    l4x6_Lbent = 2.0 * block_sum("L4", "L6_Lbent")
    l4x6_chair = 2.0 * block_sum("L4", "L6_chair")

    l6_tags = ["L6_1x2", "L6_Lbent", "L6_chair"]
    l6_self = sum(block_sum(t1, t2) for t1 in l6_tags for t2 in l6_tags)

    lower_for_l8 = ["L4"] + l6_tags
    l8_2x2 = block_sum("L8_2x2", "L8_2x2") + 2.0 * sum(block_sum("L8_2x2", t) for t in lower_for_l8)

    lower_for_p5 = lower_for_l8 + ["L8_2x2"]
    p5_shell = block_sum("P5", "P5") + 2.0 * sum(block_sum("P5", t) for t in lower_for_p5)

    lower_for_j2 = lower_for_p5 + ["P5"]
    j2_shell = block_sum("j2_adj", "j2_adj") + 2.0 * sum(block_sum("j2_adj", t) for t in lower_for_j2)

    lower_for_j3 = lower_for_j2 + ["j2_adj"]
    j3_shell = block_sum("j3_spin32", "j3_spin32") + 2.0 * sum(block_sum("j3_spin32", t) for t in lower_for_j3)

    lower_for_br = lower_for_j3 + ["j3_spin32"]
    br_shell = block_sum("bridge_j2", "bridge_j2") + 2.0 * sum(block_sum("bridge_j2", t) for t in lower_for_br)

    shells = {
        "L4_diag": l4_diag,
        "L4_offdiag": l4_offdiag,
        "L4x6_1x2": l4x6_1x2,
        "L4x6_Lbent": l4x6_Lbent,
        "L4x6_chair": l4x6_chair,
        "L6_self": l6_self,
        "L8_2x2": l8_2x2,
        "P5": p5_shell,
        "j2_adj": j2_shell,
        "j3_spin32": j3_shell,
        "bridge_j2": br_shell,
    }
    check_sum = sum(shells.values())
    assert abs(check_sum - total) <= 1e-10 * max(1.0, abs(total)), (check_sum, total)
    shells["S1_all_orbits"] = total
    return shells

def solve_xi_3d(g0, g1, g2):
    """Exact periodic L=5 cosh mass & correlation length xi_3D = 1/m from slice correlator G(0,1,2)."""
    res = {}
    if g1 > 0.0 and g2 > 0.0 and g1 > g2:
        # G(1)/G(2) = cosh(3m/2) / cosh(m/2) = 2 cosh(m) - 1
        r12 = g1 / g2
        ch = 0.5 * (r12 + 1.0)
        if ch > 1.0:
            m12 = math.acosh(ch)
            res["m_12"] = m12
            res["xi_12"] = 1.0 / m12
    if g0 > 0.0 and g1 > 0.0 and g0 > g1:
        # G(0)/G(1) = cosh(5m/2) / cosh(3m/2), strictly increasing in m > 0
        target = g0 / g1
        lo, hi = 1e-6, 12.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            val = math.cosh(2.5 * mid) / math.cosh(1.5 * mid)
            if val < target:
                lo = mid
            else:
                hi = mid
        m01 = 0.5 * (lo + hi)
        res["m_01"] = m01
        res["xi_01"] = 1.0 / m01
    return res

# =============================================================================
# Exact Finite-Volume Lattice Free-Maxwell Reference Curve (Exp 2 & ST3)
# =============================================================================
def exact_lattice_free_maxwell(Ls, Lt, n_list):
    """
    Computes EXACT finite-volume lattice free-Maxwell expectations & normalized
    correlators for box windows n in n_list on Ls^3 x Lt:
      G_n^{free}(k, x) = (1/(Lt Ls^3)) sum_{p != 0} |w_hat_n(p_vec)|^2 * Pi_{12,12}(p) * exp(i p.x)
      E_free[Q_n] / N_col = G_n^{free}(0, 0)
      C_n^{free, loc}(k)  = (G_n^{free}(k, 0) / G_n^{free}(0, 0))^2   (lags k = 0..4)
      C_n^{free, P=0}(k)  = sum_{p_vec} G_tilde(k; p_vec)^2 / sum_{p_vec} G_tilde(0; p_vec)^2
    """
    p0 = 2.0 * math.pi * np.arange(Lt) / Lt
    ps = 2.0 * math.pi * np.arange(Ls) / Ls
    P0, P1, P2, P3 = np.meshgrid(p0, ps, ps, ps, indexing="ij")
    d0 = 4.0 * np.sin(0.5 * P0) ** 2
    d1 = 4.0 * np.sin(0.5 * P1) ** 2
    d2 = 4.0 * np.sin(0.5 * P2) ** 2
    d3 = 4.0 * np.sin(0.5 * P3) ** 2
    denom = d0 + d1 + d2 + d3
    pi12 = np.zeros_like(denom)
    mask = denom > 1e-14
    pi12[mask] = (d1[mask] + d2[mask]) / denom[mask]

    out = {}
    for n in n_list:
        # |sum_{u=0}^{n-1} exp(-i p u)|^2 / n
        w1d = np.zeros(Ls, dtype=np.float64)
        for ip, p in enumerate(ps):
            if abs(p) < 1e-14:
                w1d[ip] = float(n * n)
            else:
                w1d[ip] = (math.sin(0.5 * n * p) / math.sin(0.5 * p)) ** 2
        w1d /= float(n)  # so prod_j w1d = |n^{-3/2} sum|^2
        W3 = w1d[:, None, None] * w1d[None, :, None] * w1d[None, None, :]
        spec = pi12 * W3[None, :, :, :]  # [Lt, Ls, Ls, Ls]

        # G_tilde(k; p_vec) = (1/Lt) sum_{p0} spec(p0, p_vec) cos(p0 k)
        g_loc = []
        g_p0_var = []
        for k in range(5):
            ck = np.cos(p0 * k)[:, None, None, None]
            gtilde = np.mean(spec * ck, axis=0)  # [Ls, Ls, Ls]
            g_loc.append(float(np.mean(gtilde)))
            g_p0_var.append(float(np.mean(gtilde * gtilde) / (Ls ** 3)))

        c_loc = [(g_loc[k] / g_loc[0]) ** 2 for k in range(5)]
        c_p0 = [g_p0_var[k] / g_p0_var[0] for k in range(5)]
        m_loc = [math.log(c_loc[k - 1] / c_loc[k]) if c_loc[k] > 0 else float("nan") for k in range(1, 5)]
        m_p0 = [math.log(c_p0[k - 1] / c_p0[k]) if c_p0[k] > 0 else float("nan") for k in range(1, 5)]
        out[str(n)] = {
            "G0_per_color": g_loc[0],
            "Var_loc_per_2Ncol": g_loc[0] ** 2,
            "Var_p0_per_2Ncol": g_p0_var[0],
            "C_loc": c_loc,
            "C_p0": c_p0,
            "m_free_loc": m_loc,
            "m_free_p0": m_p0,
        }
    return out

# =============================================================================
# Phase 0: Pre-Production Self-Tests (ST1a/b/c, ST2, ST3)
# =============================================================================
def run_self_tests():
    t0 = time.time()
    lib1 = _load_exp1_lib()
    lib2 = _load_exp2_lib()
    res = {}

    # --- ST1a: Exact 3,500 pairwise-unique simple loop verification on 5^3 ---
    L = 5
    def canon_cycle(edges):
        # Canonical undirected cycle edge set (frozenset of undirected edges)
        return frozenset(edges)

    def trace_loop(s0, steps):
        x, y, z = s0
        edges = []
        verts = []
        for d, sgn in steps:
            verts.append((x, y, z))
            nx, ny, nz = x, y, z
            if d == 0: nx = (x + sgn) % L
            elif d == 1: ny = (y + sgn) % L
            else: nz = (z + sgn) % L
            e = ((x, y, z), (nx, ny, nz)) if (x, y, z) < (nx, ny, nz) else ((nx, ny, nz), (x, y, z))
            edges.append(e)
            x, y, z = nx, ny, nz
        assert (x, y, z) == s0, f"Loop not closed! {(x,y,z)} != {s0}"
        assert len(set(verts)) == len(steps), "Not a simple cycle (self-intersecting)!"
        assert len(set(edges)) == len(steps), "Repeated edge!"
        return canon_cycle(edges)

    all_cycles = set()
    counts = {}
    # 1. 1x1 (3 orbits)
    s_set = set()
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for d1, d2 in ((0,1), (0,2), (1,2)):
                    s_set.add(trace_loop((x,y,z), [(d1,1),(d2,1),(d1,-1),(d2,-1)]))
    counts["1x1"] = len(s_set); all_cycles |= s_set
    # 2. 1x2 (6 orbits)
    s_set = set()
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for dl, ds in ((0,1),(1,0),(0,2),(2,0),(1,2),(2,1)):
                    s_set.add(trace_loop((x,y,z), [(dl,1),(dl,1),(ds,1),(dl,-1),(dl,-1),(ds,-1)]))
    counts["1x2"] = len(s_set); all_cycles |= s_set
    # 3. L-bent (12 orbits)
    s_set = set()
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for d0 in range(3):
                    d1 = 1 if d0 == 0 else 0
                    d2 = 1 if d0 == 2 else 2
                    for s1, s2 in ((1,1),(1,-1),(-1,1),(-1,-1)):
                        s_set.add(trace_loop((x,y,z), [(d1,s1),(d0,1),(d1,-s1),(d2,s2),(d0,-1),(d2,-s2)]))
    counts["Lbent"] = len(s_set); all_cycles |= s_set
    # 4. Petrie chair (4 orbits)
    ch_specs = [
        ((1,0,0), [(1,1),(0,-1),(2,1),(1,-1),(0,1),(2,-1)]),
        ((0,0,0), [(1,1),(0,1),(2,1),(1,-1),(0,-1),(2,-1)]),
        ((1,1,0), [(1,-1),(0,-1),(2,1),(1,1),(0,1),(2,-1)]),
        ((1,0,1), [(1,1),(0,-1),(2,-1),(1,-1),(0,1),(2,1)]),
    ]
    s_set = set()
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for (dx,dy,dz), steps in ch_specs:
                    s_set.add(trace_loop(((x+dx)%L, (y+dy)%L, (z+dz)%L), steps))
    counts["chair"] = len(s_set); all_cycles |= s_set
    # 5. 2x2 (3 orbits)
    s_set = set()
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for d1, d2 in ((0,1),(0,2),(1,2)):
                    s_set.add(trace_loop((x,y,z), [(d1,1),(d1,1),(d2,1),(d2,1),(d1,-1),(d1,-1),(d2,-1),(d2,-1)]))
    counts["2x2"] = len(s_set); all_cycles |= s_set

    assert counts == {"1x1": 375, "1x2": 750, "Lbent": 1500, "chair": 500, "2x2": 375}, counts
    assert len(all_cycles) == 3500, f"Expected 3500 unique loops, got {len(all_cycles)}"
    res["ST1a_unique_loops"] = {"counts": counts, "total_unique": len(all_cycles), "pass": True}

    # --- ST1b: Gauge invariance across ALL 6 models + O(2) algebra + HK Chebyshev vs direct sum ---
    gi_errs = {}
    o2_alg_err = 0.0
    hk_err = 0.0
    for grp, name in ((0,"SU2_W"), (1,"U1_W"), (2,"O2_W"), (3,"MH5B2"), (4,"SU2_HK"), (5,"U1_Vil")):
        M = lib1.get_num_orbits(grp)
        bef = np.zeros(M * 125, dtype=np.float64)
        aft = np.zeros(M * 125, dtype=np.float64)
        o2e = ctypes.c_double(0.0)
        hkchk = np.zeros(6, dtype=np.float64)
        lib1.st1_eval_orbits_and_gauge_check(
            grp, 1.15, 1000 + grp, 5,
            bef.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            aft.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(o2e),
            hkchk.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        err = float(np.max(np.abs(bef - aft)))
        gi_errs[name] = err
        assert err < 1e-12, f"Gauge inv failed for {name}: {err}"
        if grp == 2:
            o2_alg_err = float(o2e.value)
            assert o2_alg_err < 1e-14, f"O(2) algebra err {o2_alg_err}"
        if grp == 4:
            # Verify Chebyshev HK logw against direct trig sum at b=1.15, q0 in {1.0, 0.37, -1.0}
            b_t = 1.15
            for idx, q0 in enumerate((1.0, 0.37, -1.0)):
                if abs(q0 - 1.0) < 1e-12:
                    s_su2 = sum((k + 1) ** 2 * math.exp(-k * (k + 2) / (2 * b_t)) for k in range(30))
                    s_u1 = 1.0 + 2.0 * sum(math.exp(-q * q / (2 * b_t)) for q in range(1, 30))
                elif abs(q0 + 1.0) < 1e-12:
                    s_su2 = sum(((-1) ** k) * (k + 1) ** 2 * math.exp(-k * (k + 2) / (2 * b_t)) for k in range(30))
                    s_u1 = 1.0 + 2.0 * sum(((-1) ** q) * math.exp(-q * q / (2 * b_t)) for q in range(1, 30))
                else:
                    th = math.acos(q0)
                    s_su2 = sum((k + 1) * math.exp(-k * (k + 2) / (2 * b_t)) * math.sin((k + 1) * th) / math.sin(th) for k in range(30))
                    s_u1 = 1.0 + 2.0 * sum(math.exp(-q * q / (2 * b_t)) * math.cos(q * th) for q in range(1, 30))
                hk_err = max(hk_err, abs(hkchk[idx] - math.log(s_su2)), abs(hkchk[3 + idx] - math.log(s_u1)))
            assert hk_err < 1e-13, f"HK Chebyshev err {hk_err}"
    res["ST1b_gauge_o2_hk"] = {
        "max_gauge_inv_errs": gi_errs,
        "o2_algebra_err": o2_alg_err,
        "hk_chebyshev_err": hk_err,
        "pass": True,
    }

    # --- ST1c: Exact Parseval 63-momentum C reducer vs Brute-Force translation-avg sum ---
    parseval_errs = {}
    for grp, name in ((0, "SU2_W"), (2, "O2_W"), (1, "U1_W")):
        M = lib1.get_num_orbits(grp)
        n_cfg = 24
        raw = np.zeros((n_cfg, M, 125), dtype=np.float64)
        P_c = np.zeros((M, M), dtype=np.float64)
        lib1.st1_parseval_verify(
            grp, 1.15, 2000 + grp, n_cfg,
            raw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            P_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        # Brute-force reference: 125 * sum_{Delta} C_A(Delta) * C_B(Delta) via numpy 3D FFT & direct shift!
        half = n_cfg // 2
        bessel = half / (half - 1.0)
        A = raw[:half].reshape(half, M, 5, 5, 5)
        B = raw[half:].reshape(half, M, 5, 5, 5)
        # Unitary 3D FFT in numpy
        fA = np.fft.fftn(A, axes=(2, 3, 4)) / math.sqrt(125.0)
        fB = np.fft.fftn(B, axes=(2, 3, 4)) / math.sqrt(125.0)
        # At p=0: center with Bessel; at p!=0: raw E[f_a conj(f_b)]
        mA0 = np.mean(fA[:, :, 0, 0, 0], axis=0)
        mB0 = np.mean(fB[:, :, 0, 0, 0], axis=0)
        CA = np.einsum("taxyz,tbxyz->abxyz", fA, np.conj(fA)) / half
        CB = np.einsum("taxyz,tbxyz->abxyz", fB, np.conj(fB)) / half
        CA[:, :, 0, 0, 0] = bessel * (CA[:, :, 0, 0, 0] - np.outer(mA0, np.conj(mA0)))
        CB[:, :, 0, 0, 0] = bessel * (CB[:, :, 0, 0, 0] - np.outer(mB0, np.conj(mB0)))
        P_ref = np.sum(np.real(CA * np.conj(CB)), axis=(2, 3, 4))
        rel = float(np.max(np.abs(P_c - P_ref)) / max(1.0, float(np.max(np.abs(P_ref)))))
        # ALSO verify direct spatial shift sum on 6 representative orbits (including 1x1 and P_5!)
        test_idx = [0, 1, 3, 9, 28, 29]
        max_sp_err = 0.0
        for a in test_idx:
            for b_i in test_idx:
                maA = np.mean(A[:, a]); mbA = np.mean(A[:, b_i])
                maB = np.mean(B[:, a]); mbB = np.mean(B[:, b_i])
                # Note: at p=0 we have Bessel factor, at p!=0 no Bessel -> check pure uncentered spatial shift identity
                # C_A_raw(dx,dy,dz) = (1/125) sum_x E_A[f_a(x) f_b(x+d)]
                # Exact relation: sum_p Re(CA_raw(p) conj(CB_raw(p))) == 125 * sum_d C_A_raw(d) C_B_raw(d)
                # Adjusting only p=0 gives exact match to P_c[a,b_i]!
                s_sp = 0.0
                for dx in range(5):
                    for dy in range(5):
                        for dz in range(5):
                            cA_d = float(np.mean(A[:, a] * np.roll(A[:, b_i], (-dx, -dy, -dz), axis=(1, 2, 3))))
                            cB_d = float(np.mean(B[:, a] * np.roll(B[:, b_i], (-dx, -dy, -dz), axis=(1, 2, 3))))
                            # Subtract p=0 raw = ma*mb and add p=0 Bessel-centered
                            cA_adj = cA_d - maA * mbA + (bessel - 1.0) * (float(np.mean(np.mean(A[:, a], axis=(1,2,3)) * np.mean(A[:, b_i], axis=(1,2,3)))) - maA * mbA)
                            cB_adj = cB_d - maB * mbB + (bessel - 1.0) * (float(np.mean(np.mean(B[:, a], axis=(1,2,3)) * np.mean(B[:, b_i], axis=(1,2,3)))) - maB * mbB)
                            s_sp += cA_adj * cB_adj
                max_sp_err = max(max_sp_err, abs(125.0 * s_sp - P_c[a, b_i]))
        parseval_errs[name] = {"fft_rel_err": rel, "direct_spatial_err": max_sp_err}
        assert rel < 1e-13 and max_sp_err < 1e-11, parseval_errs[name]

    # Quick b=0 Haar orthonormality check for SU(2) j=2 bridges!
    M0 = lib1.get_num_orbits(0)
    P0 = np.zeros(M0 * M0, dtype=np.float64)
    m0 = np.zeros(M0, dtype=np.float64)
    vd0 = np.zeros(M0, dtype=np.float64)
    gs0 = np.zeros(3, dtype=np.float64)
    tp0 = np.zeros(4, dtype=np.float64)
    sc0 = np.zeros(8, dtype=np.float64)
    lib1.run_3d_5cube_chain(
        0, 0.0, 9999, 0, 20, 4000, 1,
        P0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        m0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        vd0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        gs0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        tp0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        sc0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    # At b=0: every non-P5 orbit has Var = 1 -> 125 * vd0 ~ 125; P5 (scaled by 1/sqrt(5)) has 625*vd0 ~ 25!
    br_vars = [float(math.sqrt(max(0.0, vd0[a]))) for a in range(37, 55)]
    br_means = [float(m0[a]) for a in range(37, 55)]
    assert max(abs(x) for x in br_means) < 0.03, br_means
    assert max(abs(x - 1.0) for x in br_vars) < 0.04, br_vars
    res["ST1c_parseval_and_haar_bridges"] = {
        "parseval_errs": parseval_errs,
        "haar_b0_bridge_mean_max_abs": max(abs(x) for x in br_means),
        "haar_b0_bridge_var_min_max": [min(br_vars), max(br_vars)],
        "pass": True,
    }

    # --- ST2: Exp 2 #193 Gauge Invariance on 8^4 across SU(2), U(1), TRUE O(2) ---
    n_arr4 = (ctypes.c_int * 4)(1, 2, 3, 4)
    st2_errs = {}
    for grp, name in ((0, "SU2"), (1, "U1"), (2, "O2")):
        md = ctypes.c_double(0.0)
        lib2.st2_maxwell_gauge_check(grp, 8, 8, 2.30, 3000 + grp, 4, n_arr4, ctypes.byref(md))
        st2_errs[name] = float(md.value)
        assert md.value < 1e-12, f"ST2 gauge inv failed for {name}: {md.value}"
    res["ST2_maxwell_gauge_inv"] = {"max_errs": st2_errs, "pass": True}

    # --- ST3: Exact 4D-FFT Free Gaussian Maxwell Validation against C Kernel on 8^4! ---
    Ls, Lt = 8, 8
    ref_free = exact_lattice_free_maxwell(Ls, Lt, [1, 2, 3, 4])
    rng = np.random.default_rng(55003)
    b_big = 1.0e4
    inv_B = 1.0 / math.sqrt(b_big)
    p0 = 2.0 * math.pi * np.arange(Lt) / Lt
    ps = 2.0 * math.pi * np.arange(Ls) / Ls
    P0, P1, P2, P3 = np.meshgrid(p0, ps, ps, ps, indexing="ij")
    k2 = 4.0 * (np.sin(0.5 * P0)**2 + np.sin(0.5 * P1)**2 + np.sin(0.5 * P2)**2 + np.sin(0.5 * P3)**2)
    inv_sqrt_k2 = np.zeros_like(k2)
    inv_sqrt_k2[k2 > 1e-14] = 1.0 / np.sqrt(k2[k2 > 1e-14])

    n_samp = 120
    mq_acc = np.zeros(4)
    lc_acc = np.zeros((4, 5))
    p0_acc = np.zeros((4, 5))
    for _ in range(n_samp):
        # Sample 4 independent Feynman-gauge Gaussian link fields a_mu(x) via 4D FFT!
        # White real noise w has |w_hat(p)|^2 = V4 -> ifftn(w_hat / sqrt(k^2)) has cov 1/k^2!
        w = rng.normal(size=(4, Lt, Ls, Ls, Ls))
        a = np.real(np.fft.ifftn(np.fft.fftn(w, axes=(1,2,3,4)) * inv_sqrt_k2[None, ...], axes=(1,2,3,4)))
        th = a * inv_B  # [4, Lt, Ls, Ls, Ls]
        th_t = np.transpose(th, (1, 2, 3, 4, 0))  # [Lt, Ls, Ls, Ls, 4]
        U_flat = np.zeros((Lt, Ls, Ls, Ls, 4, 4), dtype=np.float64)
        U_flat[..., 0] = np.cos(th_t)
        U_flat[..., 1] = np.sin(th_t)
        mq = np.zeros(4); lc = np.zeros(20); pc = np.zeros(20); ps_out = np.zeros(2)
        lib2.st3_measure_external_config(
            1, U_flat.ravel().ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Ls, Lt, b_big, 4, n_arr4,
            mq.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            lc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ps_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        mq_acc += mq; lc_acc += lc.reshape(4, 5); p0_acc += pc.reshape(4, 5)
    mq_acc /= n_samp; lc_acc /= n_samp; p0_acc /= n_samp
    st3_ratios = {}
    for i, n in enumerate((1, 2, 3, 4)):
        rf = ref_free[str(n)]
        r_f = float(mq_acc[i] / rf["G0_per_color"])
        cov_loc = lc_acc[i] - mq_acc[i] ** 2
        cov_p0 = p0_acc[i] - mq_acc[i] ** 2
        r_wick = float(cov_loc[0] / (2.0 * rf["Var_loc_per_2Ncol"]))
        c_loc_k1 = float(cov_loc[1] / cov_loc[0])
        c_p0_k1 = float(cov_p0[1] / cov_p0[0])
        st3_ratios[str(n)] = {
            "R_F": r_f,
            "R_Wick": r_wick,
            "C_loc_k1_mc": c_loc_k1,
            "C_loc_k1_exact": rf["C_loc"][1],
            "C_p0_k1_mc": c_p0_k1,
            "C_p0_k1_exact": rf["C_p0"][1],
        }
        assert abs(r_f - 1.0) < 0.04, st3_ratios[str(n)]
        assert abs(c_p0_k1 - rf["C_p0"][1]) < 0.05, st3_ratios[str(n)]
    res["ST3_free_maxwell_validation"] = {"b_test": b_big, "n_samp": n_samp, "ratios": st3_ratios, "pass": True}
    res["elapsed_s"] = time.time() - t0
    res["ALL_PASS"] = True
    return res

# =============================================================================
# Experiment 1 Worker (Purely-3D 5^3 Exact Q_1 Ground Truth)
# =============================================================================
def _exp1_worker(job):
    grp, b, chain_idx, seed, start_cold, n_therm, n_meas, n_sep = job
    lib = _load_exp1_lib()
    M = lib.get_num_orbits(grp)
    P_mat = np.zeros((M, M), dtype=np.float64)
    orb_mean = np.zeros(M, dtype=np.float64)
    orb_vdiag = np.zeros(M, dtype=np.float64)
    g_slice = np.zeros(3, dtype=np.float64)
    two_plaq = np.zeros(4, dtype=np.float64)
    scalars = np.zeros(8, dtype=np.float64)

    lib.run_3d_5cube_chain(
        grp, b, seed, start_cold, n_therm, n_meas, n_sep,
        P_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        orb_mean.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        orb_vdiag.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        g_slice.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        two_plaq.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        scalars.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    d_vec, tags, is_p5 = orbit_weights_and_tags(grp, b)
    shells = decompose_P_matrix_shells(P_mat, orb_vdiag, d_vec, tags, is_p5)

    # 2-plaq connected excess (using dominant fundamental plaq weight u_dom)
    cc = exact_char_coeffs(grp, b)
    if grp == 3:
        u_dom = cc["c2"]  # MH5B-2 neutral charge-2 plaquette!
    else:
        u_dom = cc["c1"]
    d1 = u_dom ** 4
    opp_conn = 375.0 * (d1 ** 4) * float(two_plaq[0])
    vtx_conn = 750.0 * (d1 ** 4) * float(two_plaq[2])
    opp_cross = 4.0 * 375.0 * (d1 ** 3) * float(two_plaq[1])
    vtx_cross = 4.0 * 750.0 * (d1 ** 3) * float(two_plaq[3])
    two_plaq_conn_tot = opp_conn + vtx_conn + opp_cross + vtx_cross
    shells["2plaq_conn"] = two_plaq_conn_tot

    S1_tot = shells["S1_all_orbits"] + two_plaq_conn_tot
    mp = float(scalars[0])
    vp = float(scalars[1])

    # Exact vacuum-cloud cross correction from N-mode identity (1+2a+b)^N - 2(1+a)^N + 1
    # Note: for U(1)/O(2) we use exact plaq weight d1 (and cdet for O(2))
    if grp == 2:
        # O(2): plaq has both chi_det and chi_1 vacuum weights
        m_det = float(np.mean(orb_mean[0:3]))
        d_det = cc["cdet"] ** 4
        z2_local = 1.0 + d_det * (m_det ** 2) + d1 * (mp ** 2)
        N_alpha = 375.0 * ((d1 ** 2) * (mp ** 2) * vp) / (z2_local ** 2)
    else:
        z2_local = 1.0 + d1 * (mp ** 2)
        N_alpha = 375.0 * ((d1 ** 2) * (mp ** 2) * vp) / (z2_local ** 2)

    # Cap exponent to avoid overflow on explosive adversaries (e.g. MH5B-2 S1 ~ 1000!)
    if S1_tot < 50.0:
        q1_expm1 = math.expm1(S1_tot)
        da = math.expm1(min(50.0, N_alpha))
        delta_alpha = da * da + 2.0 * da * q1_expm1
        q1_full = q1_expm1 + delta_alpha
    else:
        q1_expm1 = float("inf")
        delta_alpha = float("inf")
        q1_full = float("inf")

    z2_lb1 = 1.0 + 375.0 * d1 * (mp ** 2)
    z2_prod = (z2_local ** 375) if (375.0 * math.log(z2_local) < 500.0) else float("inf")

    return {
        "grp": grp, "b": b, "chain_idx": chain_idx, "start_cold": start_cold,
        "shells": shells,
        "S1_tot": S1_tot,
        "Q1_expm1_only": q1_expm1,
        "delta_alpha": delta_alpha,
        "Q1_full": q1_full,
        "Q1_unnorm_div_Z2lb1_sq": S1_tot / (z2_lb1 ** 2),
        "Z2_lb1": z2_lb1,
        "Z2_prod": z2_prod,
        "mp": mp,
        "vp": vp,
        "chi2_mean": float(scalars[2]),
        "f_neg": float(scalars[3]),
        "sec_att": float(scalars[4]),
        "sec_skip": float(scalars[5]),
        "sec_acc": float(scalars[6]),
        "re_plaq": float(scalars[7]),
        "g_slice": [float(x) for x in g_slice],
    }

def run_exp1(pool):
    t0 = time.time()
    n_chains = 12
    n_therm = 400
    n_meas = 2000  # 1000 + 1000 split-half per chain -> 24,000 meas/point!
    n_sep = 4

    b_wilson = [0.842, 1.0111, 1.05, 1.15, 1.25, 1.35, 1.40, 1.50]
    b_hk = [0.92, 1.00, 1.15, 1.30, 1.40]

    # Point specs: (tag, grp, b, start_cold)
    points = []
    for b in b_wilson:
        points.append((f"SU2_W_b{b:.4f}", 0, b, 0))
        points.append((f"U1_W_b{b:.4f}",  1, b, 0))
        points.append((f"O2_W_b{b:.4f}",  2, b, 0))
    # O(2) cold-start check at b=1.50 to verify zero hysteresis!
    points.append(("O2_W_cold_b1.5000", 2, 1.50, 1))
    # MH5B-2 acid test
    points.append(("MH5B2_S12", 3, 1.0, 0))
    # Heat-Kernel SU(2) and Villain U(1)
    for b in b_hk:
        points.append((f"SU2_HK_b{b:.4f}", 4, b, 0))
        points.append((f"U1_Vil_b{b:.4f}", 5, b, 0))

    jobs = []
    for pi, (tag, grp, b, sc) in enumerate(points):
        for ci in range(n_chains):
            seed = 55100000 + pi * 100 + ci
            jobs.append((grp, b, ci, seed, sc, n_therm, n_meas, n_sep))

    print(f"[Exp 1] Submitting {len(jobs)} 3D 5^3 chain-jobs ({len(points)} points x {n_chains} chains)...", flush=True)
    raw_res = list(pool.map(_exp1_worker, jobs))

    # Aggregate by point
    summary = {}
    for pi, (tag, grp, b, sc) in enumerate(points):
        sub = raw_res[pi * n_chains : (pi + 1) * n_chains]
        cc = exact_char_coeffs(grp, b)
        def m_se(vals):
            arr = np.array(vals, dtype=np.float64)
            if not np.all(np.isfinite(arr)):
                return [None, None]
            return [float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(len(arr)))]

        sh_keys = list(sub[0]["shells"].keys())
        sh_agg = {k: m_se([r["shells"][k] for r in sub]) for k in sh_keys}
        g_sl = [float(np.mean([r["g_slice"][i] for r in sub])) for i in range(3)]
        g_sl_se = [float(np.std([r["g_slice"][i] for r in sub], ddof=1) / math.sqrt(n_chains)) for i in range(3)]
        xi_info = solve_xi_3d(g_sl[0], g_sl[1], g_sl[2])

        mp_m, mp_se = m_se([r["mp"] for r in sub])
        vp_m, vp_se = m_se([r["vp"] for r in sub])
        s1_m, s1_se = m_se([r["S1_tot"] for r in sub])
        q1_m, q1_se = m_se([r["Q1_full"] for r in sub])
        q1e_m, q1e_se = m_se([r["Q1_expm1_only"] for r in sub])
        da_m, da_se = m_se([r["delta_alpha"] for r in sub])
        q1_lb_m, q1_lb_se = m_se([r["Q1_unnorm_div_Z2lb1_sq"] for r in sub])
        z2lb_m, _ = m_se([r["Z2_lb1"] for r in sub])
        z2pr_m, _ = m_se([r["Z2_prod"] for r in sub])

        u1_ref = cc["c1"]
        mp_over_2u = (mp_m / (2.0 * u1_ref)) if (grp in (0, 4, 2) and u1_ref > 0) else (mp_m / (math.sqrt(2.0) * u1_ref) if u1_ref > 0 else None)

        # Effective status against Route A thresholds
        q1_eff = q1_m if (q1_m is not None) else float("inf")
        pass_176 = bool(q1_eff <= Q1_THR_176)
        pass_tan = bool(q1_eff <= Q1_THR_TAN)

        row = {
            "tag": tag, "grp": grp, "b": b, "start_cold": sc,
            "char_coeffs": cc,
            "mp": [mp_m, mp_se],
            "mp_over_2u": mp_over_2u,
            "vp": [vp_m, vp_se],
            "re_plaq": m_se([r["re_plaq"] for r in sub]),
            "f_neg": m_se([r["f_neg"] for r in sub]),
            "o2_sec_totals": {
                "att": float(sum(r["sec_att"] for r in sub)),
                "skip": float(sum(r["sec_skip"] for r in sub)),
                "acc": float(sum(r["sec_acc"] for r in sub)),
            },
            "Z2_lb1": z2lb_m,
            "Z2_prod_est": z2pr_m,
            "S1_tot": [s1_m, s1_se],
            "Q1_expm1_only": [q1e_m, q1e_se],
            "delta_alpha": [da_m, da_se],
            "Q1_full": [q1_m, q1_se],
            "Q1_unnorm_div_Z2lb1_sq": [q1_lb_m, q1_lb_se],
            "pass_176_005176": pass_176,
            "pass_TAN_005568": pass_tan,
            "margin_176": (Q1_THR_176 / q1_eff) if (q1_eff > 0 and math.isfinite(q1_eff)) else 0.0,
            "shells": sh_agg,
            "g_slice": g_sl,
            "g_slice_se": g_sl_se,
            "xi_3d": xi_info,
        }
        summary[tag] = row
        q_str = f"{q1_m:.5e}+/-{q1_se:.1e}" if q1_m is not None else f"INF(S1={s1_m:.2f})"
        xi_s = f"{xi_info.get('xi_12', xi_info.get('xi_01', 0.0)):.3f}"
        print(f"  {tag:18s} | S1={s1_m:10.3e} | Q1={q_str:19s} | 176:{'PASS' if pass_176 else 'FAIL'} | mp/2u={mp_over_2u if mp_over_2u else 0:.4f} | xi3D={xi_s}", flush=True)

    return {"elapsed_s": time.time() - t0, "thresholds": {"176": Q1_THR_176, "TAN": Q1_THR_TAN}, "points": summary}

# =============================================================================
# Experiment 2 Worker (#193 WILSON_MAXWELL_WINDOW.md on 8^4 & 12^4)
# =============================================================================
def _exp2_worker(job):
    grp, Ls, Lt, b, chain_idx, seed, start_cold, n_therm, n_meas, n_sep, n_or, n_list = job
    lib = _load_exp2_lib()
    n_cnt = len(n_list)
    n_arr = (ctypes.c_int * n_cnt)(*n_list)
    mq = np.zeros(n_cnt, dtype=np.float64)
    lc = np.zeros(n_cnt * 5, dtype=np.float64)
    p0 = np.zeros(n_cnt * 5, dtype=np.float64)
    ps = np.zeros(2, dtype=np.float64)
    lib.run_maxwell_window_chain(
        grp, Ls, Lt, b, seed, start_cold, n_therm, n_meas, n_sep, n_or,
        n_cnt, n_arr,
        mq.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ps.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "grp": grp, "Ls": Ls, "Lt": Lt, "b": b, "chain_idx": chain_idx,
        "mean_Q": mq.tolist(),
        "loc_corr": lc.reshape(n_cnt, 5).tolist(),
        "p0_corr": p0.reshape(n_cnt, 5).tolist(),
        "re_plaq": float(ps[0]),
        "f_neg": float(ps[1]),
    }

def run_exp2(pool):
    t0 = time.time()
    n_list_8 = [1, 2, 3, 4]
    n_list_12 = [1, 2, 3, 4, 6]
    ref_8 = exact_lattice_free_maxwell(8, 8, n_list_8)
    ref_12 = exact_lattice_free_maxwell(12, 12, n_list_12)

    # Specs: (tag, grp, Ls, Lt, b, start_cold, n_chains, n_therm, n_meas, n_sep, n_or, n_list)
    specs = []
    for b in (2.00, 2.30, 3.00, 4.00, 6.00):
        specs.append((f"L8_SU2_b{b:.2f}", 0, 8, 8, b, 0, 12, 100, 160, 2, 3, n_list_8))
        specs.append((f"L8_U1_b{b:.2f}",  1, 8, 8, b, 1, 12, 100, 160, 2, 3, n_list_8))
        specs.append((f"L8_O2_b{b:.2f}",  2, 8, 8, b, 1, 12, 100, 160, 2, 3, n_list_8))
    for b in (2.30, 3.00, 4.00, 6.00):
        specs.append((f"L12_SU2_b{b:.2f}", 0, 12, 12, b, 0, 6, 80, 72, 2, 3, n_list_12))
        specs.append((f"L12_U1_b{b:.2f}",  1, 12, 12, b, 1, 6, 80, 72, 2, 3, n_list_12))
        specs.append((f"L12_O2_b{b:.2f}",  2, 12, 12, b, 1, 6, 80, 72, 2, 3, n_list_12))

    jobs = []
    offsets = []
    for si, sp in enumerate(specs):
        tag, grp, Ls, Lt, b, sc, nc, nt, nm, ns, nor, nl = sp
        offsets.append((len(jobs), len(jobs) + nc))
        for ci in range(nc):
            seed = 55200000 + si * 100 + ci
            jobs.append((grp, Ls, Lt, b, ci, seed, sc, nt, nm, ns, nor, nl))

    print(f"\n[Exp 2] Submitting {len(jobs)} 4D Maxwell-window chain-jobs ({len(specs)} points across 8^4 & 12^4)...", flush=True)
    raw_res = list(pool.map(_exp2_worker, jobs))

    points = {}
    for si, sp in enumerate(specs):
        tag, grp, Ls, Lt, b, sc, nc, nt, nm, ns, nor, nl = sp
        a0, a1 = offsets[si]
        sub = raw_res[a0:a1]
        ref = ref_8 if Ls == 8 else ref_12
        n_col = 3 if grp == 0 else 1

        # Jackknife over independent chains for unbiased ratio & SE!
        mq_c = np.array([r["mean_Q"] for r in sub])         # [nc, n_cnt]
        lc_c = np.array([r["loc_corr"] for r in sub])       # [nc, n_cnt, 5]
        p0_c = np.array([r["p0_corr"] for r in sub])        # [nc, n_cnt, 5]
        re_p = [float(np.mean([r["re_plaq"] for r in sub])), float(np.std([r["re_plaq"] for r in sub], ddof=1) / math.sqrt(nc))]
        f_neg = [float(np.mean([r["f_neg"] for r in sub])), float(np.std([r["f_neg"] for r in sub], ddof=1) / math.sqrt(nc))]

        win_out = {}
        for i, n in enumerate(nl):
            rf = ref[str(n)]
            # Full estimate using overall mean_Q (eliminating within-chain mean-sq bias!)
            mq_all = float(np.mean(mq_c[:, i]))
            # Leave-one-out jackknife for SE of every derived ratio!
            def compute_metrics(mq_sub, lc_sub, p0_sub):
                mq = float(np.mean(mq_sub))
                cov_loc = np.mean(lc_sub, axis=0) - mq * mq
                cov_p0 = np.mean(p0_sub, axis=0) - mq * mq
                r_f = mq / (n_col * rf["G0_per_color"])
                # Wick kurtosis: Var(Q) / (2 (E Q)^2 / N_col)
                r_wick = float(cov_loc[0] / (2.0 * (mq ** 2) / n_col)) if mq > 0 else float("nan")
                c_loc = (cov_loc / cov_loc[0]).tolist() if cov_loc[0] > 0 else [float("nan")] * 5
                c_p0 = (cov_p0 / cov_p0[0]).tolist() if cov_p0[0] > 0 else [float("nan")] * 5
                rho_loc = [c_loc[k] / rf["C_loc"][k] for k in range(5)]
                rho_p0 = [c_p0[k] / rf["C_p0"][k] for k in range(5)]
                dm_p0 = []
                for k in range(1, 5):
                    if c_p0[k - 1] > 0 and c_p0[k] > 0:
                        dm_p0.append(math.log(c_p0[k - 1] / c_p0[k]) - rf["m_free_p0"][k - 1])
                    else:
                        dm_p0.append(float("nan"))
                return r_f, r_wick, c_loc, c_p0, rho_loc, rho_p0, dm_p0

            full = compute_metrics(mq_c[:, i], lc_c[:, i, :], p0_c[:, i, :])
            jk = []
            for j in range(nc):
                mask = np.arange(nc) != j
                jk.append(compute_metrics(mq_c[mask, i], lc_c[mask, i, :], p0_c[mask, i, :]))

            def jk_se(vals):
                arr = np.array(vals, dtype=np.float64)
                if not np.all(np.isfinite(arr)):
                    return None
                m = float(np.mean(arr))
                return float(math.sqrt(((nc - 1.0) / nc) * np.sum((arr - m) ** 2)))

            def clean_f(x):
                return float(x) if (x is not None and math.isfinite(x)) else None

            win_out[str(n)] = {
                "mean_Q": mq_all,
                "R_F": [clean_f(full[0]), jk_se([x[0] for x in jk])],
                "R_Wick": [clean_f(full[1]), jk_se([x[1] for x in jk])],
                "C_loc": [[clean_f(full[2][k]), jk_se([x[2][k] for x in jk])] for k in range(5)],
                "C_p0":  [[clean_f(full[3][k]), jk_se([x[3][k] for x in jk])] for k in range(5)],
                "rho_loc_vs_free": [[clean_f(full[4][k]), jk_se([x[4][k] for x in jk])] for k in range(5)],
                "rho_p0_vs_free":  [[clean_f(full[5][k]), jk_se([x[5][k] for x in jk])] for k in range(5)],
                "dm_p0_vs_free":   [[clean_f(full[6][k]), jk_se([x[6][k] for x in jk])] for k in range(4)],
            }

        points[tag] = {
            "tag": tag, "grp": grp, "Ls": Ls, "Lt": Lt, "b": b, "n_chains": nc,
            "re_plaq": re_p, "f_neg": f_neg, "windows": win_out,
        }
        # Compact live printout for n=1, 2, 3, 4 (and 6) at k=1 & k=2 rho_p0
        parts = []
        for n in nl:
            w = win_out[str(n)]
            rf_v = w["R_F"][0]
            rp1, rp1_e = w["rho_p0_vs_free"][1]
            rp2, rp2_e = w["rho_p0_vs_free"][2]
            parts.append(f"n={n}(RF={rf_v:.2f},r1={rp1:.2f},r2={rp2 if rp2 is not None else 0:.2f})")
        print(f"  {tag:14s} | fneg={f_neg[0]:.4f} | " + " ".join(parts), flush=True)

    return {
        "elapsed_s": time.time() - t0,
        "exact_free_maxwell_L8": ref_8,
        "exact_free_maxwell_L12": ref_12,
        "points": points,
    }

def main():
    t_start = time.time()
    print("=== WAVE 55 MECHANISM DISCOVERY LAB (12-CORE C-ACCELERATED, SPAWN) ===", flush=True)
    print("[Phase 0] Running Pre-Production Self-Tests (ST1a/b/c, ST2, ST3)...", flush=True)
    st = run_self_tests()
    print(f"  ST1a: {st['ST1a_unique_loops']['total_unique']}/3500 unique simple loops PASS", flush=True)
    print(f"  ST1b: max gauge inv err = {max(st['ST1b_gauge_o2_hk']['max_gauge_inv_errs'].values()):.2e}, O(2) alg = {st['ST1b_gauge_o2_hk']['o2_algebra_err']:.2e}, HK Cheb = {st['ST1b_gauge_o2_hk']['hk_chebyshev_err']:.2e} PASS", flush=True)
    print(f"  ST1c: Parseval rel errs = { {k: round(v['fft_rel_err'], 16) for k, v in st['ST1c_parseval_and_haar_bridges']['parseval_errs'].items()} }, b=0 bridge Var = {st['ST1c_parseval_and_haar_bridges']['haar_b0_bridge_var_min_max']} PASS", flush=True)
    print(f"  ST2:  #193 gauge inv max err = {max(st['ST2_maxwell_gauge_inv']['max_errs'].values()):.2e} PASS", flush=True)
    print(f"  ST3:  Exact 4D-FFT Free Maxwell R_F(1..4) = {[round(st['ST3_free_maxwell_validation']['ratios'][str(n)]['R_F'], 4) for n in (1,2,3,4)]} PASS ({st['elapsed_s']:.2f} s)\n", flush=True)

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        exp1 = run_exp1(pool)
        exp2 = run_exp2(pool)

    total_s = time.time() - t_start
    out = {
        "wave": 55,
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": total_s,
        "self_tests": st,
        "exp1_3d_5cube_q1_seed": exp1,
        "exp2_maxwell_window_193": exp2,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2, allow_nan=False)
    print(f"\n=== WAVE 55 COMPLETE in {total_s:.1f} s! Saved {OUT_JSON} (ALL_PASS=True) ===", flush=True)

if __name__ == "__main__":
    main()
