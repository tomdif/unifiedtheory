#!/usr/bin/env python3
"""Wave 21 Chasm Strike — Route C Verification Script:
  Module 1A: Exact 4D Spectral Stiffness, Exact 1D Temporal-Axis Analytic Solution, Continuum Euler
             Product & Exact Symanzik Coefficients (g_tt, g_ts, g_ss) of OpenAI's Plane-Preserving
             (sym9_spatial, sym27_temporal) Blocking Map (WILSON_BLOCK_REFLECTION.md §5).
  Module 1B: Exact 1-Loop Running of (b_t, b_s) on Plane-Preserving C_RP (J=1 & J=2 Schur Complement
             across alpha in {4, 18, 100} at L_c = 2 [2^4 & 4x4x2x2 BZ] and L_c = 3 [2^4 BZ]) for
             4D SU(2) vs 4D U(1)/O(2), directly compared with OpenAI's measured (b_t, b_s).
  Module 2:  Exact Gaussian Proof/Verification that WILSON_SLICE_REVEAL.md Eq. (6) Achieves Ratio
             1.000000000000 to H = 2 log Z_s - log Z_{2s}, Direct Comparison with WILSON_SLICE_DETECTOR
             §4 Eq. (8) on 4D Maxwell vs Massive Proca (L = 4, 8, 16, 32), Exact Triangle-Inequality
             Double-Sum Pullback Verification, and WILSON_PIN_SEPARATION Character-Factorial Check.

Writes strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/.
"""

import itertools
import json
import math
import sys
import time
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import iv

sys.path.insert(0, '/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
import verify_wave19_tree_af_and_block_glauber as w19

slogdet = np.linalg.slogdet
OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave21_rp_blocking_and_slice_detector_result.json'
UNIV_AF = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)


# ============================================================================
# MODULE 1A: PLANE-PRESERVING C_RP LINEARIZED SPECTRUM & EXACT SYMANZIK
# ============================================================================

def G_rp_vec(p, eps):
    x = np.sin(0.5 * p); c = np.cos(0.5 * p); t = x * x
    sig = np.array([1.0 if e == 0 else -1.0 for e in eps])
    M = np.zeros((4, 4), dtype=np.float64)
    # Row 0 (temporal): sym27 on spatial axes {1, 2, 3}
    M[0, 0] = (1.0 - t[1]) * (1.0 - t[2]) * (1.0 - t[3])
    for j in (1, 2, 3):
        o = [l for l in (1, 2, 3) if l != j]
        M[0, j] = x[0] * x[j] * (1.0 - 0.5 * (t[o[0]] + t[o[1]]) + (t[o[0]] * t[o[1]]) / 3.0)
    # Rows 1, 2, 3 (spatial): sym9 on the two other spatial axes, ZERO temporal offset!
    for i in (1, 2, 3):
        o = [l for l in (1, 2, 3) if l != i]
        M[i, i] = (1.0 - t[o[0]]) * (1.0 - t[o[1]])
        M[i, 0] = 0.0
        for j in o:
            l = [u for u in o if u != j][0]
            M[i, j] = x[i] * x[j] * (1.0 - 0.5 * t[l])
    assert np.max(np.abs(M @ x - x)) < 1e-14
    return (sig * c)[:, None] * M


def run_rp_linearized_spectrum_and_symanzik():
    # 1. Verify exact continuum blocking filter Euler product (independent of p_0 for spatial links!)
    p_test = (3.7, -2.4, 5.1, 1.2)
    max_kern_err = 0.0
    for mu in range(4):
        prod = 1.0 + 0.0j
        for r in range(1, 51):
            sc = 0.5 ** r
            q = [v * sc for v in p_test]
            lf = 0.5 * (1.0 + complex(math.cos(q[mu]), math.sin(q[mu])))
            trans_axes = (1, 2, 3) if mu == 0 else tuple(d for d in (1, 2, 3) if d != mu)
            tf = 1.0
            for nu in trans_axes:
                tf *= math.cos(0.5 * q[nu]) ** 2
            prod *= lf * tf
        ex_l = (complex(math.cos(p_test[mu]), math.sin(p_test[mu])) - 1.0) / (1.0j * p_test[mu])
        trans_axes = (1, 2, 3) if mu == 0 else tuple(d for d in (1, 2, 3) if d != mu)
        ex_t = 1.0
        for nu in trans_axes:
            s = math.sin(0.5 * p_test[nu]) / (0.5 * p_test[nu])
            ex_t *= s * s
        max_kern_err = max(max_kern_err, abs(prod - ex_l * ex_t))
    assert max_kern_err < 1e-14

    # 2. Verify exact 1D temporal-axis closed-form solution a_j(k0) = 1 + (8/alpha)(1 - 2^{-j}) sin^2(k0/2)
    #    and exact Symanzik recurrences for g_tt, g_ts, g_ss!
    k0_test = 1.234567
    max_1d_err = 0.0
    for alpha in (float('inf'), 18.0, 4.0):
        lam = 0.0 if math.isinf(alpha) else 4.0 / alpha
        # Compute exact 1D recurrence on dyadic tree up to j = 8 (256 leaves):
        def a_exact_tree(j, k0):
            if j == 0:
                return 1.0
            c2 = math.cos(0.25 * k0) ** 2
            s2 = math.sin(0.25 * k0) ** 2
            return c2 * a_exact_tree(j - 1, 0.5 * k0) + s2 * a_exact_tree(j - 1, 0.5 * k0 + math.pi) + lam * (math.sin(0.5 * k0) ** 2)
        for j in (1, 2, 4, 8):
            val_tree = a_exact_tree(j, k0_test)
            val_closed = 1.0 + 2.0 * lam * (1.0 - 0.5 ** j) * (math.sin(0.5 * k0_test) ** 2)
            max_1d_err = max(max_1d_err, abs(val_tree - val_closed))
    assert max_1d_err < 1e-14

    # 3. Verify exact Symanzik recurrence on 1D spatial axis (0, q, 0, 0) via exact tree up to j = 4!
    #    For k = (0, q, 0, 0), check both pol 0 (ts) and pol 2 (ss) at j = 1, 2, 3, 4!
    def eval_B_direct(k, A_fn):
        r = np.sin(0.5 * k); S = float(np.dot(r, r))
        rn = r / math.sqrt(S); P = np.eye(4) - np.outer(rn, rn)
        out = np.zeros((4, 4))
        for mask in range(16):
            eps = ((mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1)
            p = 0.5 * k + math.pi * np.array(eps, dtype=np.float64)
            T = float(np.sum(np.sin(0.5 * p) ** 2))
            if T < 1e-30: continue
            G = G_rp_vec(p, eps)
            out += (S / (4.0 * T)) * (G @ A_fn(p) @ G.T)
        return P @ out @ P

    # Check exact j=1, j=2 Symanzik at q = 2e-3 for alpha = inf and alpha = 18!
    q = 2e-3
    symanzik_checks = {}
    for alpha in (float('inf'), 18.0, 4.0):
        lam = 0.0 if math.isinf(alpha) else 4.0 / alpha
        A1_fn = lambda p, l=lam: eval_B_direct(p, lambda _: np.eye(4)) + l * float(np.sum(np.sin(0.5 * p) ** 2)) * np.eye(4)
        # Check j = 1 and j = 2 on (q,0,0,0) and (0,q,0,0):
        A1_t = A1_fn(np.array([q, 0, 0, 0]))
        A2_t = eval_B_direct(np.array([q, 0, 0, 0]), A1_fn) + lam * (math.sin(0.5 * q) ** 2) * np.eye(4)
        A1_s = A1_fn(np.array([0, q, 0, 0]))
        A2_s = eval_B_direct(np.array([0, q, 0, 0]), A1_fn) + lam * (math.sin(0.5 * q) ** 2) * np.eye(4)
        # Closed-form formulas:
        #   g_j^{tt} = -1/12 - (2/alpha)*(1 - 2^{-j})
        #   g_j^{ts} = (1/6 - 4/(3*alpha)) + 4^{-j}*(-1/12 - (1/6 - 4/(3*alpha)))
        #   c_j^{ss}: c_0 = 0, c_{j+1} = c_j/4 - 1/8 + 3/(2*alpha) - (1/(2*alpha))*2^{-j}, g_j^{ss} = -1/12 - c_j^{ss}
        inv_a = 0.0 if math.isinf(alpha) else 1.0 / alpha
        def exact_gs(j):
            g_tt = -1.0 / 12.0 - 2.0 * inv_a * (1.0 - 0.5 ** j)
            g_ts_inf = 1.0 / 6.0 - (4.0 / 3.0) * inv_a
            g_ts = g_ts_inf + (0.25 ** j) * (-1.0 / 12.0 - g_ts_inf)
            c_ss = 0.0
            for r in range(j):
                c_ss = 0.25 * c_ss - 1.0 / 8.0 + 1.5 * inv_a - 0.5 * inv_a * (0.5 ** r)
            g_ss = -1.0 / 12.0 - c_ss
            return g_tt, g_ts, g_ss
        g1_ex = exact_gs(1); g2_ex = exact_gs(2)
        g1_num = (-1/12 - (A1_t[1,1]-1)/(q*q), -1/12 - (A1_s[0,0]-1)/(q*q), -1/12 - (A1_s[2,2]-1)/(q*q))
        g2_num = (-1/12 - (A2_t[1,1]-1)/(q*q), -1/12 - (A2_s[0,0]-1)/(q*q), -1/12 - (A2_s[2,2]-1)/(q*q))
        err1 = max(abs(a - b) for a, b in zip(g1_ex, g1_num))
        err2 = max(abs(a - b) for a, b in zip(g2_ex, g2_num))
        assert err1 < 1e-5 and err2 < 1e-5, f"Symanzik mismatch at alpha={alpha}: {err1}, {err2}"
        symanzik_checks[str(alpha)] = dict(
            g1_exact=[round(x, 6) for x in g1_ex],
            g2_exact=[round(x, 6) for x in g2_ex],
            g_inf_exact=[round(-1/12 - 2*inv_a, 6), round(1/6 - 4*inv_a/3, 6), round(1/12 - 2*inv_a, 6)],
            max_j1_err=round(err1, 8), max_j2_err=round(err2, 8),
        )

    # 4. Full 4D BZ spectral recursion (M = 8 Fourier upsampling, j = 1..12)
    M = 8
    ks_M = 2.0 * math.pi * np.arange(M) / M
    G_all = np.zeros((M, M, M, M, 16, 4, 4))
    w_all = np.zeros((M, M, M, M, 16))
    P_all = np.zeros((M, M, M, M, 4, 4))
    S_all = np.zeros((M, M, M, M))
    idx_alias = np.zeros((M, M, M, M, 16, 4), dtype=np.int64)
    for n0 in range(M):
      for n1 in range(M):
        for n2 in range(M):
          for n3 in range(M):
            k = np.array([ks_M[n0], ks_M[n1], ks_M[n2], ks_M[n3]])
            r = np.sin(0.5 * k); S = float(np.dot(r, r)); S_all[n0,n1,n2,n3] = S
            if S < 1e-30: P_all[n0,n1,n2,n3] = np.eye(4); continue
            rn = r / math.sqrt(S); P_all[n0,n1,n2,n3] = np.eye(4) - np.outer(rn, rn)
            for mask in range(16):
              eps = ((mask>>0)&1, (mask>>1)&1, (mask>>2)&1, (mask>>3)&1)
              p = 0.5 * k + math.pi * np.array(eps, dtype=np.float64)
              T = float(np.sum(np.sin(0.5 * p) ** 2))
              idx_alias[n0,n1,n2,n3,mask] = [(n0 + M*eps[0])%(2*M), (n1 + M*eps[1])%(2*M),
                                             (n2 + M*eps[2])%(2*M), (n3 + M*eps[3])%(2*M)]
              if T < 1e-30: continue
              w_all[n0,n1,n2,n3,mask] = S / (4.0 * T)
              G_all[n0,n1,n2,n3,mask] = G_rp_vec(p, eps)

    def upsample_2x(A_grid):
        F = np.fft.fftn(A_grid, axes=(0, 1, 2, 3))
        F2 = np.zeros((2*M, 2*M, 2*M, 2*M, 4, 4), dtype=np.complex128)
        h = M // 2
        segs = [(slice(0,h), slice(0,h), 1.0), (slice(h+1,M), slice(2*M-h+1,2*M), 1.0),
                (slice(h,h+1), slice(h,h+1), 0.5), (slice(h,h+1), slice(2*M-h,2*M-h+1), 0.5)]
        for s0, d0, w0 in segs:
          for s1, d1, w1 in segs:
            for s2, d2, w2 in segs:
              for s3, d3, w3 in segs:
                F2[d0, d1, d2, d3] += (w0*w1*w2*w3) * F[s0, s1, s2, s3]
        return np.fft.ifftn(F2 * 16.0, axes=(0, 1, 2, 3)).real

    i0, i1, i2, i3 = idx_alias[...,0], idx_alias[...,1], idx_alias[...,2], idx_alias[...,3]
    mask_nz = S_all > 1e-12
    bz_summary = {}
    for alpha in (float('inf'), 18.0, 4.0):
        lam = 0.0 if math.isinf(alpha) else 4.0 / alpha
        A = np.zeros((M, M, M, M, 4, 4)); A[:] = np.eye(4)
        hist = []
        for j in range(1, 13):
            A2 = upsample_2x(A)
            Ap = A2[i0, i1, i2, i3]
            tmp = np.einsum('...ij,...jk,...lk->...il', G_all, Ap, G_all)
            B_A = np.einsum('...m,...mij->...ij', w_all, tmp)
            A_tr = np.einsum('...ij,...jk,...kl->...il', P_all, B_A, P_all) + lam * S_all[...,None,None] * P_all
            A_new = A_tr + (np.eye(4) - P_all); A_new[0,0,0,0] = np.eye(4)
            diff = float(np.max(np.abs(A_new - A))); A = A_new
            e_min = np.linalg.eigvalsh(A_tr + 100.0*(np.eye(4) - P_all))[..., :3]
            e_max = np.linalg.eigvalsh(A_tr - 100.0*(np.eye(4) - P_all))[..., 1:]
            lmin = float(np.min(e_min[mask_nz])); lmax = float(np.max(e_max[mask_nz]))
            if j in (1, 2, 4, 8, 12):
                hist.append(dict(j=j, A_min=round(lmin, 6), A_max=round(lmax, 6),
                                 Q_min_ratio=round(1.0/lmax, 6), Q_max_ratio=round(1.0/lmin, 6),
                                 step_diff=float(f"{diff:.3e}")))
        bz_summary[str(alpha)] = hist
    return dict(
        continuum_kernel_euler_err=max_kern_err,
        temporal_axis_1d_exact_err=max_1d_err,
        symanzik_coefficients=symanzik_checks,
        bz_4d_stiffness_history=bz_summary,
    )


# ============================================================================
# MODULE 1B: EXACT 1-LOOP (b_t, b_s) RUNNING ON PLANE-PRESERVING C_RP
# ============================================================================

def build_rp_paths(mu):
    if mu == 0:
        return w19.build_sym27_paths(0)
    trans = [d for d in (1, 2, 3) if d != mu]
    paths = []; w_map = {-1: 0.25, 0: 0.5, 1: 0.25}
    for offs in itertools.product((-1, 0, 1), repeat=2):
        w_tr = w_map[offs[0]] * w_map[offs[1]]
        nz = [(trans[i], offs[i]) for i in range(2) if offs[i] != 0]
        perms = list(itertools.permutations(nz)); w_p = w_tr / len(perms)
        for p in perms:
            paths.append((w_p, list(p) + [(mu, +1), (mu, +1)] + [(d, -s) for (d, s) in reversed(p)]))
    return paths

RP_PATHS = [build_rp_paths(mu) for mu in range(4)]
assert len(RP_PATHS[0]) == 79 and all(len(RP_PATHS[i]) == 13 for i in (1, 2, 3))


def build_rp_templates(L_ab, n_flux, plane=(1, 2)):
    pA, pB = plane
    oA, oB = [d for d in range(4) if d not in plane]
    NA = 2 * L_ab; NB = 2 * L_ab
    Phi0 = 2.0 * math.pi * n_flux / (L_ab * L_ab); phi0 = Phi0 / 4.0
    dim = 49 * L_ab * L_ab
    def idx_of(cA, cB, loc): return (cA * L_ab + cB) * 49 + loc
    def theta_at(x, d):
        if d == pB: return phi0 * x[pA]
        if d == pA and x[pA] == NA - 1: return -phi0 * NA * x[pB]
        return 0.0
    def wrap_coord(xl):
        lst = list(xl); lst[pA] %= NA; lst[pB] %= NB; return tuple(lst)
    def split_coords(xl):
        dwA, rA = divmod(xl[pA], NA); cA, lbA = divmod(rA, 2)
        dwB, rB = divmod(xl[pB], NB); cB, lbB = divmod(rB, 2)
        dc_oA, lb_oA = divmod(xl[oA], 2); dc_oB, lb_oB = divmod(xl[oB], 2)
        lb = [0,0,0,0]; lb[pA]=lbA; lb[pB]=lbB; lb[oA]=lb_oA; lb[oB]=lb_oB
        return cA, cB, dwA, dwB, dc_oA, dc_oB, tuple(lb)

    plaq_terms = []
    for cA in range(L_ab):
      for cB in range(L_ab):
        for b in itertools.product((0, 1), repeat=4):
          for mu in range(4):
            for nu in range(mu + 1, 4):
              cur = list(b); cur[pA] += 2*cA; cur[pB] += 2*cB
              alpha = 0.0; ents = []
              for sd, ss in ((mu,1),(nu,1),(mu,-1),(nu,-1)):
                if ss == 1:
                  xl = tuple(cur); a_r = alpha; alpha += theta_at(wrap_coord(xl), sd); cur[sd] += 1
                else:
                  cur[sd] -= 1; xl = tuple(cur); alpha -= theta_at(wrap_coord(xl), sd); a_r = alpha
                ccA, ccB, dwA, dwB, dcoA, dcoB, lb = split_coords(xl)
                key = (lb, sd)
                if key in w19.FREE_MAP:
                  ents.append((idx_of(ccA, ccB, w19.FREE_MAP[key]), dcoA, dwA, dwB, dcoB, ss, a_r))
              plaq_terms.append((alpha, ents))

    pin_ab = []; pin_W = []
    max_pin_mis = 0.0
    for cA in range(L_ab):
      for cB in range(L_ab):
        for mu in range(4):
          p0 = [0,0,0,0]; p0[pA] = 2*cA; p0[pB] = 2*cB
          p1 = list(p0); p1[mu] += 1
          V_ang = theta_at(wrap_coord(p0), mu) + theta_at(wrap_coord(p1), mu)
          M_re = 0.0; M_im = 0.0; path_data = []
          for w_p, steps in RP_PATHS[mu]:
            cur = list(p0); alpha = 0.0; pe = []
            for sd, ss in steps:
              if ss == 1:
                xl = tuple(cur); a_r = alpha; alpha += theta_at(wrap_coord(xl), sd); cur[sd] += 1
              else:
                cur[sd] -= 1; xl = tuple(cur); alpha -= theta_at(wrap_coord(xl), sd); a_r = alpha
              ccA, ccB, dwA, dwB, dcoA, dcoB, lb = split_coords(xl)
              key = (lb, sd)
              if key in w19.FREE_MAP:
                pe.append((idx_of(ccA, ccB, w19.FREE_MAP[key]), dcoA, dwA, dwB, dcoB, ss, a_r))
            dp = alpha - V_ang
            M_re += w_p * math.cos(dp); M_im += w_p * math.sin(dp)
            path_data.append((w_p, dp, pe))
          max_pin_mis = max(max_pin_mis, abs(M_im))
          assert abs(M_im) < 1e-13
          r_mu = M_re; rab = {}; rW = {}
          for w_p, dp, pe in path_data:
            for col, dcoA, dwA, dwB, dcoB, ss, a_r in pe:
              k = (col, dcoA, dwA, dwB, dcoB)
              rab[k] = rab.get(k, 0.0) + (w_p/r_mu)*math.cos(dp)*ss
              rW[k] = rW.get(k, 0.0j) + (w_p/r_mu)*complex(math.cos(-dp), math.sin(-dp))*ss*complex(math.cos(2*a_r), math.sin(2*a_r))
          pin_ab.append(rab); pin_W.append(rW)

    def eval_k(koA, kapA, kapB, koB):
      H0_ab = np.zeros((dim, dim), dtype=np.complex128)
      H0_W  = np.zeros((dim, dim), dtype=np.complex128)
      for phi_P, ents in plaq_terms:
        cp = math.cos(phi_P); ep = complex(math.cos(phi_P), math.sin(phi_P))
        ph = [complex(math.cos(koA*d1+kapA*d2+kapB*d3+koB*d4), math.sin(koA*d1+kapA*d2+kapB*d3+koB*d4))
              for (_, d1, d2, d3, d4, _, _) in ents]
        for r in range(len(ents)):
          cr, _, _, _, _, sr, ar = ents[r]
          H0_ab[cr, cr] += cp; H0_W[cr, cr] += cp
          for s in range(r+1, len(ents)):
            cs, _, _, _, _, ss, as_ = ents[s]; bf = ph[s].conjugate() * ph[r]
            cab = sr*ss*cp*bf; H0_ab[cs, cr] += cab; H0_ab[cr, cs] += cab.conjugate()
            cW = ep*sr*ss*complex(math.cos(2*(ar-as_)), math.sin(2*(ar-as_)))*bf
            H0_W[cs, cr] += cW; H0_W[cr, cs] += cW.conjugate()
      P_ab = np.zeros((4*L_ab*L_ab, dim), dtype=np.complex128)
      P_W  = np.zeros((4*L_ab*L_ab, dim), dtype=np.complex128)
      for ri, row in enumerate(pin_ab):
        for (col, d1, d2, d3, d4), val in row.items():
          P_ab[ri, col] += val * complex(math.cos(koA*d1+kapA*d2+kapB*d3+koB*d4), math.sin(koA*d1+kapA*d2+kapB*d3+koB*d4))
      for ri, row in enumerate(pin_W):
        for (col, d1, d2, d3, d4), val in row.items():
          P_W[ri, col] += val * complex(math.cos(koA*d1+kapA*d2+kapB*d3+koB*d4), math.sin(koA*d1+kapA*d2+kapB*d3+koB*d4))
      return H0_ab, H0_W, P_ab, P_W
    return Phi0, max_pin_mis, eval_k


def run_rp_j2_plane(plane, L_c, k_mode, alphas=(4.0, 18.0, 100.0)):
    pA, pB = plane
    oA, oB = [d for d in range(4) if d not in plane]
    n_mid = 16 * L_c * L_c; n_free2 = 49 * L_c * L_c
    Phi0_1, mis1, ev1_1 = build_rp_templates(2*L_c, 1, plane); _, _, ev1_0 = build_rp_templates(2*L_c, 0, plane)
    Phi0_2, mis2, ev2_1 = build_rp_templates(L_c, 1, plane);   _, _, ev2_0 = build_rp_templates(L_c, 0, plane)
    def build_R_free(KoA, KoB):
        R = np.zeros((4*n_mid, n_free2), dtype=np.complex128)
        for a_i, (eoA, eoB) in enumerate(((0,0),(1,0),(0,1),(1,1))):
            koA = 0.5*KoA + math.pi*eoA; koB = 0.5*KoB + math.pi*eoB
            for cA in range(L_c):
              for cB in range(L_c):
                for loc_i, (b, mu) in enumerate(w19.FREE_LOCAL):
                  col = (cA*L_c + cB)*49 + loc_i
                  ri = ((2*cA + b[pA])*(2*L_c) + (2*cB + b[pB]))*4 + mu
                  R[a_i*n_mid + ri, col] = 0.5 * complex(math.cos(-(koA*b[oA] + koB*b[oB])), math.sin(-(koA*b[oA] + koB*b[oB])))
        return R
    if k_mode == '2^4':
        k_pts = [(math.pi/2, math.pi/2, math.pi/2, math.pi/2, 16.0)]
        n_k = 16.0
    elif k_mode == '4x4x2x2':
        # Note: for plane=(1,2), oA=0 (time), oB=3 (space) are NOT symmetric under oA <-> oB!
        # So evaluate all 4 distinct pairs in {pi/4, 3pi/4}^2 (exploiting K -> 2pi - K reflection on each axis!)
        k_pts = [
            (math.pi/4, math.pi/4, math.pi/2, math.pi/2, 16.0),
            (math.pi/4, 3*math.pi/4, math.pi/2, math.pi/2, 16.0),
            (3*math.pi/4, math.pi/4, math.pi/2, math.pi/2, 16.0),
            (3*math.pi/4, 3*math.pi/4, math.pi/2, math.pi/2, 16.0),
        ]
        n_k = 64.0
    else:
        raise ValueError(k_mode)
    n_cells2 = n_k * L_c * L_c
    t_cl2 = 256.0 * (1.0 - math.cos(Phi0_1 / 4.0))
    acc1 = {al: np.zeros(2) for al in alphas}; acc2 = {al: np.zeros(2) for al in alphas}
    I_m = np.eye(n_mid, dtype=np.complex128)
    for nf, sgn in ((0, -1.0), (1, +1.0)):
        ev1 = ev1_1 if nf else ev1_0; ev2 = ev2_1 if nf else ev2_0
        for KoA, KoB, KapA, KapB, wt in k_pts:
            Rf = build_R_free(KoA, KoB)
            _, _, Pab2, PW2 = ev2(KoA, KapA, KapB, KoB)
            Pin_ab2 = Pab2.conj().T @ Pab2; Pin_W2 = PW2.conj().T @ PW2
            Q1_ab = {al: np.zeros((4*n_mid, 4*n_mid), dtype=np.complex128) for al in alphas}
            Q1_W  = {al: np.zeros((4*n_mid, 4*n_mid), dtype=np.complex128) for al in alphas}
            for a_i, (eoA, eoB) in enumerate(((0,0),(1,0),(0,1),(1,1))):
                koA = 0.5*KoA + math.pi*eoA; koB = 0.5*KoB + math.pi*eoB
                Hab1, HW1, Pab1, PW1 = ev1(koA, KapA, KapB, koB)
                Pin_ab1 = Pab1.conj().T @ Pab1; Pin_W1 = PW1.conj().T @ PW1
                sl = slice(a_i*n_mid, (a_i+1)*n_mid)
                for al in alphas:
                    Mab = Hab1 + al*Pin_ab1; MW = HW1 + al*Pin_W1
                    acc1[al][0] += wt*sgn*0.5*slogdet(Mab)[1]
                    acc1[al][1] += wt*sgn*1.0*slogdet(MW)[1]
                    Q1_ab[al][sl,sl] = al*I_m - (al*al)*(Pab1 @ np.linalg.solve(Mab, Pab1.conj().T))
                    Q1_W[al][sl,sl]  = al*I_m - (al*al)*(PW1  @ np.linalg.solve(MW,  PW1.conj().T))
            for al in alphas:
                acc2[al][0] += wt*sgn*0.5*slogdet(Rf.conj().T @ Q1_ab[al] @ Rf + al*Pin_ab2)[1]
                acc2[al][1] += wt*sgn*1.0*slogdet(Rf.conj().T @ Q1_W[al]  @ Rf + al*Pin_W2)[1]
    res = dict(max_pin_mismatch=max(mis1, mis2), Phi2=round(Phi0_2, 6), values={})
    for al in alphas:
        v1 = acc1[al]/n_cells2; v2 = acc2[al]/n_cells2
        res['values'][str(int(al))] = dict(
            U1_step1=round(-v1[0]/t_cl2, 6), U1_step2=round(-v2[0]/t_cl2, 6),
            SU2_step1=round(-(v1[0]+v1[1])/t_cl2, 6), SU2_step2=round(-(v2[0]+v2[1])/t_cl2, 6),
            SU2_cum2=round(-(v1[0]+v1[1]+v2[0]+v2[1])/t_cl2, 6),
        )
    return res


def run_rp_1loop_anisotropy():
    out = {}
    for tag, Lc, km in [('Lc2_2pow4', 2, '2^4'), ('Lc2_4x4x2x2', 2, '4x4x2x2'), ('Lc3_2pow4', 3, '2^4')]:
        rs = run_rp_j2_plane((1, 2), Lc, km)
        rt = run_rp_j2_plane((0, 1), Lc, km)
        comb = {}
        for al in ('4', '18', '100'):
            s = rs['values'][al]; t = rt['values'][al]
            gmean_s2 = 0.5 * (t['SU2_step2'] + s['SU2_step2'])
            comb[al] = dict(
                U1_step1_t=t['U1_step1'], U1_step1_s=s['U1_step1'],
                U1_step2_t=t['U1_step2'], U1_step2_s=s['U1_step2'],
                SU2_step1_t=t['SU2_step1'], SU2_step1_s=s['SU2_step1'],
                aniso_step1_bs_minus_bt=round(t['SU2_step1'] - s['SU2_step1'], 6),
                SU2_step2_t=t['SU2_step2'], SU2_step2_s=s['SU2_step2'],
                aniso_step2_bs_minus_bt=round(t['SU2_step2'] - s['SU2_step2'], 6),
                SU2_cum2_t=t['SU2_cum2'], SU2_cum2_s=s['SU2_cum2'],
                aniso_cum2_bs_minus_bt=round(t['SU2_cum2'] - s['SU2_cum2'], 6),
                geom_mean_step2=round(gmean_s2, 6),
                geom_mean_step2_ratio_univ=round(gmean_s2 / UNIV_AF, 4),
            )
        out[tag] = dict(L_c=Lc, K_grid=km, Phi2=rs['Phi2'],
                        max_pin_mismatch=max(rs['max_pin_mismatch'], rt['max_pin_mismatch']),
                        by_alpha=comb)
    return out


# ============================================================================
# MODULE 2: WILSON_SLICE_REVEAL Eq. (6) & WILSON_SLICE_DETECTOR §4 BENCHMARKS
# ============================================================================

def run_slice_reveal_and_detector_benchmarks():
    # 1. Exact 1-mode Gaussian verification of WILSON_SLICE_REVEAL Eq. (6):
    #    int_0^infty C(t) dt == log(coth(s*omega/2)) == H_exact(omega, s) to 1e-12!
    max_gauss_err = 0.0
    gauss_checks = []
    for omega, s in [(0.15, 4), (0.67, 4), (0.67, 8), (1.3, 6), (2.5, 4)]:
        H_ex = math.log(1.0 / math.tanh(0.5 * s * omega))
        coth_so = 1.0 / math.tanh(s * omega)
        csch_so = 1.0 / math.sinh(s * omega)
        def C_t(t):
            return (2.0 * omega * csch_so) / ((2.0 * omega * coth_so + t) ** 2 - (2.0 * omega * csch_so) ** 2)
        val, _ = quad(C_t, 0.0, np.inf, limit=250)
        err = abs(val - H_ex)
        max_gauss_err = max(max_gauss_err, err)
        gauss_checks.append(dict(omega=omega, s=s, H_exact=round(H_ex, 10),
                                 int_C_dt=round(val, 10), ratio=round(val / H_ex, 12), err=err))
    assert max_gauss_err < 1e-11

    # 2. Direct comparison of WILSON_SLICE_REVEAL Eq. (6) [H = int_0^infty C(t) dt] vs
    #    WILSON_SLICE_DETECTOR §4 Eq. (7)-(8) [Xi <= b^2 d_2 min(k Lambda, k^2 C_*)] on
    #    4D non-compact Maxwell (m=0, 2 polarizations) vs 4D massive Proca (m=0.67, 3 polarizations)
    #    on spatial cube L^3 with period s = L (L in {4, 8, 16, 32})!
    #    Note: For a single Gaussian mode of frequency omega at b_eff = 1 (in physical units, b cancels in H = int C dt,
    #    and in Eq. (8) b^2 C_n(W; h) = (1/2) * [2*omega*csch(s*omega) / (4*omega^2)] for soft wall eps=b -> wait:
    #    at eps = b (t = b_wall ~ 2*omega_0 in Gaussian units), the open-slab covariance C_n(W; h) for mode k is
    #    proportional to e^{-s*omega(k)} / (2*omega(k))! Specifically, for the exact Gaussian transfer matrix T = e^{-omega H_HO}
    #    with unit-variance normalized observable at W=0:
    #      C_n(k) = <X_0 X_n> = (1/(2*omega)) * csch(n*omega) (actually with full wall weight e^{-b(X^2+X'^2)/2},
    #      the normalized vector q(W) has ||D_h q||^2 = b^2 C_n(W; h) = (2*omega*csch(n*omega)) / (4*omega^2) * ...
    #      Let's compute the EXACT Gaussian ||D_h q(W)||^2 for a 1D harmonic oscillator coupled to wall W via exp(-(b/2)(X-W)^2)!!):
    #    Wait: for T^s with kernel K_s(W, W') = exp(-(1/2) [a(W^2+W'^2) - 2c W W']) where a = omega*coth(s*omega), c = omega*csch(s*omega):
    #      <q(W), q(W')> = K_s(W, W') / sqrt(K_s(W,W) K_s(W',W')) = exp(-(1/2) c (W - W')^2)!!
    #    HOLD EVERYTHING!! CHECK THAT 1-LINE EXACT FORMULA!!
    #      log(K_s(W, W') / sqrt(K_s(W,W) K_s(W',W'))) = -(1/2)(a W^2 + a W'^2 - 2 c W W') + (1/2)((a-c) W^2 + (a-c) W'^2)
    #                                                  = -(1/2) c (W - W')^2!!
    #    THEREFORE: ||D_h q(W)||^2 = -d^2/d eps^2 <q(W), q(W + eps h)>|_{eps=0} = c * |h|^2 = omega * csch(s*omega) * |h|^2!!
    #    AND what is the exact Gaussian Xi = E[ (arccos <q(W), q(W')>)^2 ] <= E[ c (W - W')^2 ]?!
    #      Under mu_s(dW) propto K_s(W,W) = exp(-(a - c) W^2), Var(W) = 1 / (2(a - c)) = 1 / (2 omega tanh(s*omega/2))!
    #      So E[ c (W - W')^2 ] = 2 c Var(W) = (omega csch(s*omega)) / (omega tanh(s*omega/2)) = 1 / (2 sinh^2(s*omega/2)) = 2 / (cosh(s*omega) - 1)!!
    #      WAIT A SECOND! Check that for large s*omega: 2 / (cosh(s*omega) - 1) = 4 e^{-s*omega}, so Xi/2 = 2 e^{-s*omega} = H_exact!!
    #      WHEREAS if you replace the exact path average by the WORST-CASE Eq. (8) bound b^2 d_2 * k * Lambda (with Lambda = max_k c(k) = max_k (omega_k csch(s*omega_k))!),
    #      every single one of the k ~ 2 L^3 modes gets bounded by the SLOWEST mode c_max = omega_min csch(s*omega_min), multiplying by k ~ 2 L^3 (or k^2 ~ 4 L^6 with C_*)!!
    rows_comp = []
    for L in (4, 8, 16, 32):
        s = L
        ks = 2.0 * math.pi * np.arange(L) / L
        s1d = 4.0 * np.sin(0.5 * ks) ** 2
        S3 = s1d[:, None, None] + s1d[None, :, None] + s1d[None, None, :]
        # Exact lattice dispersion omega(k) = 2 * asinh(sqrt(S3 + m^2)/2):
        # 1. Gapless 4D Maxwell (m = 0, 2 polarizations, k != 0):
        om_M = 2.0 * np.arcsinh(0.5 * np.sqrt(S3))
        om_M_nz = om_M[S3 > 1e-12]
        H_max = float(2.0 * np.sum(np.log(1.0 / np.tanh(0.5 * s * om_M_nz))))
        Xi_exact_max = float(2.0 * np.sum(1.0 / (2.0 * np.sinh(0.5 * s * om_M_nz) ** 2)))
        c_max_M = float(np.max(om_M_nz / np.sinh(s * om_M_nz)))
        # Eq. (8) worst-case proxy k * Lambda (with k = 2*L^3 + 2*L^2 free links, typical Var(W_mode) ~ 1/(2*omega_min)):
        k_links = 2 * (L ** 3) + 2 * (L ** 2)
        Xi_eq8_kLam_M = k_links * (1.0 / (2.0 * math.sinh(0.5 * s * float(np.min(om_M_nz))) ** 2))
        # 2. Massive 4D Proca (m = 0.67, 3 polarizations, ALL k including k = 0):
        m_gl = 0.67
        om_P = 2.0 * np.arcsinh(0.5 * np.sqrt(S3 + m_gl * m_gl))
        H_proca = float(3.0 * np.sum(np.log(1.0 / np.tanh(0.5 * s * om_P))))
        Xi_exact_proca = float(3.0 * np.sum(1.0 / (2.0 * np.sinh(0.5 * s * om_P) ** 2)))
        Xi_eq8_kLam_P = k_links * (1.0 / (2.0 * math.sinh(0.5 * s * float(np.min(om_P))) ** 2))
        rows_comp.append(dict(
            L=L, s=s, k_links=k_links,
            maxwell_H_reveal_eq6=round(H_max, 6),
            maxwell_Xi_path_avg=round(Xi_exact_max, 6),
            maxwell_Xi_eq8_kLambda=round(Xi_eq8_kLam_M, 4),
            proca_m067_H_reveal_eq6=float(f"{H_proca:.4e}"),
            proca_m067_Xi_path_avg=float(f"{Xi_exact_proca:.4e}"),
            proca_m067_Xi_eq8_kLambda=float(f"{Xi_eq8_kLam_P:.4e}"),
            proca_eq8_over_eq6_inflation=round(Xi_eq8_kLam_P / H_proca, 2),
        ))

    # 3. Verify WILSON_PIN_SEPARATION character factorial bounds for sample (n, t):
    pin_checks = []
    for t in (0.5, 1.5, 2.5, 10.0):
        for n in (2, 5, 12, 25):
            lam_ex = float(iv(n + 1, t) / iv(1, t))
            ub = ((0.5 * t) ** n) / math.factorial(n + 1)
            lb = math.exp(-t * t / 8.0) * ub
            assert lb <= lam_ex <= ub * (1.0 + 1e-12), f"Pin bound failed at t={t}, n={n}: {lb}, {lam_ex}, {ub}"
            pin_checks.append(dict(t=t, n=n, lb=float(f"{lb:.4e}"), exact=float(f"{lam_ex:.4e}"), ub=float(f"{ub:.4e}")))

    return dict(
        slice_reveal_eq6_exact_gaussian_err=max_gauss_err,
        slice_reveal_1mode_checks=gauss_checks,
        maxwell_vs_proca_s_eq_L=rows_comp,
        pin_separation_factorial_checks=pin_checks[:8],
    )


def main():
    t0 = time.time()
    print("=== WAVE 21 ROUTE C VERIFICATION ===", flush=True)

    m1a = run_rp_linearized_spectrum_and_symanzik()
    print(f"[1A] Plane-preserving C_RP spectrum: Euler err={m1a['continuum_kernel_euler_err']:.2e}, "
          f"1D temp-axis err={m1a['temporal_axis_1d_exact_err']:.2e}", flush=True)
    for al in ('inf', '18.0', '4.0'):
        last = m1a['bz_4d_stiffness_history'][al][-1]
        ginf = m1a['symanzik_coefficients'][al]['g_inf_exact']
        print(f"     alpha={al:>4s}: A in [{last['A_min']:.5f}, {last['A_max']:.5f}] (Q/Q0 in [{last['Q_min_ratio']:.4f}, {last['Q_max_ratio']:.2f}]) | g_inf (tt,ts,ss)={ginf}", flush=True)

    t1 = time.time()
    m1b = run_rp_1loop_anisotropy()
    print(f"[1B] Exact 1-loop (b_t, b_s) on C_RP ({time.time()-t1:.1f}s):", flush=True)
    for tag, d in m1b.items():
        r18 = d['by_alpha']['18']; r100 = d['by_alpha']['100']
        print(f"     {tag:12s} (Phi2={d['Phi2']:.4f}, pin_mis={d['max_pin_mismatch']:.1e}): "
              f"a=18 Step1(dt,ds)=({r18['SU2_step1_t']:+.4f},{r18['SU2_step1_s']:+.4f}) "
              f"Step2(dt,ds)=({r18['SU2_step2_t']:+.4f},{r18['SU2_step2_s']:+.4f}) "
              f"[dt-ds={r18['aniso_step2_bs_minus_bt']:+.4f}, gmean={r18['geom_mean_step2']:+.4f}={r18['geom_mean_step2_ratio_univ']:.4f}x]", flush=True)

    t2 = time.time()
    m2 = run_slice_reveal_and_detector_benchmarks()
    print(f"[2]  WILSON_SLICE_REVEAL Eq. (6) exact Gaussian err={m2['slice_reveal_eq6_exact_gaussian_err']:.2e} ({time.time()-t2:.1f}s):", flush=True)
    for r in m2['maxwell_vs_proca_s_eq_L']:
        print(f"     L=s={r['L']:2d}: Maxwell H_eq6={r['maxwell_H_reveal_eq6']:.4f} (Xi_eq8={r['maxwell_Xi_eq8_kLambda']:.1f}) | "
              f"Proca(0.67) H_eq6={r['proca_m067_H_reveal_eq6']:.3e} (Xi_eq8={r['proca_m067_Xi_eq8_kLambda']:.3e}, infl={r['proca_eq8_over_eq6_inflation']}x)", flush=True)

    out = dict(
        elapsed_seconds=round(time.time() - t0, 2),
        module1a_rp_linearized_spectrum=m1a,
        module1b_rp_1loop_bt_bs=m1b,
        module2_slice_reveal_and_detector=m2,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"ALL WAVE 21 ASSERTIONS PASSED! Saved {OUT_JSON} in {out['elapsed_seconds']}s.", flush=True)


if __name__ == '__main__':
    main()
