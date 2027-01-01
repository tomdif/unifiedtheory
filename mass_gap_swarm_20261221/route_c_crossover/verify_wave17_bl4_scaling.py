#!/usr/bin/env python3
"""Wave 17 Chasm Strike — Route C Verification Script:
  Module 1 (Target C17-1a):
      - Exact B_{L^4} combinatorics (N_full = 12 L^4, N_int = 12(L-1)^2 L^2, N_bdy = 12 L^2(2L-1)),
        direct verification of uniform covering multiplicities m_full = L^4, m_int = (L-1)^2 L^2,
        m_bdy = L^2(2L-1) and exact max time step Delta_t_max = L on T_{2L}^4 (L = 2, 4).
      - Exact evasion of WILSON_BLOCK_OBSTRUCTION.md (A >= sqrt(12/7)) already at L = 4
        (theta_obs(4) = (sqrt(7)/4)*sqrt(12/7) = sqrt(3)/2 = 0.8660 < 1!).
  Module 2 (Target C17-1b):
      - Exact sparse-Lanczos 4D lattice Maxwell (m = 0) & Proca (m > 0) benchmarks on B_{L^4}
        for L = 2, 4, 6: verifies exact constant-1-form bound theta^{Maxwell}(B_{L^4}) >= 1.000000
        (actual theta = 1.3416, 2.0052, 1.9226 >= 1!) while massive Proca saturates a_full = O(m^{-1/2})
        and drives theta = O((m L)^{-1/2}) strictly below 1 (0.7567 -> 0.5988 -> 0.5040 at m = 1.5;
        turnover at L = 6 for m = 0.50 and m = 0.25!).
  Module 3 (Target C17-1c):
      - Exact Brandt-Neri W^+- tachyonic spectrum & boundary coupling on DIRAC_MONOPOLE_SHELL
        for 3D slice L = 2, 4, 6 (exponential core localization: 1.720 -> 0.0802 -> 0.00444!)
        and 4D B_{L^4} L = 2, 4 (1D worldline standing waves: [-0.322742] at L=2;
        [-1.628244, -0.635466] at L=4 matching -2.0064 + 4 sin^2(n pi / 10)!).
  Module 4 (Target C17-2):
      - Exact 3x3 gauge-invariant 3D lattice Maxwell Fourier-mode anatomy of R_0 on 32^3 x 16 (w = 8):
        proves 99.999978% of photon MI sits in the coarse IR Brillouin zone |k_i| < pi/2, proves the
        exact 7-alias annihilation identity F^{sym9}(pi q) = 0_{3x3} for all q in {0,1}^3 \ {0}
        (while thin straight-path pi_1 leaves O(1) = 2 aliasing on all 3 transverse UV aliases),
        slashing exact gauge-invariant Maxwell R_0 by 350.34x (0.681677 -> 0.001946, 34.15% -> 0.098%)
        while keeping universal rank-nullity ker(Z) = 7/8 (stride-2) / 125/128 (cell-64)!

Runs cleanly on 1 CPU core (< 20 seconds) and writes strictly inside route_c_crossover/.
"""

import itertools
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import lil_matrix, eye as speye
from scipy.sparse.linalg import splu, eigsh, LinearOperator

OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave17_bl4_scaling_result.json'

PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
assert len(PAIRS_8) == 24


# ============================================================================
# MODULE 1: EXACT B_{L^4} COMBINATORICS, UNIFORMITY & OBSTRUCTION EVASION
# ============================================================================

def verify_bl4_geometry_and_evasion():
    """Verify exact B_{L^4} counts, uniform covering multiplicities on T_{2L}^4 (L = 2, 4),
    exact Delta_t_max = L, and evasion of WILSON_BLOCK_OBSTRUCTION.md (A >= sqrt(12/7))."""
    geom_table = []
    for L in (2, 4, 6, 8, 12):
        n_even = (L ** 4) // 2
        n_full = 12 * (L ** 4)
        n_int = 12 * ((L - 1) ** 2) * (L ** 2)
        n_bdy = 12 * (L ** 2) * (2 * L - 1)
        assert n_int + n_bdy == n_full
        mult = math.sqrt(2 * L - 1) / L
        # WILSON_BLOCK_OBSTRUCTION.md asymptotic lower bound A >= sqrt(12/7) (R = 7/24):
        theta_at_block_obstruction = mult * math.sqrt(12.0 / 7.0)
        # At b = 3.551 (OpenAI's exact A = 1 threshold in Table 1, R = 7/24):
        geom_table.append(dict(
            L=L, even_stars=n_even, spokes=4 * (L ** 4),
            N_full=n_full, N_int=n_int, N_bdy=n_bdy,
            Delta_t_max=L,
            mult_sqrt_2Lm1_over_L=round(mult, 6),
            theta_vs_WBO_asymp_sqrt12_7=round(theta_at_block_obstruction, 6),
            evades_WBO_asymp=bool(theta_at_block_obstruction < 1.0),
        ))

    # Direct verification of uniform covering multiplicities on T_{2L}^4 for L = 2 (T_4^4) and L = 4 (T_8^4):
    # For a fixed corner pair pi = (p, v) with p in plane (mu, nu) and opposite even corner v',
    # directly loop over ALL (2L)^4 translated cubes x + [0, L-1]^4 on T_{2L}^4 and count!
    uniform_checks = {}
    for L in (2, 4):
        M = 2 * L
        # Test all 6 planes (mu, nu): timelike (mu = 0) attains Delta_t_max = L; spatial (mu >= 1) attains L - 1!
        global_max_dt = 0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                v = (0, 0, 0, 0)
                vp = [0, 0, 0, 0]; vp[mu] = 1; vp[nu] = 1; vp = tuple(vp)
                m_full = 0; m_int = 0; m_bdy = 0; max_dt = 0
                for x0 in range(M):
                    for x1 in range(M):
                        for x2 in range(M):
                            for x3 in range(M):
                                x = (x0, x1, x2, x3)
                                in_v = all(((v[i] - x[i]) % M) < L for i in range(4))
                                in_vp = all(((vp[i] - x[i]) % M) < L for i in range(4))
                                if in_v: m_full += 1
                                if in_v and in_vp: m_int += 1
                                if in_vp and not in_v:
                                    m_bdy += 1
                                    # Max |v_0 - u_0| over u in block x+[0,L-1]^4 (toroidal distance on T_M):
                                    for d0 in range(L):
                                        u0 = (x0 + d0) % M
                                        dt = min((u0 - v[0]) % M, (v[0] - u0) % M)
                                        if dt > max_dt: max_dt = dt
                assert m_full == L ** 4
                assert m_int == ((L - 1) ** 2) * (L ** 2)
                assert m_bdy == (L ** 2) * (2 * L - 1)
                expected_dt = L if mu == 0 else (L - 1)
                assert max_dt == expected_dt, f"L={L} ({mu},{nu}): got {max_dt}, expected {expected_dt}"
                global_max_dt = max(global_max_dt, max_dt)
        assert global_max_dt == L
        uniform_checks[f'L={L}_on_T_{M}^4'] = dict(
            m_full=L**4, m_int=((L-1)**2)*(L**2), m_bdy=(L**2)*(2*L-1),
            Delta_t_max_timelike=L, Delta_t_max_spatial=L-1, Delta_t_max=global_max_dt,
            verified_all_6_planes=True,
        )

    return dict(scaling_table=geom_table, direct_torus_checks=uniform_checks)


# ============================================================================
# MODULE 2: EXACT 4D MAXWELL (m = 0) & MASSIVE PROCA (m > 0) ON B_{L^4}
# ============================================================================

def verify_bl4_maxwell_and_proca():
    """Exact sparse-Lanczos evaluation of a_full(B_{L^4}; m) and theta(B_{L^4}; m) for L = 2, 4, 6
    and m in {0.001, 0.25, 0.50, 1.00, 1.50}, PLUS direct verification of the exact constant-1-form
    lower bound theta^{Maxwell}(B_{L^4}) >= 1.000000 for L = 2, 4, 6!"""
    results = []
    const_mode_checks = {}

    for L in (2, 4, 6):
        verts = [(x0, x1, x2, x3) for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
                 if (x0 + x1 + x2 + x3) % 2 == 0]
        v2id = {v: i for i, v in enumerate(verts)}
        n_st = len(verts); n_sp = 8 * n_st
        int_plaqs = []; int_set = [set() for _ in range(n_st)]
        for mu in range(4):
            for nu in range(mu + 1, 4):
                oth = [k for k in range(4) if k not in (mu, nu)]
                for xm in range(L - 1):
                    for xn in range(L - 1):
                        for c0 in range(L):
                            for c1 in range(L):
                                fe = []
                                for dm in (0, 1):
                                    for dn in (0, 1):
                                        pt = [0, 0, 0, 0]; pt[mu] = xm + dm; pt[nu] = xn + dn
                                        pt[oth[0]] = c0; pt[oth[1]] = c1
                                        t = tuple(pt)
                                        if t in v2id: fe.append(t)
                                vA, vB = fe[0], fe[1]; sA, sB = v2id[vA], v2id[vB]
                                sm = 1 if vA[mu] == xm else -1; sn = 1 if vA[nu] == xn else -1
                                a1 = 2 * mu + (0 if sm == 1 else 1); a2 = 2 * nu + (0 if sn == 1 else 1)
                                b1 = 2 * nu + (1 if sn == 1 else 0); b2 = 2 * mu + (1 if sm == 1 else 0)
                                int_plaqs.append((8 * sA + a1, 8 * sA + a2, 8 * sB + b1, 8 * sB + b2))
                                int_set[sA].add((min(a1, a2), max(a1, a2)))
                                int_set[sB].add((min(b1, b2), max(b1, b2)))
        bdy_pairs = []
        for s in range(n_st):
            for (a, b) in PAIRS_8:
                if (a, b) not in int_set[s]: bdy_pairs.append((8 * s + a, 8 * s + b))

        B_bdy = lil_matrix((len(bdy_pairs), n_sp))
        for q, (a, b) in enumerate(bdy_pairs): B_bdy[q, a] = 1.0; B_bdy[q, b] = -1.0
        D_int = lil_matrix((len(int_plaqs), n_sp))
        for p, (a1, a2, b1, b2) in enumerate(int_plaqs):
            D_int[p, a1] = 1.0; D_int[p, a2] = -1.0; D_int[p, b1] = -1.0; D_int[p, b2] = 1.0
        L_full = lil_matrix((n_sp, n_sp))
        for s in range(n_st):
            for (a, b) in PAIRS_8:
                ia, ib = 8 * s + a, 8 * s + b
                L_full[ia, ia] += 1.0; L_full[ib, ib] += 1.0; L_full[ia, ib] -= 1.0; L_full[ib, ia] -= 1.0
        B_bdy = B_bdy.tocsc(); D_int = D_int.tocsc(); L_full = L_full.tocsc()
        H0 = (B_bdy.T @ B_bdy + D_int.T @ D_int).tocsc()

        # Build interior odd-vertex gauge generator G (size n_sp x (L-2)^4/2) for exact G_odd_int quotient metric:
        DIRS = [(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
        odd_int = [(x0,x1,x2,x3) for x0 in range(1,L-1) for x1 in range(1,L-1)
                   for x2 in range(1,L-1) for x3 in range(1,L-1) if (x0+x1+x2+x3)%2 == 1]
        n_odd = len(odd_int)
        assert n_odd == ((L - 2) ** 4) // 2
        G_odd = lil_matrix((n_sp, n_odd))
        for k, o in enumerate(odd_int):
            for d_idx, d in enumerate(DIRS):
                ev = tuple(o[j] - d[j] for j in range(4))
                G_odd[8 * v2id[ev] + d_idx, k] = 1.0
        G_odd = G_odd.tocsc()
        if n_odd > 0:
            assert (B_bdy @ G_odd).nnz == 0 and (D_int @ G_odd).nnz == 0

        # Verify exact constant-1-form test vector a_c: a_{s, +e_0} = +1, a_{s, -e_0} = -1, else 0!
        a_const = np.zeros(n_sp)
        for s in range(n_st):
            a_const[8 * s + 0] = +1.0
            a_const[8 * s + 1] = -1.0
        curl_const = float(np.linalg.norm(D_int @ a_const))
        odd_orth_err = 0.0 if n_odd == 0 else float(np.linalg.norm(G_odd.T @ (L_full @ a_const)))
        num_const = float(a_const @ (L_full @ a_const))
        w_const = B_bdy @ a_const
        den_const = float(w_const @ w_const)
        ratio_const = math.sqrt(num_const / den_const)
        theta_const = (math.sqrt(2 * L - 1) / L) * ratio_const
        assert curl_const < 1e-14 and odd_orth_err < 1e-14
        assert abs(num_const - 6.0 * (L ** 4)) < 1e-10
        assert abs(den_const - 6.0 * (L ** 2) * (2 * L - 1)) < 1e-10
        assert abs(theta_const - 1.0) < 1e-14
        const_mode_checks[f'L={L}'] = dict(
            n_odd_int=n_odd, curl_err=curl_const, odd_gauge_orth_err=odd_orth_err,
            num_exact=int(round(num_const)), den_exact=int(round(den_const)),
            theta_lower_bound=round(theta_const, 12),
        )

        # Sparse Lanczos over exact m = 0 Maxwell (both Coulomb and G_odd_int quotient metric) & Proca m > 0:
        row_L = dict(L=L, n_sp=n_sp, n_odd_int=n_odd, n_bdy=len(bdy_pairs),
                     mult=round(math.sqrt(2 * L - 1) / L, 6), masses={})
        nb = len(bdy_pairs)
        # Exact m = 0 Maxwell in Coulomb and G_odd_int quotient metric:
        H_gf = (H0 + (G_odd @ G_odd.T if n_odd > 0 else 0) + 1e-10 * speye(n_sp, format='csc')).tocsc()
        lu_gf = splu(H_gf)
        glg_lu = splu((G_odd.T @ L_full @ G_odd).tocsc()) if n_odd > 0 else None
        for label, use_quot in (('m=0 (Maxwell, Coulomb)', False), ('m=0 (Maxwell, G_odd quotient)', True)):
            def mv_max(w, uq=use_quot):
                u = lu_gf.solve(B_bdy.T @ w)
                Lu = L_full @ u
                if uq and n_odd > 0:
                    Lu = Lu - L_full @ (G_odd @ glg_lu.solve(G_odd.T @ Lu))
                v = lu_gf.solve(Lu)
                return B_bdy @ v
            ev, _ = eigsh(LinearOperator((nb, nb), matvec=mv_max, dtype=np.float64), k=1, which='LA', tol=1e-7)
            a_full = math.sqrt(max(float(ev[0]), 0.0))
            row_L['masses'][label] = dict(a_full=round(a_full, 6), theta=round((math.sqrt(2 * L - 1) / L) * a_full, 6))
        for m in (0.25, 0.50, 1.00, 1.50):
            H = (H0 + (m ** 2) * speye(n_sp, format='csc')).tocsc()
            lu = splu(H)
            def mv(w):
                u = lu.solve(B_bdy.T @ w)
                v = lu.solve(L_full @ u)
                return B_bdy @ v
            op = LinearOperator((nb, nb), matvec=mv, dtype=np.float64)
            ev, _ = eigsh(op, k=1, which='LA', tol=1e-6)
            a_full = math.sqrt(max(float(ev[0]), 0.0))
            theta = (math.sqrt(2 * L - 1) / L) * a_full
            row_L['masses'][f'm={m:.2f}'] = dict(a_full=round(a_full, 6), theta=round(theta, 6))
        results.append(row_L)

    return dict(constant_1form_exact_checks=const_mode_checks, bl4_proca_maxwell_table=results)


# ============================================================================
# MODULE 3: EXACT BRANDT-NERI W^+- SPECTRUM & LOCALIZATION ON DIRAC MONOPOLE
# ============================================================================

def verify_brandt_neri_monopole_scaling():
    """Exact dense Hermitian complex W^+ Hessian spectrum & boundary coupling on
    3D spatial slice (L = 2, 4, 6) and 4D B_{L^4} (L = 2, 4)."""
    out = []
    for dim, Ls in ((3, (2, 4, 6)), (4, (2, 4))):
        for L in Ls:
            if dim == 3:
                verts = [(0, x1, x2, x3) for x1 in range(L) for x2 in range(L) for x3 in range(L) if (x1 + x2 + x3) % 2 == 0]
                axes = (1, 2, 3)
                pairs_loc = [(a, b) for a in range(6) for b in range(a + 1, 6) if (a ^ 1) != b]
                n_loc = 6
            else:
                verts = [(x0, x1, x2, x3) for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
                         if (x0 + x1 + x2 + x3) % 2 == 0]
                axes = (0, 1, 2, 3); pairs_loc = PAIRS_8; n_loc = 8
            v2id = {v: i for i, v in enumerate(verts)}
            n_st = len(verts); n_sp = n_loc * n_st

            def sp_dir(a):
                mu = axes[a // 2]; s = 1 if a % 2 == 0 else -1
                d = [0, 0, 0, 0]; d[mu] = s; return tuple(d)

            int_plaqs = []; int_set = [set() for _ in range(n_st)]
            for im in range(len(axes)):
                for inu in range(im + 1, len(axes)):
                    mu, nu = axes[im], axes[inu]
                    ranges = [range(L - 1) if ax in (mu, nu) else range(L) for ax in axes]
                    for coords in itertools.product(*ranges):
                        base = [0, 0, 0, 0]
                        for ax, val in zip(axes, coords): base[ax] = val
                        fe = []
                        for dm in (0, 1):
                            for dn in (0, 1):
                                pt = list(base); pt[mu] += dm; pt[nu] += dn
                                t = tuple(pt)
                                if t in v2id: fe.append(t)
                        vA, vB = fe[0], fe[1]; sA, sB = v2id[vA], v2id[vB]
                        sm = 1 if vA[mu] == base[mu] else -1; sn = 1 if vA[nu] == base[nu] else -1
                        a1 = 2 * im + (0 if sm == 1 else 1); a2 = 2 * inu + (0 if sn == 1 else 1)
                        b1 = 2 * inu + (1 if sn == 1 else 0); b2 = 2 * im + (1 if sm == 1 else 0)
                        int_plaqs.append((n_loc * sA + a1, n_loc * sA + a2, n_loc * sB + b1, n_loc * sB + b2))
                        int_set[sA].add((min(a1, a2), max(a1, a2)))
                        int_set[sB].add((min(b1, b2), max(b1, b2)))
            bdy_pairs = []
            for s in range(n_st):
                for (a, b) in pairs_loc:
                    if (a, b) not in int_set[s]: bdy_pairs.append((n_loc * s + a, n_loc * s + b))

            c0 = np.array([(L - 1) / 2.0 + 0.04, (L - 1) / 2.0 + 0.09, (L - 1) / 2.0 + 0.13])
            def mono_ang(x_from, x_to):
                dx = [x_to[i] - x_from[i] for i in range(4)]
                if dx[0] != 0: return 0.0
                p0 = np.array([x_from[1], x_from[2], x_from[3]], dtype=float) - c0
                dv = np.array([dx[1], dx[2], dx[3]], dtype=float)
                ts, ws = np.polynomial.legendre.leggauss(8)
                ts = 0.5 * (ts + 1.0); ws = 0.5 * ws
                val = 0.0
                for t, w in zip(ts, ws):
                    p = p0 + t * dv; r = float(np.linalg.norm(p))
                    Av = 0.5 * np.array([-p[1], p[0], 0.0]) / (r * (r + p[2]))
                    val += float(w * np.dot(Av, dv))
                return val

            th_U = np.zeros(n_sp)
            for s, v in enumerate(verts):
                for a in range(n_loc):
                    da = sp_dir(a); va = tuple(v[i] + da[i] for i in range(4))
                    th_U[n_loc * s + a] = mono_ang(v, va)
            th_W = np.zeros(len(bdy_pairs))
            for q, (a_idx, b_idx) in enumerate(bdy_pairs):
                s = a_idx // n_loc; v = verts[s]; da = sp_dir(a_idx % n_loc); db = sp_dir(b_idx % n_loc)
                va = tuple(v[i] + da[i] for i in range(4)); vb = tuple(v[i] + db[i] for i in range(4))
                vc = tuple(v[i] + da[i] + db[i] for i in range(4))
                th_W[q] = mono_ang(vb, vc) + mono_ang(vc, va)

            th = th_U.copy()
            for _ in range(1500):
                g = np.zeros(n_sp)
                for q, (a, b) in enumerate(bdy_pairs):
                    sn = math.sin(th[a] - th[b] - th_W[q]); g[a] += sn; g[b] -= sn
                for (a1, a2, b1, b2) in int_plaqs:
                    sn = math.sin(th[a1] - th[a2] - th[b1] + th[b2])
                    g[a1] += sn; g[a2] -= sn; g[b1] -= sn; g[b2] += sn
                th -= 0.05 * g
                if np.linalg.norm(g) < 1e-11: break

            H_W = np.zeros((n_sp, n_sp), dtype=np.complex128)
            for q, (a, b) in enumerate(bdy_pairs):
                al = th[a] - th[b] - th_W[q]; ca = math.cos(al); eia = complex(math.cos(al), math.sin(al))
                H_W[a, a] += ca; H_W[b, b] += ca
                H_W[a, b] -= eia.conjugate(); H_W[b, a] -= eia
            for (a1, a2, b1, b2) in int_plaqs:
                al = th[a1] - th[a2] + th[b2] - th[b1]; ca = math.cos(al); eia = complex(math.cos(al), math.sin(al))
                ph12 = th[b1] - th[b2] + th[a2]; ph34 = th[b1]
                facs = [(a1, +1, complex(math.cos(2 * ph12), math.sin(2 * ph12))),
                        (a2, -1, complex(math.cos(2 * ph12), math.sin(2 * ph12))),
                        (b2, +1, complex(math.cos(2 * ph34), math.sin(2 * ph34))),
                        (b1, -1, complex(math.cos(2 * ph34), math.sin(2 * ph34)))]
                for e, _, _ in facs: H_W[e, e] += ca
                for j in range(4):
                    ej, sj, pj = facs[j]
                    for k in range(j + 1, 4):
                        ek, sk, pk = facs[k]
                        c_jk = sj * sk * (eia * pj).conjugate() * pk
                        H_W[ej, ek] += c_jk; H_W[ek, ej] += c_jk.conjugate()
            evs, vecs = eigh(H_W)
            n_neg = int(np.sum(evs < -1e-6))
            v0 = vecs[:, 0]
            bdy_spokes = set(a for a, b in bdy_pairs) | set(b for a, b in bdy_pairs)
            bdy_wt = float(sum(abs(v0[e]) ** 2 for e in bdy_spokes)) / float(np.sum(np.abs(v0) ** 2))
            bdy_pair_norm2 = float(sum(abs(v0[a] - v0[b]) ** 2 for a, b in bdy_pairs))
            out.append(dict(
                dim=dim, L=L, n_sp=n_sp, grad_norm=float(np.linalg.norm(g)),
                n_neg_complex=n_neg, n_neg_real=2 * n_neg,
                neg_eigs=[round(float(x), 6) for x in evs[:n_neg]],
                bdy_spoke_wt=round(bdy_wt, 6), bdy_pair_norm2=round(bdy_pair_norm2, 6),
            ))
    return out


# ============================================================================
# MODULE 4: EXACT 3x3 GAUGE-INVARIANT MAXWELL R_0 ANATOMY (STRAIGHT vs sym9_3D)
# ============================================================================

def verify_r0_fourier_and_sym9_3d(N=32, w=8):
    """Exact 3x3 gauge-invariant 3D lattice Maxwell Fourier-mode decomposition of photon MI I_0
    and R_0 = I_0 - I_1 on 32^3 x 16 (w = 8, opposite cuts, exact discrete-time 2 sinh(omega_k)) under:
      (1) Thin straight-path projection pi_1 (F_{mu,mu} = 1 + e^{i k_mu}, O(1)=2 transverse UV aliasing!),
      (2) Exact gauge-covariant 3D-spatial 9-path staple average sym9_3D with (4,2,1)/16 weights
          (F^{sym9}(k) d^{(1)}(k) == d^{(2)}(k) identically AND F^{sym9}(pi q) == 0_{3x3} at ALL 7 UV aliases!)."""
    ks = 2.0 * np.pi * np.arange(N) / N
    ks_s = np.where(ks <= np.pi, ks, ks - 2.0 * np.pi)
    s2 = np.sin(0.5 * ks) ** 2
    S = s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
    om = 2.0 * np.arcsinh(np.sqrt(S))

    # 1. Exact decomposition of I_0 between coarse IR Brillouin zone (|k_i| < pi/2) vs UV (max |k_i| >= pi/2):
    I0_ir = 0.0; I0_uv = 0.0
    for i0 in range(N):
        for i1 in range(N):
            for i2 in range(N):
                if i0 == 0 and i1 == 0 and i2 == 0: continue
                wk = om[i0, i1, i2]
                ex = math.exp(-min(wk * w, 700.0))
                rho = 2.0 * ex / (1.0 + ex * ex)
                mi = -math.log(1.0 - rho * rho)  # 2 real transverse photon polarizations
                if max(abs(ks_s[i0]), abs(ks_s[i1]), abs(ks_s[i2])) < 0.5 * math.pi:
                    I0_ir += mi
                else:
                    I0_uv += mi
    I0_tot = I0_ir + I0_uv

    def build_F(k, mode):
        F = np.zeros((3, 3), dtype=np.complex128)
        for mu in range(3):
            nu1, nu2 = [a for a in range(3) if a != mu]
            if mode == 'straight':
                F[mu, mu] = 1.0 + np.exp(1j * k[mu])
            elif mode == 'sym9_3D':
                c1 = math.cos(k[nu1]); c2 = math.cos(k[nu2])
                F[mu, mu] = (math.cos(0.5 * k[nu1]) ** 2) * (math.cos(0.5 * k[nu2]) ** 2) * (1.0 + np.exp(1j * k[mu]))
                F[mu, nu1] = ((3.0 + c2) / 8.0) * 0.5 * (1.0 - np.exp(-1j * k[nu1])) * (1.0 - np.exp(2j * k[mu]))
                F[mu, nu2] = ((3.0 + c1) / 8.0) * 0.5 * (1.0 - np.exp(-1j * k[nu2])) * (1.0 - np.exp(2j * k[mu]))
        return F

    # 2. Exact verification of 7-alias annihilation F^{sym9}(pi q) == 0_{3x3} vs straight O(1) = 2 aliasing:
    max_sym9_alias_norm = 0.0
    straight_alias_norms = {}
    for q in itertools.product((0, 1), repeat=3):
        if q == (0, 0, 0): continue
        kq = tuple(math.pi * qi for qi in q)
        max_sym9_alias_norm = max(max_sym9_alias_norm, float(np.linalg.norm(build_F(kq, 'sym9_3D'))))
        straight_alias_norms[str(q)] = round(float(np.linalg.norm(build_F(kq, 'straight'), ord=2)), 6)
    assert max_sym9_alias_norm < 1e-14

    # 3. Exact 3x3 gauge-invariant vector-field I_1 and R_0 = I_0 - I_1 (projected onto coarse d2^perp):
    M = N // 2
    max_gauge_cov_err = {'straight': 0.0, 'sym9_3D': 0.0}
    def eval_exact_vector_I1(mode):
        tot = 0.0
        for p0 in range(M):
            for p1 in range(M):
                for p2 in range(M):
                    if p0 == 0 and p1 == 0 and p2 == 0: continue
                    kp = (ks[p0], ks[p1], ks[p2])
                    d2 = np.array([np.exp(2j * kp[mu]) - 1.0 for mu in range(3)])
                    u_g = d2 / np.linalg.norm(d2)
                    e_pick = np.eye(3)[np.argmin(np.abs(u_g))]
                    b1 = e_pick - np.vdot(u_g, e_pick) * u_g; b1 /= np.linalg.norm(b1)
                    b2 = np.cross(u_g, b1).conj(); b2 /= np.linalg.norm(b2)
                    assert abs(np.vdot(u_g, b2)) < 1e-14 and abs(np.vdot(b1, b2)) < 1e-14
                    U = np.column_stack([b1, b2])  # 3x2 orthonormal basis for coarse transverse subspace
                    V_mat = np.zeros((2, 2), dtype=np.complex128)
                    C_mat = np.zeros((2, 2), dtype=np.complex128)
                    for q0 in (0, 1):
                        for q1 in (0, 1):
                            for q2 in (0, 1):
                                idx = (p0 + q0 * M, p1 + q1 * M, p2 + q2 * M)
                                if idx == (0, 0, 0): continue
                                k = (ks[idx[0]], ks[idx[1]], ks[idx[2]])
                                wk = om[idx]
                                ex = math.exp(-min(wk * w, 700.0))
                                e2x = ex * ex
                                v_sc = (1.0 + e2x) / (2.0 * math.sinh(wk) * (1.0 - e2x))
                                c_sc = (2.0 * ex) / (2.0 * math.sinh(wk) * (1.0 - e2x))
                                d1 = np.array([np.exp(1j * k[mu]) - 1.0 for mu in range(3)])
                                PT = np.eye(3, dtype=np.complex128) - np.outer(d1, d1.conj()) / float(np.vdot(d1, d1).real)
                                F = build_F(k, mode)
                                err_g = float(np.linalg.norm(F @ d1 - d2))
                                if err_g > max_gauge_cov_err[mode]: max_gauge_cov_err[mode] = err_g
                                Mk = U.conj().T @ F
                                S_k = Mk @ PT @ Mk.conj().T
                                V_mat += v_sc * S_k
                                C_mat += c_sc * S_k
                    eigs = np.linalg.eigvals(np.linalg.solve(V_mat, C_mat)).real
                    assert np.all((eigs >= -1e-12) & (eigs < 1.0))
                    tot += -0.5 * sum(math.log(1.0 - e * e) for e in eigs)
        assert max_gauge_cov_err[mode] < 1e-12
        return tot

    I1_straight = eval_exact_vector_I1('straight')
    I1_sym9 = eval_exact_vector_I1('sym9_3D')
    R0_straight = I0_tot - I1_straight
    R0_sym9 = I0_tot - I1_sym9

    # Also compute exact 3x3 gauge-invariant massive Proca benchmark (m = 0.67, matching b=2.5 SU(2) gap!):
    om_m = 2.0 * np.arcsinh(np.sqrt(S + 0.25 * (0.67 ** 2)))
    I0_proca = 0.0
    for i0 in range(N):
        for i1 in range(N):
            for i2 in range(N):
                if i0 == 0 and i1 == 0 and i2 == 0: continue
                ex = math.exp(-min(om_m[i0, i1, i2] * w, 700.0))
                rho = 2.0 * ex / (1.0 + ex * ex)
                I0_proca += -math.log(1.0 - rho * rho)

    return dict(
        N=N, w=w,
        I0_total_nats=round(I0_tot, 6),
        I0_coarse_BZ_IR_nats=round(I0_ir, 6),
        I0_UV_folded_nats=I0_uv,
        frac_I0_in_coarse_BZ_IR=round(I0_ir / I0_tot, 10),
        I0_proca_m067_2pol_nats=round(I0_proca, 6),
        max_sym9_7alias_norm=max_sym9_alias_norm,
        straight_7alias_op_norms=straight_alias_norms,
        max_gauge_covariance_err=max_gauge_cov_err,
        straight_pi1=dict(I1=round(I1_straight, 6), R0=round(R0_straight, 6), frac_R0=round(R0_straight / I0_tot, 6)),
        sym9_3D_covariant=dict(I1=round(I1_sym9, 6), R0=round(R0_sym9, 6), frac_R0=round(R0_sym9 / I0_tot, 6)),
        R0_reduction_factor_sym9_vs_straight=round(R0_straight / R0_sym9, 2),
        rank_nullity_curl_in_ker_Z_stride2='7/8 = 0.875 (universal for BOTH straight and sym9_3D!)',
        rank_nullity_curl_in_ker_Z_cell64='125/128 = 0.9765625 (universal for ANY linear map of output dim 3 N^3 / 64!)',
    )


def main():
    t0 = time.time()
    out = dict(
        module1_bl4_geometry_and_wbo_evasion=verify_bl4_geometry_and_evasion(),
        module2_bl4_maxwell_and_proca=verify_bl4_maxwell_and_proca(),
        module3_brandt_neri_monopole_scaling=verify_brandt_neri_monopole_scaling(),
        module4_r0_fourier_and_sym9_3d=verify_r0_fourier_and_sym9_3d(N=32, w=8),
        elapsed_seconds=round(time.time() - t0, 2),
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
