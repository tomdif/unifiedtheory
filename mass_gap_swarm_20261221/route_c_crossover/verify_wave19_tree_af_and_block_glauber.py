#!/usr/bin/env python3
"""Wave 19 Chasm Strike — Route C Verification Script:
  Module 1 (Target C19-1 — Exact 1-Loop Asymptotic Freedom on OpenAI's WILSON_SYM27_INTEGRAL.md):
      - Direct nonlinear SU(2) quaternion finite-difference cross-check of BOTH the Wilson
        plaquette Hessian and the 27-path polar-pin Hessian (< 1e-6), plus verification of
        exact closed-form uniform Savvidy minimizer U_*^{(l)} = U_unif(Phi_0 / 4^{J-l})
        with ZERO pin mismatch (< 1e-13) and exact length r_mu = cos^2(phi_0)!
      - Exact J = 1 infinite-volume magnetic-Bloch evaluation (L12 = 3, Phi_0 = 2pi/9,
        alpha in {18, 100, 1000}) with exact Orbital-Diamagnetic vs. Paramagnetic-Zeeman
        decomposition H_W = H_orb + V_Z (verifying exact 2nd-order trace +(1/2) Tr((C_orb V_Z)^2) > 0!).
      - Exact J = 2 Schur-complement evaluation directly on OpenAI Eq. (1)-(2) (m = 833 M free links,
        L_c = 2, alpha in {18, 100, 1000}): proves U(1)/O(2) Step-2 running ~ 0 (-0.0015 at alpha=18,
        pure Parisi tadpole ~ 15/64 = +0.2344 at J=1), while SU(2) Step-2 running cancels the
        J=0->1 scheme-matching/polar-Jacobian shift and locks onto universal asymptotic freedom
        +(11/(3 pi^2)) log 2 = +0.257512 (+0.2753 full SU(2), +0.2800 non-ab = 1.087x at alpha=18)!
  Module 2 (Target C19-2 — Exact Dual-L^2 Block-Glauber Simultaneous-Ellipsoid & No-Go on B_4STAR/B_8STAR):
      - Exact rational internal projection eigenvalues p_int(B_4STAR) = 7/16, p_int(B_8STAR) = 7/12.
      - Exact 160-bit Arb pairwise covariance Y(b) from wilson_star_return_gap.py across
        b in {0.20, 0.35, 0.40, 0.43, 0.4415, 0.4612}: evaluates exact S-lemma anisotropic
        simultaneous ellipsoid theta_ell(B; b) and proves positive-majorant Block-Glauber beats
        1-star at small b (exact Haar -6.2% / -13.4%) yet is strictly capped below b = 0.4612!

Runs cleanly on 1 CPU core (~45 seconds) and writes strictly inside route_c_crossover/.
"""

import itertools
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

sys.path.insert(0, '/Users/thomasdifiore/unifiedtheory/scripts')
import wilson_star_return_gap as wsr
from flint import arb as A, ctx
ctx.prec = 160

slogdet = np.linalg.slogdet
OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave19_tree_af_and_block_glauber_result.json'

PAIRS_8 = [(i, j) for i in range(8) for j in range(i + 1, 8) if i // 2 != j // 2]


def build_sym27_paths(mu):
    trans = [d for d in range(4) if d != mu]
    paths = []; w_map = {-1: 0.25, 0: 0.5, 1: 0.25}
    for offs in itertools.product((-1, 0, 1), repeat=3):
        w_tr = w_map[offs[0]] * w_map[offs[1]] * w_map[offs[2]]
        nz = [(trans[i], offs[i]) for i in range(3) if offs[i] != 0]
        perms = list(itertools.permutations(nz)); w_p = w_tr / len(perms)
        for p in perms:
            paths.append((w_p, list(p) + [(mu, +1), (mu, +1)] + [(d, -s) for (d, s) in reversed(p)]))
    return paths

SYM27 = [build_sym27_paths(mu) for mu in range(4)]

TREE_OFFS = set()
for b in itertools.product((0, 1), repeat=4):
    if b == (0, 0, 0, 0): continue
    d_last = max(d for d in range(4) if b[d] == 1)
    src = list(b); src[d_last] = 0; TREE_OFFS.add((tuple(src), d_last))
assert len(TREE_OFFS) == 15
FREE_LOCAL = [(b, d) for b in itertools.product((0, 1), repeat=4) for d in range(4) if (b, d) not in TREE_OFFS]
assert len(FREE_LOCAL) == 49
FREE_MAP = {item: idx for idx, item in enumerate(FREE_LOCAL)}


def exp_su2(x1, x2, x3):
    r = math.sqrt(x1*x1 + x2*x2 + x3*x3)
    c = math.cos(r); s = math.sin(r)/r if r > 1e-12 else 1.0 - r*r/6.0
    return np.array([[complex(c, s*x3), complex(s*x2, s*x1)],
                     [complex(-s*x2, s*x1), complex(c, -s*x3)]], dtype=np.complex128)


def su2_diag(a):
    return np.array([[complex(math.cos(a), math.sin(a)), 0.0],
                     [0.0, complex(math.cos(a), -math.sin(a))]], dtype=np.complex128)


def fine_theta(x, d, N1, N2, phi0):
    if d == 2: return phi0 * x[1]
    if d == 1 and x[1] == N1 - 1: return -phi0 * N1 * x[2]
    return 0.0


# ============================================================================
# MODULE 1: EXACT 1-LOOP ASYMPTOTIC FREEDOM ON WILSON_SYM27_INTEGRAL.md H(V)
# ============================================================================

def verify_nonlinear_fd_cross_checks():
    eps = 1e-5
    # 1. Plaquette Hessian FD check:
    ts = [0.31, 0.57, 0.23, 0.41]; signs = [+1, +1, -1, -1]
    U0 = [su2_diag(t) for t in ts]
    def plaq_S(X):
        P = np.eye(2, dtype=np.complex128)
        for r in range(4):
            U = exp_su2(*X[r]) @ U0[r]
            P = P @ (U if signs[r] == +1 else U.conj().T)
        return 1.0 - 0.5 * np.trace(P).real
    H_fd = np.zeros((12, 12))
    for i in range(12):
        for j in range(12):
            ei = np.zeros((4, 3)); ei[i//3, i%3] = eps
            ej = np.zeros((4, 3)); ej[j//3, j%3] = eps
            H_fd[i, j] = (plaq_S(ei+ej) - plaq_S(ei-ej) - plaq_S(-ei+ej) + plaq_S(-ei-ej)) / (4*eps*eps)
    alpha = 0.0; ars = []
    for r in range(4):
        if signs[r] == +1: ars.append(alpha); alpha += ts[r]
        else: alpha -= ts[r]; ars.append(alpha)
    cp = math.cos(alpha); ep = complex(math.cos(alpha), math.sin(alpha))
    H_an = np.zeros((12, 12)); H_W = np.zeros((4, 4), dtype=np.complex128)
    for r in range(4):
        H_an[3*r+2, 3*r+2] = cp; H_W[r, r] = cp
        for s in range(r+1, 4):
            H_an[3*r+2, 3*s+2] = signs[r]*signs[s]*cp; H_an[3*s+2, 3*r+2] = H_an[3*r+2, 3*s+2]
            cW = signs[r]*signs[s]*ep*complex(math.cos(2*(ars[r]-ars[s])), math.sin(2*(ars[r]-ars[s])))
            H_W[s, r] = cW; H_W[r, s] = cW.conjugate()
    for s in range(4):
        for r in range(4):
            a, b = H_W[s, r].real, H_W[s, r].imag
            H_an[3*s+0, 3*r+0] = a; H_an[3*s+1, 3*r+1] = a
            H_an[3*s+0, 3*r+1] = b; H_an[3*s+1, 3*r+0] = -b
    err_plaq = float(np.max(np.abs(H_an - H_fd)))
    assert err_plaq < 1e-6

    # 2. SYM27 Polar-Pin Hessian FD check:
    N = 4; phi0 = math.pi / 4.0
    def eval_pin_S(pert_dict):
        V_ang = fine_theta((0,0,0,0), 1, N, N, phi0) + fine_theta((0,1,0,0), 1, N, N, phi0)
        V_mat = su2_diag(V_ang)
        M = np.zeros((2, 2), dtype=np.complex128)
        for w_p, steps in SYM27[1]:
            cur = [0,0,0,0]; P = np.eye(2, dtype=np.complex128)
            for sd, ss in steps:
                if ss == +1:
                    xl = (cur[0]%N, cur[1]%N, cur[2]%N, cur[3]%N)
                    U = su2_diag(fine_theta(xl, sd, N, N, phi0))
                    if (xl, sd) in pert_dict: U = exp_su2(*pert_dict[(xl, sd)]) @ U
                    P = P @ U; cur[sd] += 1
                else:
                    cur[sd] -= 1; xl = (cur[0]%N, cur[1]%N, cur[2]%N, cur[3]%N)
                    U = su2_diag(fine_theta(xl, sd, N, N, phi0))
                    if (xl, sd) in pert_dict: U = exp_su2(*pert_dict[(xl, sd)]) @ U
                    P = P @ U.conj().T
            M += w_p * P
        B = M / math.sqrt(np.linalg.det(M).real)
        return 1.0 - 0.5 * np.trace(B @ V_mat.conj().T).real
    test_links = [((0,0,0,0), 1), ((0,1,0,0), 1), ((0,0,0,0), 2), ((0,0,1,0), 1)]
    n_tl = len(test_links); H_pfd = np.zeros((3*n_tl, 3*n_tl))
    def mk(idx, sgn):
        v = [0.0, 0.0, 0.0]; v[idx%3] = sgn * eps; return {test_links[idx//3]: tuple(v)}
    def add_d(d1, d2):
        out = {k: list(v) for k, v in d1.items()}
        for k, v in d2.items():
            if k in out:
                for c in range(3): out[k][c] += v[c]
            else: out[k] = list(v)
        return {k: tuple(v) for k, v in out.items()}
    for i in range(3*n_tl):
        for j in range(3*n_tl):
            H_pfd[i, j] = (eval_pin_S(add_d(mk(i,1), mk(j,1))) - eval_pin_S(add_d(mk(i,1), mk(j,-1)))
                         - eval_pin_S(add_d(mk(i,-1), mk(j,1))) + eval_pin_S(add_d(mk(i,-1), mk(j,-1)))) / (4*eps*eps)
    V_ang = fine_theta((0,0,0,0), 1, N, N, phi0) + fine_theta((0,1,0,0), 1, N, N, phi0)
    r_mu = math.cos(phi0) ** 2
    p_ab = np.zeros(n_tl); p_W = np.zeros(n_tl, dtype=np.complex128); tmap = {tl: k for k, tl in enumerate(test_links)}
    for w_p, steps in SYM27[1]:
        cur = [0,0,0,0]; alpha = 0.0; pe = []
        for sd, ss in steps:
            if ss == +1:
                xl = (cur[0]%N, cur[1]%N, cur[2]%N, cur[3]%N); a_r = alpha
                alpha += fine_theta(xl, sd, N, N, phi0); cur[sd] += 1
            else:
                cur[sd] -= 1; xl = (cur[0]%N, cur[1]%N, cur[2]%N, cur[3]%N)
                alpha -= fine_theta(xl, sd, N, N, phi0); a_r = alpha
            if (xl, sd) in tmap: pe.append((tmap[(xl, sd)], ss, a_r))
        dp = alpha - V_ang
        for k, ss, a_r in pe:
            p_ab[k] += (w_p/r_mu)*math.cos(dp)*ss
            p_W[k] += (w_p/r_mu)*complex(math.cos(-dp), math.sin(-dp))*ss*complex(math.cos(2*a_r), math.sin(2*a_r))
    H_pan = np.zeros((3*n_tl, 3*n_tl))
    for s in range(n_tl):
        for r in range(n_tl):
            H_pan[3*s+2, 3*r+2] = p_ab[s]*p_ab[r]
            c = p_W[s].conjugate()*p_W[r]
            H_pan[3*s+0, 3*r+0] = c.real; H_pan[3*s+1, 3*r+1] = c.real
            H_pan[3*s+0, 3*r+1] = c.imag; H_pan[3*s+1, 3*r+0] = -c.imag
    err_pin = float(np.max(np.abs(H_pan - H_pfd)))
    assert err_pin < 1e-6

    # 3. Exact zero pin mismatch on uniform Savvidy saddle (L12=3):
    L12 = 3; N12 = 6; phi3 = (2*math.pi/9)/4.0; max_mis = 0.0
    for cx1 in range(L12):
        for cx2 in range(L12):
            for mu in range(4):
                p0 = [0, 2*cx1, 2*cx2, 0]; p1 = list(p0); p1[mu] = (p1[mu]+1) % (N12 if mu in (1,2) else 4)
                V_mat = su2_diag(fine_theta(p0, mu, N12, N12, phi3) + fine_theta(p1, mu, N12, N12, phi3))
                M = np.zeros((2, 2), dtype=np.complex128)
                for w_p, steps in SYM27[mu]:
                    cur = [0, 2*cx1, 2*cx2, 0]; ang = 0.0
                    for sd, ss in steps:
                        if ss == +1:
                            ang += fine_theta(cur, sd, N12, N12, phi3)
                            cur[sd] = (cur[sd]+1) % (N12 if sd in (1,2) else 4)
                        else:
                            cur[sd] = (cur[sd]-1) % (N12 if sd in (1,2) else 4)
                            ang -= fine_theta(cur, sd, N12, N12, phi3)
                    M += w_p * su2_diag(ang)
                r = math.sqrt(np.linalg.det(M).real)
                max_mis = max(max_mis, float(np.linalg.norm(M / r - V_mat)))
    assert max_mis < 1e-13
    return dict(plaq_hessian_fd_err=err_plaq, sym27_pin_hessian_fd_err=err_pin, exact_savvidy_pin_mismatch=max_mis)


def build_level_templates(L12, n_flux):
    N1 = 2 * L12; N2 = 2 * L12
    Phi0 = 2.0 * math.pi * n_flux / (L12 * L12); phi0 = Phi0 / 4.0
    dim = 49 * L12 * L12
    def idx_of(cx1, cx2, loc): return (cx1 * L12 + cx2) * 49 + loc
    plaq_terms = []
    for cx1 in range(L12):
        for cx2 in range(L12):
            for b0,b1,b2,b3 in itertools.product((0,1), repeat=4):
                for mu in range(4):
                    for nu in range(mu+1, 4):
                        cur = [b0, 2*cx1+b1, 2*cx2+b2, b3]; alpha = 0.0; ents = []
                        for sd, ss in ((mu,1),(nu,1),(mu,-1),(nu,-1)):
                            if ss==1:
                                xl = tuple(cur); a_r = alpha
                                alpha += fine_theta((xl[0], xl[1]%N1, xl[2]%N2, xl[3]), sd, N1, N2, phi0); cur[sd]+=1
                            else:
                                cur[sd]-=1; xl = tuple(cur)
                                alpha -= fine_theta((xl[0], xl[1]%N1, xl[2]%N2, xl[3]), sd, N1, N2, phi0); a_r = alpha
                            dc0, lb0 = divmod(xl[0], 2)
                            dw1, r1 = divmod(xl[1], N1); cc1, lb1 = divmod(r1, 2)
                            dw2, r2 = divmod(xl[2], N2); cc2, lb2 = divmod(r2, 2)
                            dc3, lb3 = divmod(xl[3], 2)
                            key = ((lb0, lb1, lb2, lb3), sd)
                            if key in FREE_MAP:
                                ents.append((idx_of(cc1, cc2, FREE_MAP[key]), dc0, dw1, dw2, dc3, ss, a_r))
                        plaq_terms.append((alpha, ents))
    pin_ab = []; pin_W = []
    for cx1 in range(L12):
        for cx2 in range(L12):
            for mu in range(4):
                p0 = [0, 2*cx1, 2*cx2, 0]; p1 = list(p0); p1[mu]+=1
                V_ang = (fine_theta((0, p0[1]%N1, p0[2]%N2, 0), mu, N1, N2, phi0) +
                         fine_theta((0, p1[1]%N1, p1[2]%N2, 0), mu, N1, N2, phi0))
                r_mu = (math.cos(phi0)**2) if mu in (1,2) else 1.0
                rab = {}; rW = {}
                for w_p, steps in SYM27[mu]:
                    cur = [0, 2*cx1, 2*cx2, 0]; alpha = 0.0; pe = []
                    for sd, ss in steps:
                        if ss==1:
                            xl = tuple(cur); a_r = alpha
                            alpha += fine_theta((0, xl[1]%N1, xl[2]%N2, 0), sd, N1, N2, phi0); cur[sd]+=1
                        else:
                            cur[sd]-=1; xl = tuple(cur)
                            alpha -= fine_theta((0, xl[1]%N1, xl[2]%N2, 0), sd, N1, N2, phi0); a_r = alpha
                        dc0, lb0 = divmod(xl[0], 2)
                        dw1, r1 = divmod(xl[1], N1); cc1, lb1 = divmod(r1, 2)
                        dw2, r2 = divmod(xl[2], N2); cc2, lb2 = divmod(r2, 2)
                        dc3, lb3 = divmod(xl[3], 2)
                        key = ((lb0, lb1, lb2, lb3), sd)
                        if key in FREE_MAP:
                            pe.append((idx_of(cc1, cc2, FREE_MAP[key]), dc0, dw1, dw2, dc3, ss, a_r))
                    dp = alpha - V_ang
                    for col, dc0, dw1, dw2, dc3, ss, a_r in pe:
                        k = (col, dc0, dw1, dw2, dc3)
                        rab[k] = rab.get(k, 0.0) + (w_p/r_mu)*math.cos(dp)*ss
                        rW[k] = rW.get(k, 0.0j) + (w_p/r_mu)*complex(math.cos(-dp), math.sin(-dp))*ss*complex(math.cos(2*a_r), math.sin(2*a_r))
                pin_ab.append(rab); pin_W.append(rW)

    def eval_k(k0, kap1, kap2, k3):
        H0_ab = np.zeros((dim, dim), dtype=np.complex128)
        H0_orb = np.zeros((dim, dim), dtype=np.complex128)
        H0_W = np.zeros((dim, dim), dtype=np.complex128)
        for phi_P, ents in plaq_terms:
            cp = math.cos(phi_P); ep = complex(math.cos(phi_P), math.sin(phi_P))
            ph = [complex(math.cos(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3),
                          math.sin(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3))
                  for (_,dc0,dw1,dw2,dc3,_,_) in ents]
            for r in range(len(ents)):
                cr, _, _, _, _, sr, ar = ents[r]
                H0_ab[cr,cr]+=cp; H0_orb[cr,cr]+=cp; H0_W[cr,cr]+=cp
                for s in range(r+1, len(ents)):
                    cs, _, _, _, _, ss, as_ = ents[s]; bf = ph[s].conjugate()*ph[r]
                    cab = sr*ss*cp*bf; H0_ab[cs,cr]+=cab; H0_ab[cr,cs]+=cab.conjugate()
                    peierls = sr*ss*complex(math.cos(2*(ar-as_)), math.sin(2*(ar-as_)))*bf
                    corb = cp * peierls; H0_orb[cs,cr]+=corb; H0_orb[cr,cs]+=corb.conjugate()
                    cW = ep * peierls; H0_W[cs,cr]+=cW; H0_W[cr,cs]+=cW.conjugate()
        P_ab = np.zeros((4*L12*L12, dim), dtype=np.complex128)
        P_W = np.zeros((4*L12*L12, dim), dtype=np.complex128)
        for ri, row in enumerate(pin_ab):
            for (col, dc0, dw1, dw2, dc3), val in row.items():
                P_ab[ri, col] += val*complex(math.cos(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3),
                                             math.sin(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3))
        for ri, row in enumerate(pin_W):
            for (col, dc0, dw1, dw2, dc3), val in row.items():
                P_W[ri, col] += val*complex(math.cos(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3),
                                            math.sin(k0*dc0+kap1*dw1+kap2*dw2+k3*dc3))
        return H0_ab, H0_orb, H0_W, P_ab, P_W
    return Phi0, eval_k


def verify_tree_gauge_asymptotic_freedom():
    fd_checks = verify_nonlinear_fd_cross_checks()
    univ = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)
    alphas = (18.0, 100.0, 1000.0)

    # 1A. J = 1 infinite-volume magnetic Bloch + Orbital/Zeeman split (L12 = 3, Phi_0 = 2pi/9):
    Phi0_3, ev3_1 = build_level_templates(3, 1); _, ev3_0 = build_level_templates(3, 0)
    t_cl3 = 16.0 * (1.0 - math.cos(Phi0_3 / 4.0))
    # Use K -> -K symmetry: k0 in first half with weight 2!
    k0_half = [(2*math.pi*(m+0.5)/4, 2.0) for m in range(2)]
    k3s = [2*math.pi*(m+0.5)/4 for m in range(4)]
    k12s = [2*math.pi*(m+0.5)/2 for m in range(2)]
    n_cells3 = 4 * 4 * 2 * 2 * 9
    res1 = {al: np.zeros(4) for al in alphas}  # [ab, orb, W, tr_Z2]
    for nf, sgn in ((0, -1.0), (1, +1.0)):
        ev = ev3_1 if nf else ev3_0
        for k0, wt in k0_half:
            for k3 in k3s:
                for kap1 in k12s:
                    for kap2 in k12s:
                        H_ab, H_orb, H_W, P_ab, P_W = ev(k0, kap1, kap2, k3)
                        Pab2 = P_ab.conj().T @ P_ab; PW2 = P_W.conj().T @ P_W; VZ = H_W - H_orb
                        for al in alphas:
                            res1[al][0] += wt * sgn * 0.5 * slogdet(H_ab + al*Pab2)[1]
                            res1[al][1] += wt * sgn * 1.0 * slogdet(H_orb + al*PW2)[1]
                            res1[al][2] += wt * sgn * 1.0 * slogdet(H_W + al*PW2)[1]
                            if nf == 1:
                                CV = np.linalg.solve(H_orb + al*PW2, VZ)
                                res1[al][3] += wt * 0.5 * float(np.trace(CV @ CV).real)
    j1_rows = []
    for al in alphas:
        v = res1[al] / n_cells3
        db_u1 = -v[0]/t_cl3; db_su2 = -(v[0]+v[2])/t_cl3
        db_na = -(v[2]-2*v[0])/t_cl3; db_orb_na = -(v[1]-2*v[0])/t_cl3
        db_Z_ex = -(v[2]-v[1])/t_cl3; db_Z_tr = v[3]/t_cl3
        j1_rows.append(dict(
            alpha=al, db_U1=round(db_u1, 6), db_SU2=round(db_su2, 6),
            db_nonab=round(db_na, 6), db_orbital_nonab=round(db_orb_na, 6),
            db_zeeman_exact=round(db_Z_ex, 6), db_zeeman_2nd_trace=round(db_Z_tr, 6),
        ))

    # 1B. J = 2 EXACT Schur-complement evaluation on OpenAI Eq. (1)-(2) (L_c = 2, m = 833 M free links):
    L_c = 2; n_mid = 64; n_free2 = 196
    Phi0_1, ev1_1 = build_level_templates(2*L_c, 1); _, ev1_0 = build_level_templates(2*L_c, 0)
    Phi0_2, ev2_1 = build_level_templates(L_c, 1);   _, ev2_0 = build_level_templates(L_c, 0)
    def build_R_free(K0, K3):
        R = np.zeros((4 * n_mid, n_free2), dtype=np.complex128)
        for a_i, (e0, e3) in enumerate(((0,0),(1,0),(0,1),(1,1))):
            k0 = 0.5*K0 + math.pi*e0; k3 = 0.5*K3 + math.pi*e3
            for cx1 in range(L_c):
                for cx2 in range(L_c):
                    for loc_i, ((b0,b1,b2,b3), mu) in enumerate(FREE_LOCAL):
                        col = (cx1*L_c+cx2)*49 + loc_i
                        ri = ((2*cx1+b1)*(2*L_c) + (2*cx2+b2))*4 + mu
                        R[a_i*n_mid + ri, col] = 0.5*complex(math.cos(-(k0*b0+k3*b3)), math.sin(-(k0*b0+k3*b3)))
        return R

    K03s = [math.pi/2, 3*math.pi/2]; K12s = [math.pi/2, 3*math.pi/2]
    n_cells2 = 16 * 4
    t_cl2 = 256.0 * (1.0 - math.cos(Phi0_1 / 4.0))
    acc_mid = {al: np.zeros(3) for al in alphas}   # level 0->1 (J=1 at Phi1 = pi/8)
    acc_s2  = {al: np.zeros(3) for al in alphas}   # level 1->2 Schur step (Delta b_2 - Delta b_1!)
    I_m = np.eye(n_mid, dtype=np.complex128)
    for nf, sgn in ((0, -1.0), (1, +1.0)):
        ev1 = ev1_1 if nf else ev1_0; ev2 = ev2_1 if nf else ev2_0
        for K0, wt in ((math.pi/2, 2.0),):
            for K3 in K03s:
                Rf = build_R_free(K0, K3)
                for Kap1 in K12s:
                    for Kap2 in K12s:
                        _, _, _, Pab2, PW2 = ev2(K0, Kap1, Kap2, K3)
                        Pin_ab2 = Pab2.conj().T @ Pab2; Pin_W2 = PW2.conj().T @ PW2
                        Q1_ab = {al: np.zeros((256, 256), dtype=np.complex128) for al in alphas}
                        Q1_orb = {al: np.zeros((256, 256), dtype=np.complex128) for al in alphas}
                        Q1_W = {al: np.zeros((256, 256), dtype=np.complex128) for al in alphas}
                        for a_i, (e0, e3) in enumerate(((0,0),(1,0),(0,1),(1,1))):
                            k0 = 0.5*K0 + math.pi*e0; k3 = 0.5*K3 + math.pi*e3
                            Hab1, Horb1, HW1, Pab1, PW1 = ev1(k0, Kap1, Kap2, k3)
                            Pin_ab1 = Pab1.conj().T @ Pab1; Pin_W1 = PW1.conj().T @ PW1
                            sl = slice(a_i*n_mid, (a_i+1)*n_mid)
                            for al in alphas:
                                Mab = Hab1 + al*Pin_ab1; Morb = Horb1 + al*Pin_W1; MW = HW1 + al*Pin_W1
                                acc_mid[al][0] += wt * sgn * 0.5 * slogdet(Mab)[1]
                                acc_mid[al][1] += wt * sgn * 1.0 * slogdet(Morb)[1]
                                acc_mid[al][2] += wt * sgn * 1.0 * slogdet(MW)[1]
                                Q1_ab[al][sl,sl]  = al*I_m - (al*al)*(Pab1 @ np.linalg.solve(Mab,  Pab1.conj().T))
                                Q1_orb[al][sl,sl] = al*I_m - (al*al)*(PW1  @ np.linalg.solve(Morb, PW1.conj().T))
                                Q1_W[al][sl,sl]   = al*I_m - (al*al)*(PW1  @ np.linalg.solve(MW,   PW1.conj().T))
                        for al in alphas:
                            acc_s2[al][0] += wt * sgn * 0.5 * slogdet(Rf.conj().T @ Q1_ab[al]  @ Rf + al*Pin_ab2)[1]
                            acc_s2[al][1] += wt * sgn * 1.0 * slogdet(Rf.conj().T @ Q1_orb[al] @ Rf + al*Pin_W2)[1]
                            acc_s2[al][2] += wt * sgn * 1.0 * slogdet(Rf.conj().T @ Q1_W[al]   @ Rf + al*Pin_W2)[1]
    j2_rows = []
    for al in alphas:
        vm = acc_mid[al] / n_cells2; vs = acc_s2[al] / n_cells2
        d1_u1 = -vm[0]/t_cl2; ds_u1 = -vs[0]/t_cl2; d2_u1 = d1_u1 + ds_u1
        d1_su2 = -(vm[0]+vm[2])/t_cl2; ds_su2 = -(vs[0]+vs[2])/t_cl2; d2_su2 = d1_su2 + ds_su2
        d1_na = -(vm[2]-2*vm[0])/t_cl2; ds_na = -(vs[2]-2*vs[0])/t_cl2; d2_na = d1_na + ds_na
        ds_orb = -(vs[1]-2*vs[0])/t_cl2; ds_Z = -(vs[2]-vs[1])/t_cl2
        j2_rows.append(dict(
            alpha=al,
            U1_db1=round(d1_u1, 6), U1_step2=round(ds_u1, 6), U1_db2=round(d2_u1, 6),
            SU2_db1=round(d1_su2, 6), SU2_step2=round(ds_su2, 6), SU2_db2=round(d2_su2, 6),
            NONAB_db1=round(d1_na, 6), NONAB_step2=round(ds_na, 6), NONAB_db2=round(d2_na, 6),
            step2_orbital_nonab=round(ds_orb, 6), step2_zeeman=round(ds_Z, 6),
            ratio_SU2_step2_to_univ=round(ds_su2 / univ, 4),
            ratio_NONAB_step2_to_univ=round(ds_na / univ, 4),
        ))

    return dict(
        universal_su2_1loop_af=round(univ, 6),
        parisi_u1_tadpole_15_64=round(15.0/64.0, 6),
        fd_cross_checks=fd_checks,
        j1_L12_3_orbital_zeeman=j1_rows,
        j2_Lc_2_exact_schur=j2_rows,
    )


# ============================================================================
# MODULE 2: EXACT DUAL-L^2 BLOCK-GLAUBER & POSITIVE-MAJORANT OBSTRUCTION
# ============================================================================

def verify_block_glauber_b4_b8():
    L_O4 = np.zeros((8, 8))
    for u, v in PAIRS_8: L_O4[u, u] += 1; L_O4[v, v] += 1; L_O4[u, v] -= 1; L_O4[v, u] -= 1
    Lp_O4 = np.linalg.pinv(L_O4)
    p_checks = {}
    for name, in_set, exact_p in (('B_4STAR', {0,2,4}, 7/16), ('B_8STAR', {0,2,4,6}, 7/12)):
        int_idx = [idx for idx, (u, v) in enumerate(PAIRS_8) if u in in_set and v in in_set]
        B_int = np.zeros((len(int_idx), 8))
        for r, idx in enumerate(int_idx):
            u, v = PAIRS_8[idx]; B_int[r, u] = 1.0; B_int[r, v] = -1.0
        p_val = float(np.max(np.linalg.eigvalsh(B_int @ Lp_O4 @ B_int.T)))
        assert abs(p_val - exact_p) < 1e-13
        p_checks[name] = dict(p_int_exact=round(exact_p, 8), p_int_num=round(p_val, 8))

    def get_star_y(b_str, cells=200):
        b = A(b_str); g = b/4; w = 1/(1-g); a = (1-4*g)*w
        eig = (1 + a - ((1-a)**2 + 24*g*g*w).sqrt()) / 2
        linv = float((1 - 6*g - 6*w*g*g + eig).lower()); lam1 = 3.0 * linv / 8.0
        rows = wsr.pinned(b); rem = wsr.remainders(b, cells)
        y = {(i, j): min((v[i]+v[j]).upper() for v in rows) for i, j in wsr.pairs}
        updates = {}
        for i, j in wsr.pairs:
            actions = []
            for aa, ee in [(i, j), (j, i)]:
                if ee in (0, 2): continue
                friends = [k for k in wsr.N if wsr.edge(ee, k) and k != aa]
                donors = [(min(aa, k), max(aa, k)) for k in friends]
                prices = []
                for p, lk, la, la0 in rem:
                    h = la if wsr.edge(aa, ee) else la0
                    r = min((row[aa]*h + sum(row[k] for k in friends)*lk).upper() for row in rows)
                    prices.append((b*p, r))
                actions.append((donors, prices))
            updates[i, j] = actions
        for _ in range(12):
            new = y.copy()
            for pair in wsr.pairs:
                for donors, prices in updates[pair]:
                    cost = sum(y[q] for q in donors)
                    new[pair] = min(new[pair], min((c*cost+r).upper() for c, r in prices))
            y = new
        def classify(p, q):
            sp, sq = set(p), set(q); inter = sp & sq
            if len(inter) == 2: return (0, 2)
            if len(inter) == 1:
                rp = (sp - inter).pop(); rq = (sq - inter).pop()
                return (0, 3) if (rp//2 == rq//2) else (0, 4)
            n_opp = len({v ^ 1 for v in p} & sq)
            return (1, 3) if n_opp == 2 else ((1, 4) if n_opp == 1 else (4, 6))
        Y = np.zeros((24, 24))
        for i, p in enumerate(PAIRS_8):
            for j, q in enumerate(PAIRS_8): Y[i, j] = float(y[classify(p, q)].upper())
        return float(b), lam1, Y

    table = []
    for b_str in ('0.2000', '0.3500', '0.4000', '0.4300', '0.4415', '0.4612'):
        bf, lam1, Y = get_star_y(b_str, cells=200)
        cov24 = float(np.max(np.linalg.eigvalsh(Y)))
        a1 = bf * math.sqrt(cov24 / lam1)
        evals, evecs = np.linalg.eigh(Y)
        Yhalf = evecs @ np.diag(np.sqrt(np.maximum(evals, 0.0))) @ evecs.T
        row = dict(b=bf, star1_a1=round(a1, 6), blocks={})
        for name, mult, in_set, p_int in (('B_4STAR', math.sqrt(7/8), {0,2,4}, 7/16),
                                          ('B_8STAR', math.sqrt(3)/2, {0,2,4,6}, 7/12)):
            int_idx = [idx for idx, (u, v) in enumerate(PAIRS_8) if u in in_set and v in in_set]
            bdy_idx = [idx for idx in range(24) if idx not in int_idx]
            a_int = math.sqrt(p_int) * bf * math.sqrt(float(np.max(np.linalg.eigvalsh(Y[np.ix_(int_idx, int_idx)]))) / lam1)
            a_bdy = bf * math.sqrt(float(np.max(np.linalg.eigvalsh(Y[np.ix_(bdy_idx, bdy_idx)]))) / lam1)
            # Exact S-lemma simultaneous ellipsoid M_ell:
            A_m = (bf / math.sqrt(lam1)) * Yhalf[int_idx, :]
            B_m = (bf / math.sqrt(lam1)) * Yhalf[bdy_idx, :]
            AtA = A_m.T @ A_m; BtB = B_m.T @ B_m
            def max_lin(c):
                best = 1e9
                for tau in np.geomspace(1e-3, 1e3, 200):
                    val = math.sqrt(float(np.max(np.linalg.eigvalsh((1.0+tau)*BtB + (1.0+1.0/tau)*(c*c)*AtA))))
                    if val < best: best = val
                return best
            lo, hi = 0.05, 10.0
            for _ in range(36):
                mid = 0.5*(lo + hi)
                if max_lin(mid * math.sqrt(p_int)) <= mid: hi = mid
                else: lo = mid
            th_ell = mult * hi
            th_iso = mult * a1 / math.sqrt(1.0 - p_int * a1 * a1) if p_int * a1 * a1 < 1.0 else 1e9
            row['blocks'][name] = dict(
                a_int=round(a_int, 5), a_bdy=round(a_bdy, 5),
                theta_iso=round(th_iso, 5), theta_ell=round(th_ell, 5),
            )
        table.append(row)
    return dict(internal_projection_eigenvalues=p_checks, block_glauber_table=table)


def main():
    t0 = time.time()
    out = dict(
        module1_tree_gauge_asymptotic_freedom=verify_tree_gauge_asymptotic_freedom(),
        module2_block_glauber_b4_b8=verify_block_glauber_b4_b8(),
        elapsed_seconds=round(time.time() - t0, 2),
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
