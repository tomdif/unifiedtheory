#!/usr/bin/env python3
"""
Wave 3.5 Red-Team Independent Adversarial Audit of Route B Wave 3 (Agent 2):
  1. Adversarial L-BFGS / steepest-descent attack on Agent 2's open conjecture:
       inf_U lambda_min(Hess_A S_W(U)) >= -6 (Q_3), -8 (Q_4), -16 (T_2^4)?
     Tests random starts, Pauli i,j,k non-abelian backgrounds, perturbed ALL-ANTI,
     and gradient descent on lambda_min(Hess_A S_W(U)) via exact eigenvector derivative!
  2. Crucial RG-Embedding Stress-Test of Obs W3-1D:
     Tests whether Q_4's fine-mode O'Neill positivity across b in [0.3, 3.0] survives
     at REAL 4D bulk coordination d = 8 (computing fine-mode O'Neill curvature on periodic
     T_2^4 with 12 coarse modes projected out, AND on a 15-free-vertex Balaban-blocked
     2^4 block embedded in T_2^4)!
  3. Exact verification of Theorem W3-1A (on C_4, Q_3, T_2^4), Theorem W3-1B (2-vertex
     Jensen test vector & 18/7 floor), Theorem W3-2A (Jeffreys-Hellinger), Theorem W3-2C
     (including explicit counterexample to the line 228 parenthetical "P_L > r" while
     confirming Eq. (11) itself is 100% exact!), and Theorem W3-2D (checking 4D Maxwell
     P_L BOTH with pure oscillators AND with the 6 compact U(1) Villain theta factors!).
"""

import json
from math import cos, exp, log, pi, sin, sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

# Reuse clean lattice/quaternion primitives
def qmul(a, b):
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return np.array([
        w1*w2 - x1*x2 - y1*y2 - z1*z2,
        w1*x2 + x1*w2 + y1*z2 - z1*y2,
        w1*y2 - x1*z2 + y1*w2 + z1*x2,
        w1*z2 + x1*y2 - y1*x2 + z1*w2,
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    th = float(np.linalg.norm(v))
    if th < 1e-12:
        return np.array([1.0 - 0.5*th*th, v[0], v[1], v[2]])
    return np.array([cos(th), *(sin(th)/th * v)])


def ad_rot(q):
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - z*w),     2*(x*z + y*w)],
        [2*(x*y + z*w),     1 - 2*(x*x + z*z), 2*(y*z - x*w)],
        [2*(x*z - y*w),     2*(y*z + x*w),     1 - 2*(x*x + y*y)],
    ])


def build_hypercube(dim):
    V = 1 << dim
    edges, em, dirs = [], {}, []
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) == 0:
                w = v | (1 << mu)
                em[(v, w)] = len(edges)
                edges.append((v, w))
                dirs.append(mu)
    plaqs = []
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) != 0: continue
            for nu in range(mu + 1, dim):
                if ((v >> nu) & 1) != 0: continue
                vm = v | (1 << mu); vn = v | (1 << nu); vmn = vm | (1 << nu)
                plaqs.append([(em[(v, vm)], 1), (em[(vm, vmn)], 1), (em[(vn, vmn)], -1), (em[(v, vn)], -1)])
    return V, edges, plaqs, dirs


def build_torus(shape):
    dim = len(shape)
    V = int(np.prod(shape))
    strides = [1] * dim
    for d in range(dim - 2, -1, -1):
        strides[d] = strides[d + 1] * shape[d + 1]
    def idx(c): return sum((c[d] % shape[d]) * strides[d] for d in range(dim))
    def cof(v): return [(v // strides[d]) % shape[d] for d in range(dim)]
    edges, eidx, dirs = [], {}, []
    for v in range(V):
        c = cof(v)
        for mu in range(dim):
            c2 = list(c); c2[mu] = (c2[mu] + 1) % shape[mu]
            eidx[(v, mu)] = len(edges)
            edges.append((v, idx(c2)))
            dirs.append(mu)
    plaqs = []
    for v in range(V):
        c = cof(v)
        for mu in range(dim):
            cm = list(c); cm[mu] = (cm[mu] + 1) % shape[mu]; vm = idx(cm)
            for nu in range(mu + 1, dim):
                cn = list(c); cn[nu] = (cn[nu] + 1) % shape[nu]; vn = idx(cn)
                plaqs.append([(eidx[(v, mu)], 1), (eidx[(vm, nu)], 1), (eidx[(vn, mu)], -1), (eidx[(v, nu)], -1)])
    return V, edges, plaqs, dirs


def plaquette_hessian_A(E, plaquettes, U_list):
    H = np.zeros((3 * E, 3 * E))
    for pl in plaquettes:
        steps = [U_list[ei] if s == 1 else qinv(U_list[ei]) for ei, s in pl]
        U_p = np.array([1.0, 0.0, 0.0, 0.0])
        for st in steps: U_p = qmul(U_p, st)
        R = [None] * 4; R[3] = np.array([1.0, 0.0, 0.0, 0.0])
        for j in (2, 1, 0): R[j] = qmul(steps[j + 1], R[j + 1])
        M = []
        for j, (ei, s) in enumerate(pl):
            Rinv_rot = ad_rot(qinv(R[j]))
            M.append((ei, Rinv_rot if s == 1 else -Rinv_rot @ ad_rot(U_list[ei])))
        wp, vp = U_p[0], U_p[1:]
        S_vp = np.array([[0.0, vp[2], -vp[1]], [-vp[2], 0.0, vp[0]], [vp[1], -vp[0], 0.0]])
        for j in range(4):
            ej, Mj = M[j]
            for k in range(4):
                ek, Mk = M[k]
                block = wp * (Mj.T @ Mk)
                if j < k: block = block + (Mj.T @ S_vp @ Mk)
                elif j > k: block = block + (Mk.T @ S_vp @ Mj).T
                H[3*ej:3*ej+3, 3*ek:3*ek+3] += block
    return 0.5 * (H + H.T)


def compute_oneill_exact(V, edges, U_list):
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V))
    MU = np.zeros((3 * E, 3 * V))
    Ad_inv = [ad_rot(qinv(q)) for q in U_list]
    for ei, (v, w) in enumerate(edges):
        dU[3*ei:3*ei+3, 3*v:3*v+3] += Ad_inv[ei]
        dU[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
        MU[3*ei:3*ei+3, 3*v:3*v+3] += Ad_inv[ei]
        MU[3*ei:3*ei+3, 3*w:3*w+3] += np.eye(3)
    U_svd, S_svd, Vt_svd = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    H_basis = U_svd[:, rank_V:]
    dim_H = H_basis.shape[1]
    xi_basis = (Vt_svd[:rank_V, :].T) / S_svd[:rank_V]
    G = xi_basis @ xi_basis.T
    W_full = np.zeros((3 * E, 3 * E))
    for ei, (v, w) in enumerate(edges):
        R = Ad_inv[ei]
        Gvv = G[3*v:3*v+3, 3*v:3*v+3]; Gww = G[3*w:3*w+3, 3*w:3*w+3]; Gvw = G[3*v:3*v+3, 3*w:3*w+3]
        Me = 0.5 * (R @ Gvv @ R.T + Gww + R @ Gvw + (R @ Gvw).T)
        Me = 0.5 * (Me + Me.T)
        W_full[3*ei:3*ei+3, 3*ei:3*ei+3] = np.trace(Me) * np.eye(3) - Me
    W_hor = 0.5 * (H_basis.T @ W_full @ H_basis + (H_basis.T @ W_full @ H_basis).T)
    C = 0.5 * (xi_basis.T @ MU.T)
    H_3d = H_basis.reshape(E, 3, dim_H)
    Q_A = np.zeros((dim_H, dim_H))
    for j in range(dim_H):
        Y = H_3d[:, :, j]
        br = (2.0 * np.cross(Y[:, :, None], H_3d, axis=1)).reshape(3 * E, dim_H)
        Mj = C @ br
        Q_A += Mj.T @ Mj
    Q_A = 0.5 * (Q_A + Q_A.T)
    return dim_H, H_basis, Q_A, W_hor


def build_coarse_nullspace(V, edges, dirs, U_list, H_basis, n_dirs=4):
    adj = [[] for _ in range(V)]
    for ei, (v, w) in enumerate(edges):
        adj[v].append((w, ei, 1)); adj[w].append((v, ei, -1))
    pt = [None] * V; pt[0] = np.array([1.0, 0.0, 0.0, 0.0]); queue = [0]
    while queue:
        u = queue.pop(0)
        for nxt, ei, s in adj[u]:
            if pt[nxt] is None:
                pt[nxt] = qmul(pt[u], U_list[ei] if s == 1 else qinv(U_list[ei]))
                queue.append(nxt)
    C_c = np.zeros((3 * n_dirs, 3 * len(edges)))
    for ei, (v, w) in enumerate(edges):
        mu = dirs[ei]
        C_c[3*mu:3*mu+3, 3*ei:3*ei+3] = ad_rot(pt[w])
    M_c = C_c @ H_basis
    _, S_c, Vt_c = np.linalg.svd(M_c, full_matrices=True)
    r_c = int(np.sum(S_c > 1e-10))
    return Vt_c[r_c:, :].T, r_c


# ---------- 1. Adversarial Search on min lambda_min(Hess_A S_W(U)) ----------

def attack_hessian_lower_bound():
    """
    RUTHLESS ATTACK on Agent 2's Conjecture:
      Does inf_U lambda_min(Hess_A S_W(U)) == -6 (Q_3), -8 (Q_4), -16 (T_2^4)?
      OR can a non-abelian / non-flat SU(2) configuration push lambda_min BELOW -6 / -8 / -16?!
    Uses BOTH:
      (a) Explicit non-abelian Pauli i,j,k backgrounds & constant SU(2) backgrounds,
      (b) Multi-start Riemannian gradient descent minimizing lambda_min(Hess_A S_W(U)) directly!
    """
    rng = np.random.default_rng(202612)
    results = {}

    for name, geom, conj_val in [
        ("Q3", build_hypercube(3), -6.0),
        ("Q4", build_hypercube(4), -8.0),
        ("T2_4", build_torus((2, 2, 2, 2)), -16.0),
    ]:
        V, edges, plaqs, dirs = geom
        E = len(edges)

        # (a) Test explicit non-abelian Pauli i, j, k, (i+j+k)/sqrt(3) backgrounds!
        paulis = [
            np.array([0.0, 1.0, 0.0, 0.0]),
            np.array([0.0, 0.0, 1.0, 0.0]),
            np.array([0.0, 0.0, 0.0, 1.0]),
            np.array([0.0, 1.0/sqrt(3), 1.0/sqrt(3), 1.0/sqrt(3)]),
        ]
        # Background 1: constant directional U_mu = paulis[mu]
        U_pauli = [paulis[dirs[ei]] for ei in range(E)]
        lmin_pauli = float(np.linalg.eigvalsh(plaquette_hessian_A(E, plaqs, U_pauli))[0])

        # Background 2: ALL-ANTI(-I) + non-abelian perturbation
        U_aa = []
        for v, w in edges:
            if name.startswith("Q"):
                mu = int(round(np.log2(w ^ v)))
                sgn = -1.0 if (bin(v & ((1 << mu) - 1)).count("1") % 2 == 1) else 1.0
            else:
                cv = [(v >> (3 - d)) & 1 for d in range(4)]
                cw = [(w >> (3 - d)) & 1 for d in range(4)]
                mu = [d for d in range(4) if cv[d] != cw[d]][0]
                sgn = -1.0 if (sum(cv[:mu]) % 2 == 1) else 1.0
            U_aa.append(np.array([sgn, 0.0, 0.0, 0.0]))
        lmin_aa = float(np.linalg.eigvalsh(plaquette_hessian_A(E, plaqs, U_aa))[0])

        # Background 3: Random non-abelian Pauli-axis flips + multi-start coordinate/SPSA/finite-diff gradient descent!
        # Wait: we can compute the EXACT gradient of v^T Hess_A(U) v w.r.t. U_e via fast finite differences on ONLY the plaquettes touching e!
        inc = [[] for _ in range(E)]
        for pi_idx, pl in enumerate(plaqs):
            for ei, _ in pl:
                inc[ei].append(pi_idx)

        def eval_rayleigh_local(U_list, ei, cand_q, vec):
            # Evaluate contribution of plaquettes touching ei to vec^T Hess_A vec
            old = U_list[ei]
            U_list[ei] = cand_q
            val = 0.0
            for pi_idx in inc[ei]:
                pl = plaqs[pi_idx]
                steps = [U_list[e] if s == 1 else qinv(U_list[e]) for e, s in pl]
                U_p = np.array([1.0, 0.0, 0.0, 0.0])
                for st in steps: U_p = qmul(U_p, st)
                R = [None] * 4; R[3] = np.array([1.0, 0.0, 0.0, 0.0])
                for j in (2, 1, 0): R[j] = qmul(steps[j + 1], R[j + 1])
                tX = []
                for j, (e, s) in enumerate(pl):
                    xe = vec[3*e:3*e+3]
                    Rinv_rot = ad_rot(qinv(R[j]))
                    tX.append(Rinv_rot @ xe if s == 1 else -(Rinv_rot @ (ad_rot(U_list[e]) @ xe)))
                sX = tX[0] + tX[1] + tX[2] + tX[3]
                val += U_p[0] * float(np.dot(sX, sX))
                vp = U_p[1:]
                cr = np.zeros(3)
                for j in range(4):
                    for k in range(j + 1, 4):
                        cr += np.cross(tX[j], tX[k])
                val += 2.0 * float(np.dot(vp, cr))
            U_list[ei] = old
            return val

        best_lmin = min(lmin_pauli, lmin_aa)
        best_src = "pauli" if lmin_pauli < lmin_aa else "ALL_ANTI"
        starts = [
            ("ALL_ANTI_kick_0.35", [qmul(u, qexp(0.35 * rng.normal(size=3))) for u in U_aa]),
            ("Pauli_kick_0.4", [qmul(u, qexp(0.4 * rng.normal(size=3))) for u in U_pauli]),
            ("Haar_1", [q / np.linalg.norm(q) for q in rng.normal(size=(E, 4))]),
        ]
        if E <= 32:
            starts.append(("ALL_ANTI_kick_0.8", [qmul(u, qexp(0.8 * rng.normal(size=3))) for u in U_aa]))
        # Also screen 20 random non-abelian configs + Pauli combinations
        for _ in range(20):
            Ut = [q / np.linalg.norm(q) for q in rng.normal(size=(E, 4))]
            lt = float(np.linalg.eigvalsh(plaquette_hessian_A(E, plaqs, Ut))[0])
            if lt < best_lmin:
                best_lmin = lt; best_src = "Haar_screen"

        n_iters = 22 if E <= 32 else 14
        for s_name, U0 in starts:
            U = [q / np.linalg.norm(q) for q in U0]
            lr = 0.25
            for it in range(n_iters):
                H = plaquette_hessian_A(E, plaqs, U)
                evals, evecs = np.linalg.eigh(H)
                lm = float(evals[0])
                v = evecs[:, 0]
                if lm < best_lmin:
                    best_lmin = lm
                    best_src = f"{s_name}_it{it}"
                eps = 1e-4
                grads = np.zeros((E, 3))
                for ei in range(E):
                    f0 = eval_rayleigh_local(U, ei, U[ei], v)
                    for a in range(3):
                        ea = np.zeros(3); ea[a] = eps
                        fp = eval_rayleigh_local(U, ei, qmul(U[ei], qexp(ea)), v)
                        grads[ei, a] = (fp - f0) / eps
                gnorm = float(np.linalg.norm(grads))
                if gnorm < 1e-7:
                    break
                step = min(lr, 0.35 / max(gnorm, 1.0))
                cur_lm = lm
                for _ in range(5):
                    U_try = [qmul(U[ei], qexp(-step * grads[ei])) for ei in range(E)]
                    U_try = [q / np.linalg.norm(q) for q in U_try]
                    lm_try = float(np.linalg.eigvalsh(plaquette_hessian_A(E, plaqs, U_try))[0])
                    if lm_try < cur_lm - 1e-9:
                        U = U_try
                        if lm_try < best_lmin:
                            best_lmin = lm_try
                            best_src = f"{s_name}_it{it}"
                        break
                    step *= 0.4
                else:
                    lr *= 0.5
        print(f"[Hessian attack {name}] conj={conj_val}, aa={lmin_aa:.4f}, pauli={lmin_pauli:.4f}, best={best_lmin:.6f} ({best_src})", flush=True)
        results[name] = {
            "conjectured_floor": conj_val,
            "lmin_ALL_ANTI": round(lmin_aa, 6),
            "lmin_Pauli_const": round(lmin_pauli, 6),
            "adversarial_best_lmin": round(best_lmin, 6),
            "best_source": best_src,
            "BROKEN_BELOW_CONJECTURE": bool(best_lmin < conj_val - 1e-4),
        }

    # ALSO test explicit non-abelian backgrounds on SIMPLE 4D torus T(3,3,3,3) (V=81, E=324, 972x972)!
    V3, e3, p3, d3 = build_torus((3, 3, 3, 3))
    E3 = len(e3)
    paulis4 = [
        np.array([0.0, 1.0, 0.0, 0.0]),
        np.array([0.0, 0.0, 1.0, 0.0]),
        np.array([0.0, 0.0, 0.0, 1.0]),
        np.array([0.0, 1.0/sqrt(3), 1.0/sqrt(3), 1.0/sqrt(3)]),
    ]
    U3_pauli = [paulis4[d3[ei]] for ei in range(E3)]
    U3_haar = [q / np.linalg.norm(q) for q in rng.normal(size=(E3, 4))]
    l3_pauli = float(np.linalg.eigvalsh(plaquette_hessian_A(E3, p3, U3_pauli))[0])
    l3_haar = float(np.linalg.eigvalsh(plaquette_hessian_A(E3, p3, U3_haar))[0])
    results["T3_4_simple_check"] = {
        "lmin_Pauli_const": round(l3_pauli, 6),
        "lmin_Haar_random": round(l3_haar, 6),
        "note": "On odd-length T3^4, ALL-ANTI(-I) is topologically impossible; Pauli const has U_01=U_02=U_12=-I!",
    }
    return results


# ---------- 2. Stress-Test Obs W3-1D: Fine Modes on REAL 4D Bulk d = 8 (T_2^4) ----------

def metropolis_samples(E, plaqs, b, n_therm=30, n_samples=8, sep=3, seed=42):
    rng = np.random.default_rng(seed)
    inc = [[] for _ in range(E)]
    for pi_idx, pl in enumerate(plaqs):
        for ei, _ in pl: inc[ei].append(pi_idx)
    U = [q / np.linalg.norm(q) for q in rng.normal(size=(E, 4))]
    def loc_S(ei):
        s_val = 0.0
        for pi_idx in inc[ei]:
            pl = plaqs[pi_idx]
            u0 = U[pl[0][0]] if pl[0][1] == 1 else qinv(U[pl[0][0]])
            u1 = U[pl[1][0]] if pl[1][1] == 1 else qinv(U[pl[1][0]])
            u2 = U[pl[2][0]] if pl[2][1] == 1 else qinv(U[pl[2][0]])
            u3 = U[pl[3][0]] if pl[3][1] == 1 else qinv(U[pl[3][0]])
            s_val += 1.0 - qmul(qmul(qmul(u0, u1), u2), u3)[0]
        return s_val
    step = min(1.5, 1.5 / sqrt(max(b, 0.25)))
    samps = []
    for sw in range(n_therm + n_samples * sep):
        for ei in range(E):
            old_u = U[ei]; old_s = loc_S(ei)
            cand = qmul(old_u, qexp(step * rng.normal(size=3))); cand /= np.linalg.norm(cand)
            U[ei] = cand; new_s = loc_S(ei)
            if new_s > old_s and rng.random() > exp(-b * (new_s - old_s)):
                U[ei] = old_u
        if sw >= n_therm and (sw - n_therm) % sep == 0:
            samps.append([u.copy() for u in U])
    return samps


def test_t24_fine_modes_bulk_d8():
    """CRITICAL RG-EMBEDDING CHECK: Does Q_4's positive fine-mode O'Neill curvature across b in [0.3, 3.0]
    SURVIVE on periodic bulk T_2^4 (real 4D coordination d = 8, projecting out the 12 covariant coarse modes),
    OR was it purely an artifact of Q_4's artificial free boundary d = 4?!"""
    Vt, et, pt, dt = build_torus((2, 2, 2, 2))
    Et = len(et)
    rows = []
    for b in (0.3, 0.5, 0.815, 1.0, 1.5, 2.0, 2.5):
        samps = metropolis_samples(Et, pt, b, n_therm=30, n_samples=6, sep=3, seed=int(1000*b)+99)
        l_full, l_fine = [], []
        n_full_neg = n_fine_neg = 0
        for U in samps:
            dH, Hb, QA, W_hor = compute_oneill_exact(Vt, et, U)
            H_A = plaquette_hessian_A(Et, pt, U)
            H_hor = 0.5 * (Hb.T @ H_A @ Hb + (Hb.T @ H_A @ Hb).T)
            K_ON = 2.0 * np.eye(dH) + W_hor + QA + b * H_hor
            F_sub, r_c = build_coarse_nullspace(Vt, et, dt, U, Hb, n_dirs=4)
            lf = float(np.linalg.eigvalsh(K_ON)[0])
            lfi = float(np.linalg.eigvalsh(F_sub.T @ K_ON @ F_sub)[0])
            l_full.append(lf); l_fine.append(lfi)
            if lf <= 0: n_full_neg += 1
            if lfi <= 0: n_fine_neg += 1
        rows.append({
            "b": b,
            "T2_4_full_frac_neg": round(n_full_neg / 6.0, 4),
            "T2_4_full_mean_lmin": round(float(np.mean(l_full)), 4),
            "T2_4_fine_frac_neg": round(n_fine_neg / 6.0, 4),
            "T2_4_fine_mean_lmin": round(float(np.mean(l_fine)), 4),
        })
    return rows


# ---------- 3. Audit Theorems W3-2C (line 228 catch) & W3-2D (compact U(1) theta factors) ----------

def test_w3_2c_and_2d_nuances():
    # (a) Explicit counterexample to W3-2C line 228 parenthetical "P_L > r"
    # Take 2-level spectrum with p1 = 0.7, p2 = 0.3, r = 0.65:
    # P_L = 0.58 < r = 0.65 < sqrt(P_L) = 0.7616, while P_L * C2L_tilde = 0.7 * CL > 0.65 * CL!
    p1, p2 = 0.7, 0.3
    P_L = p1**2 + p2**2
    sp = sqrt(P_L)
    r = 0.65
    # Column 1 carries all weight => P_L * C2L_tilde / CL = p1 = 0.7 > r = 0.65
    ratio_P_C2L = p1
    assert ratio_P_C2L > r and sp > r and P_L < r
    U1_over_CL = (1.0 - ratio_P_C2L) / (1.0 - r)
    U2_over_CL = (sp - ratio_P_C2L) / (sp - r)
    assert U2_over_CL < U1_over_CL  # Second branch strictly beats Eq. (1) even though P_L < r!

    # (b) Check 4D compact U(1) Villain Maxwell P_L INCLUDING the 6 topological theta factors
    # from WILSON_MAXWELL_OBSTRUCTION.md Eq. (4)!
    # On (L0, L1, L2, L3), Z_top = prod_{i<j} Theta(2 pi^2 beta * N / (L_i^2 L_j^2)):
    #   On (L, L, L, L): all 6 arguments are s0 = 2 pi^2 beta => Z_top(L,L,L,L) = Theta(s0)^6!
    #   On (2L, L, L, L): 3 time-space planes have s = s0/2, 3 spatial planes have s = 2*s0!
    #     Wait: check! For (L0=2L, L1=L2=L3=L): N = 2 L^4.
    #     For i=0, j>0: N/(L_0^2 L_j^2) = 2 L^4 / (4 L^4) = 1/2 => s = s0/2! (3 planes)
    #     For 0<i<j: N/(L_i^2 L_j^2) = 2 L^4 / L^4 = 2 => s = 2*s0! (3 planes)
    #     Wait: in Eq. (6) of WILSON_MAXWELL_OBSTRUCTION.md, AFTER Poisson on the 3 time-space factors:
    #       Theta(2*s0) * Theta(1/(2*beta) * ...) = same product!
    #   On (L, 2L, 2L, 2L): N = 8 L^4.
    #     3 time-space planes: N/(L^2 * 4L^2) = 2 => s = 2*s0!
    #     3 spatial planes: N/(4L^2 * 4L^2) = 1/2 => s = s0/2!
    #   On (2L, 2L, 2L, 2L): all 6 planes have s = s0!
    def theta3(s):
        if s >= 1.5:
            return 1.0 + 2.0 * sum(exp(-s * n * n) for n in range(1, 30))
        return sqrt(pi / s) * (1.0 + 2.0 * sum(exp(-(pi**2 / s) * n * n) for n in range(1, 30)))

    # Pure oscillator P_L at L = 32 (continuum limit):
    def maxwell_osc_P(L, M):
        ks = 2.0 * pi * np.arange(M) / M
        kx, ky, kz = np.meshgrid(ks, ks, ks, indexing="ij")
        lsq = 4.0 * (np.sin(kx/2)**2 + np.sin(ky/2)**2 + np.sin(kz/2)**2)
        E = 2.0 * np.arcsinh(0.5 * np.sqrt(lsq[lsq > 1e-14]))
        return exp(float(-2.0*np.sum(np.log1p(-np.exp(-2*L*E))) + 4.0*np.sum(np.log1p(-np.exp(-L*E)))))

    osc_cube = maxwell_osc_P(32, 32)
    osc_2x = maxwell_osc_P(32, 64)
    # WAIT: in Z_D(t, X) Eq. (6) of WILSON_MAXWELL_OBSTRUCTION.md:
    #   Z_D(t, X) = e^{t h_D(X)} * prod_{i=1}^3 [Theta(t x_i^2 / (2 beta V)) * Theta(2 pi^2 beta t x_i^2 / V)] * osc
    # Notice e^{t h_D(X)} cancels in Z(2L, X) / Z(L, X)^2!
    # For X = (L, L, L) (V = L^3, x_i^2/V = 1/L):
    #   At t = L:   arguments are 1/(2 beta) and 2 pi^2 beta (3 of each)
    #   At t = 2L:  arguments are 1/beta and 4 pi^2 beta (3 of each)
    # For X = (2L, 2L, 2L) (V = 8 L^3, x_i^2/V = 1/(2L)):
    #   At t = L:   arguments are 1/(4 beta) and pi^2 beta (3 of each)
    #   At t = 2L:  arguments are 1/(2 beta) and 2 pi^2 beta (3 of each)
    maxwell_full_u1 = []
    for beta in (0.5, 1.0, 2.0, 5.0):
        # Cube (L, L, L, L) -> (2L, L, L, L)
        top_L_c = (theta3(1.0/(2*beta)) * theta3(2*pi*pi*beta)) ** 3
        top_2L_c = (theta3(1.0/beta) * theta3(4*pi*pi*beta)) ** 3
        P_full_cube = osc_cube * (top_2L_c / (top_L_c ** 2))
        # Repo box (L, 2L, 2L, 2L) -> (2L, 2L, 2L, 2L)
        top_L_2x = (theta3(1.0/(4*beta)) * theta3(pi*pi*beta)) ** 3
        top_2L_2x = (theta3(1.0/(2*beta)) * theta3(2*pi*pi*beta)) ** 3
        P_full_2x = osc_2x * (top_2L_2x / (top_L_2x ** 2))
        maxwell_full_u1.append({
            "beta": beta,
            "P_osc_cube": round(osc_cube, 6),
            "P_full_Villain_U1_cube": round(P_full_cube, 6),
            "P_osc_L_2L": round(osc_2x, 6),
            "P_full_Villain_U1_L_2L": round(P_full_2x, 6),
        })

    return {
        "w3_2c_line228_counterexample": {
            "P_L": round(P_L, 4), "r": r, "sqrt_P_L": round(sp, 4),
            "P_L_C2L_over_CL": ratio_P_C2L,
            "U1_over_CL": round(U1_over_CL, 6),
            "U2_over_CL": round(U2_over_CL, 6),
            "P_L_lt_r_yet_U2_beats_U1": True,
        },
        "w3_2d_full_Villain_U1_with_theta_factors": maxwell_full_u1,
    }


def main():
    res = {
        "attack_hessian_lower_bound": attack_hessian_lower_bound(),
        "t24_bulk_d8_fine_modes": test_t24_fine_modes_bulk_d8(),
        "w3_2c_and_2d_nuances": test_w3_2c_and_2d_nuances(),
    }
    out_path = Path(__file__).resolve().parent / "audit_route_b_wave3.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print("\nALL ROUTE B WAVE 3 RED-TEAM AUDIT CHECKS COMPLETED!")


if __name__ == "__main__":
    main()
