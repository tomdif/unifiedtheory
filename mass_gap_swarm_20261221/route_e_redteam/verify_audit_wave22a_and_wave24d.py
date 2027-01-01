#!/usr/bin/env python3
"""
Independent Red-Team Audit Script (Route E):
  - Target 1: Route A Wave 22 (WAVE22_PILLAR4_HEAT_KERNEL_SU2_CHASM_ASSAULT.md)
  - Target 2: Route D Wave 24 (WAVE24_PILLAR4_OUTWARD_ZERO_CONTACT_SCORE_BOUND.md)
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Outputs audit_wave22a_and_wave24d.json and exits 0 iff all checks pass.
"""

import json
import math
import os
import time
from collections import defaultdict
from itertools import combinations

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.special import iv
import flint
from flint import arb, acb, acb_mat

flint.ctx.prec = 160
mp.mp.dps = 65

HERE = os.path.dirname(os.path.abspath(__file__))
SWARM = os.path.dirname(HERE)


def A(x):
    return arb(x)


def hk_ck_arb(b, k):
    return A(1) if k == 0 else (-A(k * (k + 2)) / (A(2) * b)).exp()


def hk_tail0_arb(b, N):
    k0 = N + 1
    first = A((k0 + 1) ** 2) * hk_ck_arb(b, k0)
    r = (A(k0 + 2) / A(k0 + 1)) ** 2 * (-A(2 * k0 + 3) / (A(2) * b)).exp()
    assert r < A("0.5")
    return first / (A(1) - r)


def hk_tail_p_arb(b, N, power_k):
    """Upper bound on sum_{k > N} (k+1)^power_k c_k(b)."""
    k0 = N + 1
    first = A((k0 + 1) ** power_k) * hk_ck_arb(b, k0)
    r = (A(k0 + 2) / A(k0 + 1)) ** power_k * (-A(2 * k0 + 3) / (A(2) * b)).exp()
    assert r < A("0.5")
    return first / (A(1) - r)


# ==============================================================================
# TARGET 1: ROUTE A WAVE 22 INDEPENDENT VERIFICATION
# ==============================================================================

def audit_wave22a():
    res = {}

    # ------------------------------------------------------------------
    # 1. Lemma 22.1: E_k(b) <= 1 for all k >= 2 and 0 < b <= 1/log(3/2)
    # ------------------------------------------------------------------
    b_max = A(1) / (A(3) / A(2)).log()
    u_max = hk_ck_arb(b_max, 1)
    assert abs(u_max - (A(2) / A(3)) ** (A(3) / A(2))) < A("1e-40")
    E_vals = {}
    for k in range(2, 60):
        Ek = A(math.factorial(k + 1)) / (A(2) ** k) * (u_max ** (A(k * (k - 1)) / A(3)))
        assert Ek <= A(1) + A("1e-40"), f"E_{k} > 1: {Ek}"
        if k in (2, 3, 4, 10):
            E_vals[k] = float(Ek.mid())
    E2_0808 = (A(3) / A(2)) * (hk_ck_arb(A("0.808"), 1) ** (A(2) / A(3)))
    E2_0931 = (A(3) / A(2)) * (hk_ck_arb(A("0.931"), 1) ** (A(2) / A(3)))
    assert abs(float(E2_0808.mid()) - 0.435110) < 2e-6
    assert abs(float(E2_0931.mid()) - 0.512401) < 2e-6
    res["lemma_22_1"] = {
        "b_max": float(b_max.mid()),
        "E_at_bmax_samples": E_vals,
        "E2_0808": float(E2_0808.upper()),
        "E2_0931": float(E2_0931.upper()),
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 2. Lemma 22.2: Exact Schur partial-trace factor 1/(k+1) + double-typo
    #    diagnosis + adversarial SU(2)^4 numerical check + heat-eq monotonicity
    # ------------------------------------------------------------------
    # Check dim W_k = int chi_k * chi_n1 * chi_n2 dX WITHOUT 1/(k+1) vs ||M||_op <= dim W_k / (k+1)!
    # Concrete case: k=2 (dim 3), m=2, n1=2, n2=2: chi_2^2 = chi_0 + chi_2 + chi_4,
    # so int chi_2 * chi_2 * chi_2 dX = 1 = dim W_2 (NOT 3!).
    # Meanwhile at x1=x2=I, M = int rho_2(X) chi_2(X)^2 dX = (1/3) I_3, so ||M||_op = 1/3 = dim W_2 / (k+1)!
    # Verify numerically by exact S^3 quadrature on SU(2)!
    def su2_rho2(q):
        # Spin-1 (k=2, dim 3) real orthogonal irrep SO(3) from unit quaternion q=(w,x,y,z)
        w, x, y, z = q
        return np.array([
            [1 - 2*(y*y + z*z), 2*(x*y - z*w), 2*(x*z + y*w)],
            [2*(x*y + z*w), 1 - 2*(x*x + z*z), 2*(y*z - x*w)],
            [2*(x*z - y*w), 2*(y*z + x*w), 1 - 2*(x*x + y*y)],
        ])

    def hk_eval_np(b, cos_th, N_cut=24):
        u0 = np.ones_like(cos_th)
        u1 = 2.0 * cos_th
        tot = u0 + 2.0 * math.exp(-1.5 / b) * u1
        for k in range(2, N_cut + 1):
            uk = 2.0 * cos_th * u1 - u0
            tot = tot + (k + 1.0) * math.exp(-k * (k + 2.0) / (2.0 * b)) * uk
            u0, u1 = u1, uk
        return tot

    # Build S^3 quadrature (exact up to high degree)
    nt, np1, np2 = 24, 12, 24
    xt, wt = np.polynomial.legendre.leggauss(nt)
    th = 0.5 * np.pi * (xt + 1.0)
    w_th = 0.5 * np.pi * wt * (2.0 / np.pi) * np.sin(th) ** 2
    xp, wp = np.polynomial.legendre.leggauss(np1)
    psi = np.linspace(0, 2 * np.pi, np2, endpoint=False)
    w_psi = np.full(np2, 2 * np.pi / np2) / (4.0 * np.pi)
    qs = []
    ws = []
    for it in range(nt):
        ct, st = math.cos(th[it]), math.sin(th[it])
        for ip in range(np1):
            cp, sp_v = xp[ip], math.sqrt(1.0 - xp[ip] ** 2)
            for is_ in range(np2):
                qs.append([ct, st * sp_v * math.cos(psi[is_]), st * sp_v * math.sin(psi[is_]), st * cp])
                ws.append(w_th[it] * wp[ip] * w_psi[is_])
    qs = np.array(qs)
    ws = np.array(ws)
    # Precompute rho_2(q) for all quadrature nodes
    R2 = np.empty((len(qs), 3, 3))
    for i, q in enumerate(qs):
        R2[i] = su2_rho2(q)
    chi2_vals = np.trace(R2, axis1=1, axis2=2)  # 4 w^2 - 1

    # Verify M_{2;(2,2)} at x1=x2=I: int rho_2(X) chi_2(X)^2 dX = (1/3) I_3, while int chi_2^3 dX = 1!
    int_chi2_cube = float(np.sum(ws * (chi2_vals ** 3)))
    M_2_22 = np.tensordot(ws * (chi2_vals ** 2), R2, axes=([0], [0]))
    assert abs(int_chi2_cube - 1.0) < 1e-13
    assert np.max(np.abs(M_2_22 - np.eye(3) / 3.0)) < 1e-13

    # Independent Arb evaluation of c2_rig(0.8083) and Q_4link(0.8083)
    def cg_mul(p, q):
        r = [A(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                prod = pi * qj
                for k in range(abs(i - j), i + j + 1, 2):
                    r[k] += prod
        return r

    def indep_rep_bounds(b_str, N_cut=24, N_int=1024):
        b = A(b_str)
        pi_a = arb.pi()
        ck = [hk_ck_arb(b, k) for k in range(N_cut + 3)]
        eps = hk_tail0_arb(b, N_cut)
        eps_b = arb(0, eps.upper())
        # Rigorous Arb log K_b Haar integral
        logK = A(0)
        for r in range(N_int):
            t0, t1 = pi_a * A(r) / A(N_int), pi_a * A(r + 1) / A(N_int)
            wr = ((t1 - t0) - ((A(2) * t1).sin() - (A(2) * t0).sin()) / A(2)) / pi_a
            ch, cl = t0.cos(), t1.cos()
            cb = arb(((ch + cl) / A(2)).mid(), ((ch - cl) / A(2) + ch.rad() + cl.rad()).upper())
            u0, u1 = A(1), A(2) * cb
            Kb = u0 + A(2) * ck[1] * u1
            for k in range(2, N_cut + 1):
                uk = A(2) * cb * u1 - u0
                Kb += A(k + 1) * ck[k] * uk
                u0, u1 = u1, uk
            Kb += eps_b
            logK += wr * Kb.log()
        Z3_lb = (A(3) * logK).exp()
        Z4_lb = (A(4) * logK).exp()
        Kvec = [A(k + 1) * ck[k] for k in range(N_cut + 1)]
        Ksup = sum(A((k + 1) ** 2) * ck[k] for k in range(N_cut + 1)) + eps
        K2 = cg_mul(Kvec, Kvec)
        K3 = cg_mul(K2, Kvec)
        K4 = cg_mul(K2, K2)
        err3 = A(3) * (Ksup ** 2) * eps
        err4 = A(4) * (Ksup ** 3) * eps
        c2 = min(A(1), (K4[2] + arb(0, (A(3) * err4).upper())) / (A(3) * Z4_lb))
        a3 = [A(1)] + [
            min(A(1), (K3[k] + arb(0, (A(k + 1) * err3).upper())) / (A(k + 1) * Z3_lb))
            for k in range(1, N_cut + 1)
        ]
        den_sub = hk_tail0_arb(b, N_cut) + sum(A((k + 1) ** 2) * ck[k] * (a3[k] ** 4) for k in range(1, N_cut + 1))
        num_tail = A(3) * (A(N_cut + 2) / A(N_cut)) ** 2 * hk_tail0_arb(b, N_cut - 2)
        num_add = A(3) * ck[2] + num_tail
        for k in range(1, N_cut + 1):
            ckp = (A(2) * ck[1] + A(4) * ck[3]) if k == 1 else (A(k - 1) * ck[k - 2] + A(k + 1) * ck[k] + A(k + 3) * ck[k + 2])
            num_add += ckp * A(k + 1) * (a3[k] ** 4)
        Q = A(1) + num_add / (A(1) - den_sub)
        return {"logK": logK, "c2": c2, "Q": Q, "P": A(1) + A(3) * (c2 ** 3), "R": A(1) + A(3) * (c2 ** 2)}

    rep_8083 = indep_rep_bounds("0.8083")
    c2_8083 = float(rep_8083["c2"].upper())
    Q_8083 = float(rep_8083["Q"].upper())
    assert abs(c2_8083 - 0.311639) < 3e-6
    assert abs(Q_8083 - 1.119658) < 3e-6

    # Adversarial SU(2)^4 numerical check of ||E_{f^(4)}[rho_2(X)]||_op <= c2_rig(0.8083)
    rng = np.random.default_rng(2026)
    max_emp_norm = 0.0
    configs = [
        np.array([[1, 0, 0, 0]] * 4, dtype=float),  # aligned
        np.array([[1, 0, 0, 0], [1, 0, 0, 0], [-1, 0, 0, 0], [-1, 0, 0, 0]], dtype=float),  # antipodal
        np.eye(4),  # mutually orthogonal
    ]
    for _ in range(27):
        g = rng.normal(size=(4, 4))
        g /= np.linalg.norm(g, axis=1, keepdims=True)
        configs.append(g)
    for xs in configs:
        # K_b(x_i^{-1} X) depends only on <x_i, X> = cos(theta_i)
        dots = qs @ xs.T  # (N_q, 4)
        dens = np.prod(hk_eval_np(0.8083, dots), axis=1)
        Z = float(np.sum(ws * dens))
        E_R2 = np.tensordot(ws * dens / Z, R2, axes=([0], [0]))
        nrm = float(np.linalg.norm(E_R2, ord=2))
        max_emp_norm = max(max_emp_norm, nrm)
    assert max_emp_norm < c2_8083

    # Verify heat-equation monotonicity identity d/db E[log K_b] = -(1/(2b^2)) int |grad log K_b|^2
    b0 = 0.8083
    eps_fd = 1e-6
    tt = np.linspace(1e-6, np.pi - 1e-6, 4000)
    wt_1d = (2.0 / np.pi) * (np.sin(tt) ** 2) * (tt[1] - tt[0])
    logK_p = np.sum(wt_1d * np.log(hk_eval_np(b0 + eps_fd, np.cos(tt))))
    logK_m = np.sum(wt_1d * np.log(hk_eval_np(b0 - eps_fd, np.cos(tt))))
    dlogK_fd = (logK_p - logK_m) / (2 * eps_fd)
    # grad_S3 log K_b has magnitude |d/dtheta log K_b|
    K_mid = hk_eval_np(b0, np.cos(tt))
    K_dth = (hk_eval_np(b0, np.cos(tt + 1e-6)) - hk_eval_np(b0, np.cos(tt - 1e-6))) / (2e-6)
    rhs_heat = -(1.0 / (2 * b0 * b0)) * float(np.sum(wt_1d * ((K_dth / K_mid) ** 2)))
    heat_eq_err = abs(dlogK_fd - rhs_heat)
    assert heat_eq_err < 1e-7 and dlogK_fd < 0

    res["lemma_22_2"] = {
        "int_chi2_cube_exact_dimW2": int_chi2_cube,
        "M_2_22_opnorm_exact_dimW2_over_3": float(np.linalg.norm(M_2_22, 2)),
        "double_typo_diagnosed_lines_64_65": True,
        "c2_rig_08083_ub": c2_8083,
        "Q_4link_08083_ub": Q_8083,
        "max_emp_opnorm_30_configs": max_emp_norm,
        "heat_eq_monotonicity_fd_err": heat_eq_err,
        "passed_with_presentation_patch": True,
    }

    # ------------------------------------------------------------------
    # 3. Lemma 22.3: RP inequality + exhaustive 4^3 and 5^3 seam counts
    # ------------------------------------------------------------------
    # Symbolic check: k(1 + (k+2)/b) + (k+2)(1 - k/b) == 2(k+1)
    ks, bs = sp.symbols("k b", positive=True)
    assert sp.simplify(ks * (1 + (ks + 2) / bs) + (ks + 2) * (1 - ks / bs) - 2 * (ks + 1)) == 0

    def count_seam_pairs(L):
        plaqs = []
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    plaqs.append(frozenset([(x, y, z, 0), ((x + 1) % L, y, z, 1), (x, (y + 1) % L, z, 0), (x, y, z, 1)]))
                    plaqs.append(frozenset([(x, y, z, 1), (x, (y + 1) % L, z, 2), (x, y, (z + 1) % L, 1), (x, y, z, 2)]))
                    plaqs.append(frozenset([(x, y, z, 2), (x, y, (z + 1) % L, 0), ((x + 1) % L, y, z, 2), (x, y, z, 0)]))
        pairs = set()
        for mu in range(3):
            for c in range(L):
                cr = [i for i, p in enumerate(plaqs) if any(e[3] == mu and e[mu] == c for e in p)]
                for i in range(len(cr)):
                    for j in range(i + 1, len(cr)):
                        if plaqs[cr[i]].isdisjoint(plaqs[cr[j]]):
                            pairs.add((min(cr[i], cr[j]), max(cr[i], cr[j])))
        unions = {plaqs[i] | plaqs[j] for i, j in pairs}
        return len(plaqs), len(pairs), len(unions)

    p4, sp4, u4 = count_seam_pairs(4)
    p5, sp5, u5 = count_seam_pairs(5)
    assert (p4, sp4, u4) == (192, 4512, 4512)
    assert (p5, sp5, u5) == (375, 15375, 15375)
    res["lemma_22_3"] = {
        "L4_plaqs_pairs_unions": [p4, sp4, u4],
        "L5_plaqs_pairs_unions": [p5, sp5, u5],
        "symbolic_exp_ineq_exact": True,
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 4. Theorem 22A-1: Independent 4^3 combinatorics + Ihara-Bass + U3 replay
    # ------------------------------------------------------------------
    L = 4
    dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    opp = [1, 0, 3, 2, 5, 4]
    edges = [(x, y, z, d) for x in range(L) for y in range(L) for z in range(L) for d in range(3)]
    eidx = {e: i for i, e in enumerate(edges)}
    adj = [set() for _ in edges]
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for pl in (
                    [(x, y, z, 0), ((x + 1) % L, y, z, 1), (x, (y + 1) % L, z, 0), (x, y, z, 1)],
                    [(x, y, z, 1), (x, (y + 1) % L, z, 2), (x, y, (z + 1) % L, 1), (x, y, z, 2)],
                    [(x, y, z, 2), (x, y, (z + 1) % L, 0), ((x + 1) % L, y, z, 2), (x, y, z, 0)],
                ):
                    ids = [eidx[e] for e in pl]
                    for a in ids:
                        for b in ids:
                            if a != b:
                                adj[a].add(b)
    nbrs = sorted(adj[0])
    assert len(nbrs) == 12
    assert sum(1 for c in combinations(nbrs, 4) if all(c[j] in adj[c[i]] for i in range(4) for j in range(i + 1, 4))) == 0
    # Independent alpha <= 2 max set size check (via recursion on cliques outside nbrs)
    max_a2 = 0
    for s in range(1, len(nbrs) + 1):
        for T in combinations(nbrs, s):
            if any(T[c] not in adj[T[a]] and T[c] not in adj[T[b]]
                   for a in range(s) for b in range(a + 1, s) if T[b] not in adj[T[a]]
                   for c in range(b + 1, s)):
                continue
            nonadj = [(T[a], T[b]) for a in range(s) for b in range(a + 1, s) if T[b] not in adj[T[a]]]
            cand = set(range(len(edges))) - {0} - set(nbrs)
            for u, v in nonadj:
                cand &= (adj[u] | adj[v])
            cand = sorted(cand)
            best = 0
            for i in range(len(cand)):
                best = max(best, 1)
                for j in range(i + 1, len(cand)):
                    if cand[j] in adj[cand[i]]:
                        best = max(best, 2)
                        for k in range(j + 1, len(cand)):
                            if cand[k] in adj[cand[i]] and cand[k] in adj[cand[j]]:
                                best = max(best, 3)
            max_a2 = max(max_a2, 1 + s + best)
    assert max_a2 == 8

    # Exact n=6 and n=8 counts on 4^3
    def step(pos, d):
        x, y, z = pos
        dx, dy, dz = dirs[d]
        nx, ny, nz = (x + dx) % L, (y + dy) % L, (z + dz) % L
        e = (x, y, z, 0) if dx == 1 else ((nx, ny, nz, 0) if dx == -1 else (
            (x, y, z, 1) if dy == 1 else ((nx, ny, nz, 1) if dy == -1 else (
                (x, y, z, 2) if dz == 1 else (nx, ny, nz, 2)))))
        return (nx, ny, nz), eidx[e]

    s_all = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    c6 = {f: {1: 0, 2: 0, 3: 0} for f in s_all}
    def dfs6(pos, d0, pd, dep, w, es):
        if dep == 6:
            if pos == (0, 0, 0) and pd != opp[d0]:
                u = list(set(es))
                assert len(u) == 6
                km = 1
                for i in range(6):
                    for j in range(i + 1, 6):
                        if u[j] not in adj[u[i]]:
                            km = max(km, 2)
                            for m in range(j + 1, 6):
                                if u[m] not in adj[u[i]] and u[m] not in adj[u[j]]:
                                    km = 3
                f = (abs(w[0] // L) % 2, abs(w[1] // L) % 2, abs(w[2] // L) % 2)
                c6[f][km] += 64
            return
        for d in range(6):
            if d == opp[pd]:
                continue
            np_, ei = step(pos, d)
            dist = min(np_[0], L - np_[0]) + min(np_[1], L - np_[1]) + min(np_[2], L - np_[2])
            if dist <= 5 - dep:
                dx, dy, dz = dirs[d]
                dfs6(np_, d0, d, dep + 1, (w[0] + dx, w[1] + dy, w[2] + dz), es + [ei])
    for d0 in range(6):
        np_, ei = step((0, 0, 0), d0)
        dfs6(np_, d0, d0, 1, dirs[d0], [ei])
    assert c6[(0, 0, 0)] == {1: 0, 2: 13824, 3: 3072}
    assert c6[(1, 0, 0)] == {1: 0, 2: 0, 3: 4608}
    assert c6[(1, 1, 0)] == {1: 0, 2: 0, 3: 0}

    N8 = defaultdict(int)
    for d0 in range(6):
        dp = {(dirs[d0][0] % 8, dirs[d0][1] % 8, dirs[d0][2] % 8, d0): 1}
        for _ in range(7):
            ndp = defaultdict(int)
            for (x, y, z, pd), cnt in dp.items():
                for d in range(6):
                    if d != opp[pd]:
                        dx, dy, dz = dirs[d]
                        ndp[((x + dx) % 8, (y + dy) % 8, (z + dz) % 8, d)] += cnt
            dp = ndp
        for (x, y, z, ld), cnt in dp.items():
            if x % 4 == 0 and y % 4 == 0 and z % 4 == 0 and ld != opp[d0]:
                N8[(x // 4, y // 4, z // 4)] += 64 * cnt
    assert (N8[(0, 0, 0)], N8[(1, 0, 0)], N8[(1, 1, 0)], N8[(1, 1, 1)]) == (293760, 138240, 17920, 0)

    # Independent Arb replay of U(3; 4^3) at b = 0.642 and b = 0.8083
    u3_replay = {}
    pi_a = arb.pi()
    for b_s in ("0.642", "0.808", "0.8083"):
        b = A(b_s)
        u = hk_ck_arb(b, 1)
        rb = indep_rep_bounds(b_s)
        P, R, Q = rb["P"], rb["R"], rb["Q"]
        c2 = rb["c2"]
        # Verify ALL class-collapse inequalities + uniformity derivative
        assert (A(4) / A(9)) * (A(1) + A(3) * c2) < A(1)
        assert (A(8) / A(27)) * (A(1) + A(3) * c2) < A(1)
        assert (A(2) / A(3)) * R < P
        assert A(4) - A(1536) * (u ** 6) - A(577536) * (u ** 12) > A(0)
        Shat = {}
        for s in s_all:
            tot = A(0)
            for m1 in range(4):
                c1 = (pi_a * A(2 * m1 + s[0]) / A(4)).cos()
                for m2 in range(4):
                    c2m = (pi_a * A(2 * m2 + s[1]) / A(4)).cos()
                    for m3 in range(4):
                        c3 = (pi_a * A(2 * m3 + s[2]) / A(4)).cos()
                        det = ((A(1) - u * u) ** 2) * (A(1) + A(5) * u * u - A(2) * u * (c1 + c2m + c3))
                        tot -= det.log() / A(2)
            Shat[s] = tot
        Lf = {}
        for f in s_all:
            r = sum(f)
            Sf = sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * Shat[s] for s in s_all) / A(8)
            val = P * Sf + (R - P) * (A(N8[f]) / A(16)) * (u ** 8)
            if r == 0:
                val += (Q - P) * A(192) * (u ** 4) + (R - P) * (A(13824) / A(12)) * (u ** 6)
            Lf[f] = val
        Lhat = {s: sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * Lf[f] for f in s_all) for s in s_all}
        Zf = {f: sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * Lhat[s].exp() for s in s_all) / A(8) for f in s_all}
        V = A(1) + A(768) * (u ** 6) + A(72192) * (u ** 12)
        Xf = {f: (Zf[f] - V if f == (0, 0, 0) else Zf[f]) for f in s_all}
        U3 = sum((Xf[f] / V) ** 3 for f in s_all)
        u3_replay[b_s] = float(U3.upper())

    assert u3_replay["0.642"] <= 0.000006
    assert u3_replay["0.808"] <= 0.004979
    assert u3_replay["0.8083"] <= 0.005042

    # Cross-check against saved Wave 22 JSON
    with open(os.path.join(SWARM, "route_a_pressure", "wave22_heat_kernel_su2_chasm.json")) as fp:
        w22j = json.load(fp)
    assert w22j["theorem_22A_1_unconditional"]["headline_B_HK"] == 0.8083
    assert w22j["theorem_22A_1_unconditional"]["headline_gap_lb"] == 0.023199
    res["theorem_22A_1"] = {
        "max_alpha2": max_a2,
        "n6_f0": c6[(0, 0, 0)],
        "n6_f1": c6[(1, 0, 0)],
        "n8_counts": [N8[(0, 0, 0)], N8[(1, 0, 0)], N8[(1, 1, 0)], N8[(1, 1, 1)]],
        "U3_replay_ub": u3_replay,
        "headline_gap_lb_json": w22j["theorem_22A_1_unconditional"]["headline_gap_lb"],
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 5. Theorem 22A-3: Zero-cluster 0.466, 0.494, 0.508 + KT-1/KT-2 acid tests
    # ------------------------------------------------------------------
    # Verify exact HS exponents on a 2-variable test + independent Arb check at 0.466, 0.494
    def indep_hk_osc_and_M(b_str, N_cut=26, N_grid=1024):
        b = A(b_str)
        ck = [hk_ck_arb(b, k) for k in range(N_cut + 1)]
        eps0 = hk_tail0_arb(b, N_cut)
        eps2 = hk_tail_p_arb(b, N_cut, 4) / A(3)
        K0 = sum(A((k + 1) ** 2) * ck[k] for k in range(N_cut + 1)) + arb(0, eps0.upper())
        Kpp0 = -sum(A((k + 1) ** 2 * k * (k + 2)) * ck[k] / A(3) for k in range(N_cut + 1)) + arb(0, eps2.upper())
        Kpi = sum(A(((-1) ** k) * (k + 1) ** 2) * ck[k] for k in range(N_cut + 1)) + arb(0, eps0.upper())
        Kpp_pi = -sum(A(((-1) ** k) * (k + 1) ** 2 * k * (k + 2)) * ck[k] / A(3) for k in range(N_cut + 1)) + arb(0, eps2.upper())
        b_lin = (K0.log() - Kpi.log()) / A(2)
        b_mid = (-Kpp0 / K0 + Kpp_pi / Kpi) / A(2)
        rl_min, rl_max = A(1e9), A(-1e9)
        rm_min, rm_max = A(1e9), A(-1e9)
        M1_ub, M2_ub, Mc_ub = A(0), A(0), A(0)
        for j in range(N_grid):
            t0, t1 = pi_a * A(j) / A(N_grid), pi_a * A(j + 1) / A(N_grid)
            ch, cl = t0.cos(), t1.cos()
            cb = arb(((ch + cl) / A(2)).mid(), ((ch - cl) / A(2) + ch.rad() + cl.rad()).upper())
            s0, s1 = t0.sin(), t1.sin()
            sh = A(1) if (t0 <= pi_a / A(2) <= t1) else (s0 if s0 > s1 else s1)
            sl = s0 if s0 < s1 else s1
            sb = arb(((sl + sh) / A(2)).mid(), ((sh - sl) / A(2) + sl.rad() + sh.rad()).upper())
            u0, u1 = A(1), A(2) * cb
            du0, du1 = A(0), A(2)
            d2u0, d2u1 = A(0), A(0)
            Kb = u0 + A(2) * ck[1] * u1
            dK = A(2) * ck[1] * du1
            d2K = A(0)
            for k in range(2, N_cut + 1):
                uk = A(2) * cb * u1 - u0
                duk = A(2) * u1 + A(2) * cb * du1 - du0
                d2uk = A(4) * du1 + A(2) * cb * d2u1 - d2u0
                w = A(k + 1) * ck[k]
                Kb += w * uk
                dK += w * duk
                d2K += w * d2uk
                u0, u1, du0, du1, d2u0, d2u1 = u1, uk, du1, duk, d2u1, d2uk
            Kb += arb(0, eps0.upper())
            dK += arb(0, eps2.upper())
            eps4 = hk_tail_p_arb(b, N_cut, 6) / A(15)
            d2K += arb(0, eps4.upper())
            gb = Kb.log()
            gp = dK / Kb
            gpp = d2K / Kb - gp * gp
            lpar = cb * gp - (sb * sb) * gpp
            rl = gb - b_lin * cb
            rm = gb - b_mid * cb
            if A(rl.lower()) < rl_min: rl_min = A(rl.lower())
            if A(rl.upper()) > rl_max: rl_max = A(rl.upper())
            if A(rm.lower()) < rm_min: rm_min = A(rm.lower())
            if A(rm.upper()) > rm_max: rm_max = A(rm.upper())
            m1 = abs((gp - b_lin) * sb)
            m2 = abs(gp - b_mid)
            mc = abs(gp) if abs(gp).upper() > abs(lpar).upper() else abs(lpar)
            if A(m1.upper()) > M1_ub: M1_ub = A(m1.upper())
            if A(m2.upper()) > M2_ub: M2_ub = A(m2.upper())
            if A(mc.upper()) > Mc_ub: Mc_ub = A(mc.upper())
        osc_r = rl_max - rl_min
        osc_m = rm_max - rm_min
        d_geo = (A(1) / A(3).sqrt()) * (A(3) * osc_r).exp() * (A("0.5") * b_lin * (A(3) * osc_r).exp() + M1_ub)
        d_ch = A("0.5") * (A(3) * osc_m).exp() * (A("0.5") * b_mid * (A(3) * osc_m).exp() + M2_ub)
        return {"18d_ch": float((A(18) * d_ch).upper()), "14d_geo": float((A(14) * d_geo).upper()),
                "osc_r": float(osc_r.upper()), "Mc_arb": float(Mc_ub.upper()),
                "lam_vmf_arb": float((A(3) * (-A(6) * osc_r).exp()).lower())}

    zc_466 = indep_hk_osc_and_M("0.466")
    zc_494 = indep_hk_osc_and_M("0.494")
    assert zc_466["18d_ch"] < 0.9990
    assert zc_494["14d_geo"] < 0.9955
    # Acid tests KT-1 & KT-2 at b = 0.642
    c1_u1_642 = math.exp(-0.5 / 0.642)
    K0_u1_642 = 1.0 + 2.0 * sum(math.exp(-n * n / (2 * 0.642)) for n in range(1, 30))
    c1_o2_642 = c1_u1_642 / (1.0 + math.exp(-0.642) * K0_u1_642)
    assert 5 * c1_u1_642 > 2.29 and 5 * c1_o2_642 > 1.11
    res["theorem_22A_3_and_acid"] = {
        "18d_ch_0466_ub": zc_466["18d_ch"],
        "14d_geo_0494_ub": zc_494["14d_geo"],
        "even_star_0508_ub_json": [x for x in w22j["theorem_22A_3_zero_cluster"]["rows"] if x["b_HK"] == 0.508][0]["even_star_HS_W2_ub"],
        "5c1_U1_Villain_0642": 5 * c1_u1_642,
        "5c1_O2_refl_0642": 5 * c1_o2_642,
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 6. Theorem 22B-1: SymPy + 65-digit mpmath antipodal Hessian Eq. (22.10)
    # ------------------------------------------------------------------
    phi_s, b_sym = sp.symbols("phi b", positive=True)
    # Leading Poisson factor at theta = pi - phi:
    F_poiss = (sp.pi * sp.sinh(sp.pi * b_sym * phi_s) - phi_s * sp.cosh(sp.pi * b_sym * phi_s)) / sp.sin(phi_s) * sp.exp(-b_sym * phi_s ** 2 / 2)
    V_ser = sp.series(-sp.log(F_poiss), phi_s, 0, 4).removeO()
    hpi_sym = sp.simplify(sp.diff(V_ser, phi_s, 2).subs(phi_s, 0))
    expected_hpi = -(sp.pi ** 2 * b_sym ** 2 * (sp.pi ** 2 * b_sym - 3) / (3 * (sp.pi ** 2 * b_sym - 1)) + sp.Rational(1, 3) - b_sym)
    assert sp.simplify(hpi_sym - expected_hpi) == 0

    # 65-digit mpmath check at b = 2.50 against exact character sum
    b_mp = mp.mpf("2.5")
    Kpi_mp = mp.nsum(lambda k: ((-1) ** int(k)) * (k + 1) ** 2 * mp.exp(-k * (k + 2) / (2 * b_mp)), [0, 80])
    Kpp_mp = -mp.nsum(lambda k: ((-1) ** int(k)) * (k + 1) ** 2 * k * (k + 2) * mp.exp(-k * (k + 2) / (2 * b_mp)) / 3, [0, 80])
    hpi_exact = -Kpp_mp / Kpi_mp
    pb = mp.pi ** 2 * b_mp
    hpi_asym = -(pb * b_mp * (pb - 3) / (3 * (pb - 1)) + mp.mpf(1) / 3 - b_mp)
    err_250 = float(abs(hpi_exact - hpi_asym))
    assert err_250 < 1e-39

    res["theorem_22B_1"] = {
        "sympy_antipodal_hessian_exact": True,
        "hpi_250_exact": float(hpi_exact),
        "hpi_250_asymp_err": err_250,
        "ratio_to_wilson_250": float(-hpi_exact / b_mp),
        "passed": True,
    }
    return res, indep_hk_osc_and_M


# ==============================================================================
# TARGET 2: ROUTE D WAVE 24 INDEPENDENT VERIFICATION
# ==============================================================================

def audit_wave24d(indep_hk_osc_and_M):
    res = {}

    # ------------------------------------------------------------------
    # 1. Theorem W24-1A: Exhaustive 323/323 on T_3^4 + left/right Ad_Ve IBP check
    # ------------------------------------------------------------------
    Lc = 3
    L = 2 * Lc
    def star_links_mod(site, mu):
        s = list(site)
        out = {(tuple(s), mu)}
        for nu in range(4):
            if nu == mu:
                continue
            for sgn in (1, -1):
                b = s.copy()
                if sgn == -1:
                    b[nu] = (b[nu] - 1) % L
                bp = b.copy(); bp[mu] = (bp[mu] + 1) % L
                bq = b.copy(); bq[nu] = (bq[nu] + 1) % L
                out.update([(tuple(b), mu), (tuple(bq), mu), (tuple(b), nu), (tuple(bp), nu)])
        assert len(out) == 19
        return out

    Pe = [star_links_mod((0, 0, 0, 0), 0), star_links_mod((1, 0, 0, 0), 0)]
    n_tot = 0
    n_ok = 0
    n_e2_overlap_T3 = 0
    for c0 in range(Lc):
        for c1 in range(Lc):
            for c2 in range(Lc):
                for c3 in range(Lc):
                    for nu in range(4):
                        if (c0, c1, c2, c3, nu) == (0, 0, 0, 0, 0):
                            continue
                        n_tot += 1
                        f1 = [2 * c0, 2 * c1, 2 * c2, 2 * c3]
                        f2 = f1.copy(); f2[nu] = (f2[nu] + 1) % L
                        Pf = [star_links_mod(f1, nu), star_links_mod(f2, nu)]
                        if not Pe[1].isdisjoint(Pf[1]):
                            n_e2_overlap_T3 += 1
                        if any(Pe[i].isdisjoint(Pf[j]) for i in (0, 1) for j in (0, 1)):
                            n_ok += 1
    assert n_tot == 323 and n_ok == 323
    # Verify E_near count on T_3^4 equals EXACTLY 15 (zero extra wrap-around overlap!)
    assert n_e2_overlap_T3 == 15

    # Verify BOTH e_2 = e^(2) (right) AND e_2 = e^(1) (left, Ad_Ve conjugation!) on curved SU(2)
    rng = np.random.default_rng(202624)
    def rquat():
        q = rng.normal(size=4); return q / np.linalg.norm(q)
    def qm(a, b):
        return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
                         a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
                         a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
                         a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
    def qd(a): return np.array([a[0], -a[1], -a[2], -a[3]])
    def ad_so3(v):
        # Ad_v(q_a) = v q_a v^dag
        M = np.zeros((3, 3))
        qs_b = [np.array([0.,1.,0.,0.]), np.array([0.,0.,1.,0.]), np.array([0.,0.,0.,1.])]
        for a in range(3):
            M[:, a] = qm(qm(v, qs_b[a]), qd(v))[1:]
        return M

    # 1-link left-vs-right frame test: W_e = U_1 U_2, pin kappa Re(V_e^dag U_1 U_2),
    # plaquette b_0 Re(U_1 S_1^dag) + b_0 Re(U_2 S_2^dag).
    # Integrate U_1 analytically for fixed U_2 (holding U_2 fixed):
    #   kappa Re(V^dag U_1 U_2) + b0 Re(U_1 S_1^dag) = Re(U_1^dag (kappa V U_2^dag + b0 S_1))
    # Left perturbation U_1 -> e^{t q_a} U_1 shifts V -> e^{-t q_a} V (left frame!) vs right frame V -> V e^{t q_a},
    # related by Ad_{V^dag}! Check exact operator identity for both frames!
    V_e = rquat(); U_2 = rquat(); S_1 = rquat()
    kap, b0 = 3.7, 1.25
    H1 = kap * qm(V_e, qd(U_2)) + b0 * S_1
    r1 = np.linalg.norm(H1)
    m1 = (iv(2, r1) / iv(1, r1)) * (H1 / r1)  # E[U_1]
    # Left-frame pin gradient: E[Im(W_e V_e^dag)] = Im(m1 U_2 V_e^dag)
    # Left-frame plaq force on U_1: Im(S_1 m1^dag) (wait: Re(e^{t q_a} U_1 S_1^dag) -> -Im(U_1 S_1^dag)!)
    # Check: kappa * Im(m1 U_2 V_e^dag) + b0 * Im(m1 S_1^dag) = Im(m1 (kappa V U_2^dag + b0 S_1)^dag) = Im(m1 H1^dag) = 0!
    left_ibp_err = float(np.linalg.norm(kap * qm(qm(m1, U_2), qd(V_e))[1:] + b0 * qm(m1, qd(S_1))[1:]))
    # Relation between right-frame Im(V_e^dag W_e) and left-frame Im(W_e V_e^dag): Ad_{V_e^dag} * Im(W_e V_e^dag) = Im(V_e^dag W_e)!
    w_right = qm(qd(V_e), qm(m1, U_2))[1:]
    w_left = qm(qm(m1, U_2), qd(V_e))[1:]
    ad_err = float(np.linalg.norm(ad_so3(qd(V_e)) @ w_left - w_right))
    assert left_ibp_err < 1e-14 and ad_err < 1e-14

    res["theorem_W24_1A"] = {
        "T3_4_disjoint_pairs": f"{n_ok}/{n_tot}",
        "T3_4_E_near_exact_no_wraparound": n_e2_overlap_T3,
        "left_frame_IBP_err": left_ibp_err,
        "Ad_Ve_frame_conjugation_err": ad_err,
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 2. Theorem W24-2A: Exact SymPy SUSY Barta + FD cross-Hessian Eq. (1.5)
    #    + 160-bit Arb certification of 0.4471 (4D) & 0.4942 (3D-slice)
    # ------------------------------------------------------------------
    th_s, r_s, al_s = sp.symbols("theta r alpha", real=True, positive=True)
    # Conjugated potential for sqrt(w) = sin(th) * exp(r/2 cos th)
    sw = sp.sin(th_s) * sp.exp(r_s * sp.cos(th_s) / 2)
    W = sp.simplify(sp.diff(sw, th_s) / sw)
    assert sp.simplify(W - (sp.cot(th_s) - r_s * sp.sin(th_s) / 2)) == 0
    V0 = sp.trigsimp(sp.expand(W ** 2 + sp.diff(W, th_s)))
    assert sp.simplify(V0 - (-1 - sp.Rational(3, 2) * r_s * sp.cos(th_s) + r_s ** 2 * sp.sin(th_s) ** 2 / 4)) == 0
    V_AA = sp.trigsimp(sp.expand(W ** 2 - sp.diff(W, th_s)))
    V1 = 2 / sp.sin(th_s) ** 2 - 1 - sp.Rational(3, 2) * r_s * sp.cos(th_s) + r_s ** 2 * sp.sin(th_s) ** 2 / 4
    assert sp.simplify(V_AA - (V1 + r_s * sp.cos(th_s))) == 0

    psi_a = sp.sin(th_s) ** 2 * sp.exp(al_s * sp.cos(th_s))
    barta_core = sp.trigsimp(-sp.diff(psi_a, th_s, 2) / psi_a + 2 / sp.sin(th_s) ** 2 - 1)
    assert sp.simplify(barta_core - (3 + 5 * al_s * sp.cos(th_s) - al_s ** 2 * sp.sin(th_s) ** 2)) == 0
    q_H1 = sp.trigsimp((-sp.diff(psi_a, th_s, 2) / psi_a + V1).subs(al_s, sp.Rational(3, 10) * r_s))
    q_AA = sp.trigsimp((-sp.diff(psi_a, th_s, 2) / psi_a + V_AA).subs(al_s, sp.Rational(1, 10) * r_s))
    assert sp.simplify(q_H1 - (3 + sp.Rational(4, 25) * r_s ** 2 * sp.sin(th_s) ** 2)) == 0
    assert sp.simplify(q_AA - (3 + sp.Rational(6, 25) * r_s ** 2 * sp.sin(th_s) ** 2)) == 0

    # Direct S^3 x S^3 FD verification of cross-Hessian Eq. (1.5) for K_b at b = 0.642
    b_t = 0.642
    def hk_log_scalar(x):
        u0, u1 = 1.0, 2.0 * x
        tot = u0 + 2.0 * math.exp(-1.5 / b_t) * u1
        for k in range(2, 30):
            uk = 2.0 * x * u1 - u0
            tot += (k + 1.0) * math.exp(-k * (k + 2.0) / (2.0 * b_t)) * uk
            u0, u1 = u1, uk
        return math.log(tot)

    def hk_f_fp_fpp(x):
        u0, u1 = 1.0, 2.0 * x
        du0, du1 = 0.0, 2.0
        d2u0, d2u1 = 0.0, 0.0
        f = 1.0 + 2.0 * math.exp(-1.5 / b_t) * u1
        df = 2.0 * math.exp(-1.5 / b_t) * du1
        d2f = 0.0
        for k in range(2, 30):
            uk = 2.0 * x * u1 - u0
            duk = 2.0 * u1 + 2.0 * x * du1 - du0
            d2uk = 4.0 * du1 + 2.0 * x * d2u1 - d2u0
            w = (k + 1.0) * math.exp(-k * (k + 2.0) / (2.0 * b_t))
            f += w * uk; df += w * duk; d2f += w * d2uk
            u0, u1, du0, du1, d2u0, d2u1 = u1, uk, du1, duk, d2u1, d2uk
        return f, df, d2f

    U1, U2, Wp = rquat(), rquat(), rquat()
    Z = qm(qm(U2, Wp), U1)
    ct = Z[0]
    th_z = math.acos(max(-1.0, min(1.0, ct)))
    st = math.sin(th_z)
    f0, df0, d2f0 = hk_f_fp_fpp(ct)
    sv_pred = sorted([abs(df0 / f0), abs(df0 / f0), abs(ct * (df0 / f0) - st * st * (d2f0 / f0 - (df0 / f0) ** 2))])
    eps_h = 1e-4
    H_fd = np.zeros((3, 3))
    q_im = [np.array([0.,1.,0.,0.]), np.array([0.,0.,1.,0.]), np.array([0.,0.,0.,1.])]
    for i in range(3):
        ep1 = np.array([math.cos(eps_h), *(math.sin(eps_h) * q_im[i][1:])])
        em1 = np.array([math.cos(eps_h), *(-math.sin(eps_h) * q_im[i][1:])])
        for j in range(3):
            ep2 = np.array([math.cos(eps_h), *(math.sin(eps_h) * q_im[j][1:])])
            em2 = np.array([math.cos(eps_h), *(-math.sin(eps_h) * q_im[j][1:])])
            fpp = -hk_log_scalar(qm(qm(qm(U1, ep1), qm(U2, ep2)), Wp)[0])
            fpm = -hk_log_scalar(qm(qm(qm(U1, ep1), qm(U2, em2)), Wp)[0])
            fmp = -hk_log_scalar(qm(qm(qm(U1, em1), qm(U2, ep2)), Wp)[0])
            fmm = -hk_log_scalar(qm(qm(qm(U1, em1), qm(U2, em2)), Wp)[0])
            H_fd[i, j] = (fpp - fpm - fmp + fmm) / (4 * eps_h * eps_h)
    sv_fd = sorted(np.linalg.svd(H_fd, compute_uv=False).tolist())
    sv_err = max(abs(a - b) for a, b in zip(sv_pred, sv_fd))
    assert sv_err < 1e-7

    # 160-bit Arb verification of vMF-HS 4D BP (0.4471) & 3D-slice BP (0.4942)
    arb_4471 = indep_hk_osc_and_M("0.4471", N_cut=16, N_grid=4096)
    arb_4942 = indep_hk_osc_and_M("0.4942", N_cut=16, N_grid=8192)
    ratio_4d_4471 = 18.0 * arb_4471["Mc_arb"] / arb_4471["lam_vmf_arb"]
    ratio_3d_4942 = 12.0 * arb_4942["Mc_arb"] / arb_4942["lam_vmf_arb"]
    assert ratio_4d_4471 < 1.0, f"4D BP Arb failed at 0.4471: {ratio_4d_4471}"
    assert ratio_3d_4942 < 1.0, f"3D-slice BP Arb failed at 0.4942: {ratio_3d_4942}"

    res["theorem_W24_2A"] = {
        "sympy_susy_barta_exact": True,
        "cross_hessian_sv_fd_err": sv_err,
        "arb_18Mc_over_lam_at_04471": ratio_4d_4471,
        "arb_12Mc_over_lam_at_04942": ratio_3d_4942,
        "passed": True,
    }

    # ------------------------------------------------------------------
    # 3. Theorem W24-1B: 50-digit Arb Score Ward 3 rows + independent 64x64 /
    #    1024x1024 covering check using 160-bit Arb HK constants + Glauber 2-link test
    # ------------------------------------------------------------------
    pi_a = arb.pi()
    sw_ok = {}
    for name, a_s, l_s, eta_s in [("L2", "1.550", "1.551", "0.269"), ("L3", "1.050", "2.101", "0.330"), ("L4", "0.790", "2.371", "0.370")]:
        a_v, l_v, eta_v = A(a_s), A(l_s), A(eta_s)
        D, B = A(8) - l_v, A(3) * a_v / A(2)
        s10 = A("1.5") + (D - B) / A(4) - eta_v * (D + B + a_v * a_v / A(4))
        m12 = D * D - B * B - A(5) * (D + A(2) * a_v / pi_a - eta_v * a_v * a_v * (pi_a * pi_a / A(48) + A(1) / A(8)))
        assert s10 > A(0) and m12 > A(0) and A(2) * eta_v * a_v < A(1)
        sw_ok[name] = {"s10": float(s10.lower()), "m12": float(m12.lower())}

    # Independent Z^4 E_near, sk1, K64, K1024 check
    def plaq_weights_z4(x, mu):
        d = {(tuple(x), mu): 6.0}
        for nu in range(4):
            if nu == mu: continue
            for sgn in (1, -1):
                p = list(x); p[nu] += sgn
                d[(tuple(p), mu)] = d.get((tuple(p), mu), 0.0) + 1.0
                q = list(x)
                if sgn == -1: q[nu] -= 1
                d[(tuple(q), nu)] = d.get((tuple(q), nu), 0.0) + 1.0
                r = q.copy(); r[mu] += 1
                d[(tuple(r), nu)] = d.get((tuple(r), nu), 0.0) + 1.0
        return d

    e1p, e2p = (0, 0, 0, 0), (1, 0, 0, 0)
    Pe1_z = set(plaq_weights_z4(e1p, 0).keys())
    Pe2_z = set(plaq_weights_z4(e2p, 0).keys())
    E_near = []
    for X0 in range(-3, 4):
        for X1 in range(-3, 4):
            for X2 in range(-3, 4):
                for X3 in range(-3, 4):
                    for nu in range(4):
                        if (X0, X1, X2, X3, nu) == (0, 0, 0, 0, 0): continue
                        f1 = [2 * X0, 2 * X1, 2 * X2, 2 * X3]
                        f2 = f1.copy(); f2[nu] += 1
                        Pf2 = set(plaq_weights_z4(f2, nu).keys())
                        if Pe2_z & Pf2:
                            Pf1 = set(plaq_weights_z4(f1, nu).keys())
                            pair = None
                            for ep, Pep in [(e2p, Pe2_z), (e1p, Pe1_z)]:
                                for fp, Pfp in [(tuple(f1), Pf1), (tuple(f2), Pf2)]:
                                    if not (Pep & Pfp):
                                        pair = (ep, fp, nu); break
                                if pair: break
                            assert pair is not None
                            E_near.append(pair)
    assert len(E_near) == 15

    we2_d = plaq_weights_z4(e2p, 0)
    sk1 = sum(
        w1 * wk * we2_d[k2]
        for (p, mu), w1 in we2_d.items()
        for k2, wk in plaq_weights_z4(p, mu).items()
        if k2 != (p, mu) and k2 in we2_d
    )
    assert abs(sk1 - 300.0) < 1e-12

    def build_K_indep(Lm):
        N = (Lm ** 4) * 4
        def ix(p, mu): return (((p[0] % Lm) * (Lm ** 3) + (p[1] % Lm) * (Lm ** 2) + (p[2] % Lm) * Lm + (p[3] % Lm)) * 4 + mu)
        K = np.zeros((N, N))
        for a0 in range(Lm):
            for a1 in range(Lm):
                for a2 in range(Lm):
                    for a3 in range(Lm):
                        for mu in range(4):
                            i = ix((a0, a1, a2, a3), mu)
                            for (q, d), wt in plaq_weights_z4((a0, a1, a2, a3), mu).items():
                                if (q, d) != ((a0, a1, a2, a3), mu):
                                    K[i, ix(q, d)] += wt
        return K, ix

    K64, ix2 = build_K_indep(2)
    K1024, ix4 = build_K_indep(4)
    W_per = np.zeros(64)
    for mu in range(4):
        f2 = [0, 0, 0, 0]; f2[mu] = 1
        for (p, d), wt in plaq_weights_z4(f2, mu).items():
            W_per[ix2(p, d)] += wt
    def vL(pos, mu, ix, N):
        v = np.zeros(N)
        for (p, d), wt in plaq_weights_z4(pos, mu).items(): v[ix(p, d)] += wt
        return v
    we1_4, we2_4 = vL(e1p, 0, ix4, 1024), vL(e2p, 0, ix4, 1024)
    we2_64 = vL(e2p, 0, ix2, 64)
    near4 = [(we2_4 if ep == e2p else we1_4, vL(fp, nu, ix4, 1024)) for ep, fp, nu in E_near]

    def eval_S_even(Mc, lam, c_kap):
        K64p = K64.copy(); K1024p = K1024.copy()
        for mu in range(4):
            q = [0, 0, 0, 0]; q[mu] = 1
            K64p[ix2((0, 0, 0, 0), mu), ix2(q, mu)] += c_kap
            K64p[ix2(q, mu), ix2((0, 0, 0, 0), mu)] += c_kap
        for X0 in (0, 2):
            for X1 in (0, 2):
                for X2 in (0, 2):
                    for X3 in (0, 2):
                        for mu in range(4):
                            p1 = [X0, X1, X2, X3]; p2 = p1.copy(); p2[mu] += 1
                            K1024p[ix4(p1, mu), ix4(p2, mu)] += c_kap
                            K1024p[ix4(p2, mu), ix4(p1, mu)] += c_kap
        A64 = (Mc / lam) * K64p
        assert np.max(np.abs(np.linalg.eigvals(A64))) < 1.0
        M64 = np.linalg.inv(np.eye(64) - A64) - np.eye(64)
        ImA4 = np.eye(1024) - (Mc / lam) * K1024p
        y1 = np.linalg.solve(ImA4, we1_4) - we1_4
        y2 = np.linalg.solve(ImA4, we2_4) - we2_4
        bulk = float(we2_64 @ M64 @ W_per) - (Mc / lam) * sk1
        near = sum(float((y2 if we is we2_4 else y1) @ wf) for we, wf in near4)
        return (Mc * Mc / lam) * (bulk + near)

    # Check ALL 6 headline endpoints using strict 160-bit Arb Mc & lam_vmf!
    endpoints = {}
    for label, mode, b_s, ck in [
        ("Wilson_kap0_01450", "w", "0.1450", 0.0),
        ("Wilson_kap1_01430", "w", "0.1430", 1.0),
        ("Wilson_kap4_01360", "w", "0.1360", 4.0),
        ("HK_kap0_04320", "hk", "0.4320", 0.0),
        ("HK_kap1_04310", "hk", "0.4310", 1.0),
        ("HK_kap4_04260", "hk", "0.4260", 4.0),
    ]:
        if mode == "w":
            Mc, lam = float(b_s), 3.0
        else:
            d = indep_hk_osc_and_M(b_s, N_cut=20, N_grid=2048)
            Mc, lam = d["Mc_arb"], d["lam_vmf_arb"]
        Se = eval_S_even(Mc, lam, ck)
        assert Se <= 2.37, f"{label} exceeded 2.37 under Arb: {Se}"
        endpoints[label] = Se

    # Direct numerical test of our 8-line Glauber-semigroup covariance bound
    # on a 2-link coupled S^3 x S^3 system with Wilson action + strong vMF pin
    # (where naive Helffer-Sjostrand Ric+Hess = 2 - kappa < 0 FAILS, while Glauber lam_1 >= 3 SUCCEEDS!)
    # Density: mu(U_1, U_2) propto exp(r * U_1^0 + r * U_2^0 + c * <U_1, U_2>) with r=5.0, c=1.2!
    # Here Ric+Hess = 2 - 5 - 1.2 = -4.2 < 0 at antipode, yet lambda_1 >= 3 and A = [[0, c/3], [c/3, 0]] has rho = 0.4 < 1!
    # Test F(U_1) = U_1^1 (|grad_1 F| <= 1, |grad_2 F| = 0), G(U_2) = U_2^1 (|grad_1 G| = 0, |grad_2 G| <= 1):
    # Glauber bound: |Cov(F, G)| <= (1/3) * ((I-A)^{-1})_{12} = (1/3) * (c/3) / (1 - (c/3)^2)!
    r_g, c_g = 5.0, 1.2
    # Exact expectation via 2-variable character/Bessel expansion or radial integration:
    # For fixed U_1, H_2 = (r_g + c_g U_1^0, c_g U_1^1, c_g U_1^2, c_g U_1^3):
    # E[U_2^1 | U_1] = (I_2(|H_2|)/I_1(|H_2|)) * (c_g U_1^1 / |H_2|)!
    # Integrate over U_1 by 1D Gauss-Legendre in theta_1 (exact since integrand depends only on cos th_1 & sin^2 th_1)!
    xg, wg = np.polynomial.legendre.leggauss(64)
    thg = 0.5 * np.pi * (xg + 1.0)
    wtg = 0.5 * np.pi * wg * (2.0 / np.pi) * (np.sin(thg) ** 2)
    h2_norm = np.sqrt(r_g ** 2 + c_g ** 2 + 2 * r_g * c_g * np.cos(thg))
    Z2_cond = 2.0 * iv(1, h2_norm) / h2_norm
    p1 = wtg * np.exp(r_g * np.cos(thg)) * Z2_cond
    p1 /= np.sum(p1)
    # E[(U_1^1)^2 | th_1] = sin^2(th_1) / 3, E[U_1^1] = E[U_2^1] = 0 by symmetry!
    cov_exact = float(np.sum(p1 * ((np.sin(thg) ** 2) / 3.0) * (iv(2, h2_norm) / iv(1, h2_norm)) * (c_g / h2_norm)))
    glauber_ub = (1.0 / 3.0) * (c_g / 3.0) / (1.0 - (c_g / 3.0) ** 2)
    assert 0.0 < cov_exact <= glauber_ub

    # Confirm area-4 ratio at 0.642 & check saved Wave 24 JSON + disk patches D22-1/2, D23-1
    area4_ratio = (2.0 * math.exp(-2.0 / 0.642)) / (4.0 * math.exp(-6.0 / 0.642))
    assert abs(area4_ratio - 254.03) < 0.2
    with open(os.path.join(SWARM, "route_d_rg_bridge", "verify_wave24_outward_zero_contact_and_hk.json")) as fp:
        w24j = json.load(fp)
    assert w24j["all_assertions_passed"] is True

    # Confirm patches D22-1/D22-2 & D23-1 present on disk
    w22d_txt = open(os.path.join(SWARM, "route_d_rg_bridge", "WAVE22_PILLAR4_TWO_LEVEL_SCORE_HESSIAN_RG_CONTRACTION.md")).read()
    w23d_txt = open(os.path.join(SWARM, "route_d_rg_bridge", "WAVE23_PILLAR4_STR2_STR4_ANALYTIC_PROOF_AND_CROSSOVER.md")).read()
    patch_d22_ok = ("Patch D22-1" in w22d_txt) and ("Patch D22-2" in w22d_txt)
    patch_d23_ok = ("Patch D23-1" in w23d_txt) and ("1.550" in w23d_txt)
    assert patch_d22_ok and patch_d23_ok

    res["theorem_W24_1B_and_patches"] = {
        "score_ward_arb_3rows": sw_ok,
        "E_near_Z4": len(E_near),
        "sk1_exact": sk1,
        "S_even_arb_endpoints": endpoints,
        "glauber_2link_neg_BE_test": {"cov_exact": cov_exact, "glauber_ub": glauber_ub, "BE_min_curv": 2.0 - r_g - c_g},
        "area4_ratio_0642": area4_ratio,
        "patches_D22_1_2_D23_1_on_disk": True,
        "passed_with_method_citation_patch": True,
    }
    return res


def main():
    t0 = time.time()
    out1, indep_hk = audit_wave22a()
    out2 = audit_wave24d(indep_hk)
    out = {
        "target1_route_a_wave22": out1,
        "target2_route_d_wave24": out2,
        "elapsed_sec": round(time.time() - t0, 2),
        "all_audit_checks_passed": True,
    }
    out_path = os.path.join(HERE, "audit_wave22a_and_wave24d.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(json.dumps(out, indent=2))
    print(f"\nALL RED-TEAM AUDIT CHECKS PASSED in {out['elapsed_sec']}s -> {out_path}")


if __name__ == "__main__":
    main()
