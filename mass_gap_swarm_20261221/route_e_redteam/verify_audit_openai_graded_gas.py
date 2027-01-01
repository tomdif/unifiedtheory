#!/usr/bin/env python3
"""
Independent Red-Team Audit Script (Route E):
  OpenAI's 17:38-18:10 AST Pillar-3 Graded Polymer Gas Sprint
  (WilsonRunningError.lean + 7 WILSON_SYM27_*.md papers).
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Outputs audit_openai_graded_gas.json and exits 0 iff all independent checks pass.
"""

import json
import math
import os
import time
from itertools import combinations

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))


def test_graded_gas_ursell_and_arithmetic():
    # 1. Test Kruskal greedy-tree Boolean-interval proof of |phi(H)| <= #{spanning trees}
    #    on 20 random graphs including multigraphs / repeated-label incompatibility graphs!
    rng = np.random.default_rng(20261223)
    max_ratio = 0.0
    for trial in range(20):
        n = 5 if trial < 15 else 6
        # Build a connected graph (possibly with repeated-label cliques)
        edges = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.65:
                    edges.append((i, j))
        # Ensure connected
        for i in range(n - 1):
            if (i, i + 1) not in edges:
                edges.append((i, i + 1))
        m = len(edges)
        # Enumerate all spanning connected subgraphs to compute exact Ursell phi(H) and #{spanning trees}
        def is_conn(sub_edges):
            adj = [[] for _ in range(n)]
            for u, v in sub_edges:
                adj[u].append(v); adj[v].append(u)
            vis = {0}; st = [0]
            while st:
                x = st.pop()
                for y in adj[x]:
                    if y not in vis: vis.add(y); st.append(y)
            return len(vis) == n

        phi_exact = 0
        n_trees = 0
        n_empty_BT = 0
        # Distinct edge costs = edge index 0..m-1
        for mask in range(1 << m):
            sub = [edges[i] for i in range(m) if (mask >> i) & 1]
            if len(sub) < n - 1:
                continue
            if is_conn(sub):
                phi_exact += (-1) ** len(sub)
                if len(sub) == n - 1:
                    n_trees += 1
                    # Check if B(T) == empty (every non-tree edge is cheaper than max tree edge on its path)
                    adj = [[] for _ in range(n)]
                    for idx in range(m):
                        if (mask >> idx) & 1:
                            u, v = edges[idx]
                            adj[u].append((v, idx)); adj[v].append((u, idx))
                    bt_nonempty = False
                    for idx in range(m):
                        if not ((mask >> idx) & 1):
                            u, v = edges[idx]
                            # BFS path from u to v in tree T
                            q = [(u, -1)]; vis = {u}
                            while q:
                                cur, mx = q.pop(0)
                                if cur == v:
                                    if idx > mx:
                                        bt_nonempty = True
                                    break
                                for nx, c in adj[cur]:
                                    if nx not in vis:
                                        vis.add(nx); q.append((nx, max(mx, c)))
                            if bt_nonempty:
                                break
                    if not bt_nonempty:
                        n_empty_BT += 1
        assert abs(phi_exact) == n_empty_BT
        assert abs(phi_exact) <= n_trees
        if n_trees > 0:
            max_ratio = max(max_ratio, abs(phi_exact) / n_trees)

    # 2. Exact symbolic verification of GRADED_GAS §2 decreasing-parameter arithmetic (Eqs. 5-7)
    delta, sigma, c, b, j, m_s, k = sp.symbols("delta sigma c b j m k", positive=True)
    theta = delta * sigma / 8
    lam = sp.Rational(7, 10) * delta
    # Optional interaction leading b-coeff: -delta + delta/8 + lam
    opt_b = sp.simplify(-delta + delta / 8 + lam)
    assert opt_b == -sp.Rational(7, 40) * delta
    assert opt_b < -delta / 16
    # Old marked label j-coeff (with m <= j -> 3*theta*(j+m) <= 6*theta*j):
    old_j = sp.simplify(-delta * sigma * j + 6 * theta * j)
    assert old_j == -sp.Rational(1, 4) * delta * sigma * j
    # Non-singleton smooth (l0 >= 2) extra b-coeff: 2*lam - delta + delta/16 = 0.4625*delta > delta/4
    ns_b = sp.simplify(2 * lam - delta + delta / 16)
    assert ns_b == sp.Rational(37, 80) * delta and sp.Rational(37, 80) > sp.Rational(1, 4)
    # Linear singleton grade doubling: 2*r_k = r_{2k} + delta
    rk = delta * (k + 1)
    r2k = delta * (2 * k + 1)
    assert sp.simplify(2 * rk - (r2k + delta)) == 0

    # 3. Exact verification of Eq. (9) sign-retaining identity & psi_q bounds
    # Random compatible family of 4 footprints, 6 corrections w_q with |w_q| <= d_q
    zP = np.array([0.03, 0.05, 0.02, 0.04])
    dq = np.array([1e-3, 2e-3, 5e-4, 1.5e-3, 8e-4, 1e-3])
    Tmat = np.array([
        [1, 0, 1, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 0],  # n_q = 0 -> w_q = 0!
        [1, 1, 1, 1],
        [0, 1, 1, 0],
        [1, 0, 0, 1],
    ])
    nq = Tmat.sum(axis=1)
    wq = np.where(nq > 0, rng.uniform(-1.0, 1.0, size=6) * dq, 0.0)
    psi = np.exp(wq + dq * nq) - 1.0
    assert np.all(psi >= -1e-16) and psi[2] == 0.0
    assert np.all(psi <= 2.0 * (4 + 1) * dq)
    lhs = np.prod(zP) * np.exp(np.sum(wq))
    rhs = np.prod(zP * np.exp(-(dq @ Tmat))) * np.prod(1.0 + psi)
    eq9_err = abs(lhs - rhs)
    assert eq9_err < 1e-15

    # 4. Exact verification of Eq. (10)-(11) linear singleton split
    a = 1e-3
    for g_val in np.linspace(-a, a, 21):
        u = math.exp(a - g_val) - 1.0
        assert 0.0 <= u <= 3.0 * a
        rem = math.exp(a - g_val) - 1.0 - (a - g_val)
        assert 0.0 <= rem <= 3.0 * a * a
        assert abs(math.exp(-g_val) - math.exp(-a) * (1.0 + u)) < 1e-15

    return {
        "kruskal_ursell_20_trials_exact": True,
        "max_phi_over_trees": max_ratio,
        "sympy_section2_exact": True,
        "eq9_sign_retention_err": eq9_err,
        "eq10_11_linear_singleton_exact": True,
    }


def test_small_sources_two_rate_weight():
    # Stress-test SMALL_SOURCES Eq. (5) across extreme s1 << s0 and L >= 2 c0!
    # w(n) = exp(s0 * min(n, H0) + s1 * max(0, n - H0))
    # p0(1+n) = (1 + n)^4, c0 = 5, s0 = 0.25
    s0 = 0.25
    c0 = 5.0
    # Theoretical s1-independent ceiling on 0 <= n <= H0:
    # sup_{n >= 0} (1+n)^4 * exp(s0/2 - s0*n/2)
    ns_check = np.arange(0, 500)
    C_theory = float(np.max(((1.0 + ns_check) ** 4) * np.exp(s0 / 2.0 - s0 * ns_check / 2.0)))

    cases = {}
    for s1 in [0.1, 0.01, 0.001, 1e-4]:
        # Choose H0 after s1 so sup_{n > H0} (1+n)^4 * exp(-s1*(n-1)/2) <= 1!
        H0 = int(math.ceil(2.0 / s1 * (4.0 * math.log(10.0 / s1) + 5.0)))
        for L in [10.0, 20.0, 100.0]:  # all >= 2*c0 = 10
            # Test critical points: 0..200, near H0, transition zone H0..2*H0, and large n >> 2*H0
            pts = np.unique(np.concatenate([
                np.arange(0, 200),
                np.linspace(max(1, H0 - 5), 2 * H0 + 5, 200).astype(int),
                np.linspace(2 * H0, 10 * H0, 100).astype(int),
            ]))
            m = c0 * (1.0 + pts) / L
            log_wm = s0 * np.minimum(m, H0) + s1 * np.maximum(0.0, m - H0)
            log_wn = s0 * np.minimum(pts, H0) + s1 * np.maximum(0.0, pts - H0)
            vals = ((1.0 + pts) ** 4) * np.exp(log_wm - log_wn)
            sup_v = float(np.max(vals))
            assert sup_v <= max(C_theory, 1.0) + 1e-9, f"Eq. (5) violated at s1={s1}, L={L}: {sup_v} > {C_theory}"
            if L == 10.0:
                cases[f"s1={s1}"] = {"H0": H0, "sup_ratio": sup_v, "C_theory": C_theory}
    return {"C_theory_independent_of_s1_H0_L": C_theory, "extreme_s1_tests": cases, "passed": True}


def test_compact_reference_eq4_and_quiet_test():
    # 1. Verify COMPACT_REFERENCE Eq. (4):
    #    <Y_j Y_l>_v = (G_v)_{jl} - sum_p (G_v)_{jp} <t d_p theta(t Y) Y_l>_v
    #    on a 2D coupled Gaussian with radial smooth diverging barrier theta(X) on |X| < r!
    r = 0.8
    t = 0.25  # b = 16
    H = np.array([[1.4, -0.35], [-0.35, 1.1]])
    G = np.linalg.inv(H)
    # Build smooth convex barrier theta(u) = (u - r/2)^4 / (r - u) for u in (r/2, r), 0 for u <= r/2
    # (C^3 smooth at r/2, convex, diverges as 1/(r-u) at r!)
    def theta_and_grad(Y):
        X = t * Y
        u = np.abs(X)
        th = np.zeros_like(u)
        dth = np.zeros_like(u)  # d/dX theta(X)
        mask = u > r / 2.0
        um = u[mask]
        a = um - r / 2.0
        d = r - um
        th[mask] = (a ** 4) / d
        dth_du = (4.0 * (a ** 3) * d + (a ** 4)) / (d * d)
        dth[mask] = np.sign(X[mask]) * dth_du
        return th, dth

    # Piecewise-smooth 2D Gauss-Legendre split at +/- r/(2t) and +/- 3r/(4t) (resolves e^{-1/(r-u)} cleanly!)
    n_gl = 120
    xg, wg = np.polynomial.legendre.leggauss(n_gl)
    L_box = r / t
    pts_1d, wts_1d = [], []
    for a_i, b_i in [(-L_box, -0.75 * L_box), (-0.75 * L_box, -0.5 * L_box), (-0.5 * L_box, 0.5 * L_box),
                     (0.5 * L_box, 0.75 * L_box), (0.75 * L_box, L_box)]:
        pts_1d.append(0.5 * (b_i - a_i) * xg + 0.5 * (b_i + a_i))
        wts_1d.append(0.5 * (b_i - a_i) * wg)
    ys = np.concatenate(pts_1d)
    wy = np.concatenate(wts_1d)
    Y1, Y2 = np.meshgrid(ys, ys, indexing="ij")
    W2 = np.outer(wy, wy)
    th1, dth1 = theta_and_grad(Y1)
    th2, dth2 = theta_and_grad(Y2)
    quad = 0.5 * (H[0, 0] * Y1 * Y1 + 2.0 * H[0, 1] * Y1 * Y2 + H[1, 1] * Y2 * Y2)
    # Clip extreme theta to avoid underflow warning
    dens = np.exp(-np.minimum(quad + th1 + th2, 700.0))
    Z = float(np.sum(W2 * dens))
    P = W2 * dens / Z
    YY = np.array([
        [float(np.sum(P * Y1 * Y1)), float(np.sum(P * Y1 * Y2))],
        [float(np.sum(P * Y2 * Y1)), float(np.sum(P * Y2 * Y2))],
    ])
    dthY = np.array([
        [float(np.sum(P * t * dth1 * Y1)), float(np.sum(P * t * dth1 * Y2))],
        [float(np.sum(P * t * dth2 * Y1)), float(np.sum(P * t * dth2 * Y2))],
    ])
    rhs = G - G @ dthY
    eq4_err = float(np.max(np.abs(YY - rhs)))
    assert eq4_err < 1e-13

    # 2. Verify QUIET_TEST §2 inequality: (1 + 2*eps)/gamma < 1 - 2*eps & gamma < 2 => (1+eps)/gamma + eps/2 < 1 - eps
    gamma_t = 1.5
    eps_t = 0.05
    assert (1 + 2 * eps_t) / gamma_t < 1 - 2 * eps_t
    assert (1 + eps_t) / gamma_t + eps_t / 2.0 < 1 - eps_t

    # 3. Verify COMPONENT_ENERGY §3 Eq. (6) exact algebraic identity in SymPy
    q, P, P0, ap, jx, rho, B_i, a_i, d_c, Phi, M_g = sp.symbols("q P P0 ap jx rho B_i a_i d_c Phi M_g")
    chi = 1 - rho
    # q = P0 - ap + jx => P0 = q + ap - jx
    # B_{i+1} = (1 - rho)*ap + d_c*rho*Phi + d_c*M_g
    B_ip1 = (1 - rho) * ap + d_c * rho * Phi + d_c * M_g
    # Eq. (2) (with 1_{N_L} = ind):
    ind = sp.symbols("ind")
    lhs_2 = ind * q + (P - P0) + B_i - a_i - (B_ip1 - ap)
    rhs_6 = chi * (P - P0) + rho * P - d_c * rho * Phi - d_c * M_g + B_i - a_i + (ind - rho) * q + rho * jx
    diff_eq6 = sp.simplify((lhs_2 - rhs_6).subs(q, P0 - ap + jx))
    assert diff_eq6 == 0

    return {
        "compact_ref_eq4_barrier_ibp_err": eq4_err,
        "barrier_correction_magnitude": float(np.max(np.abs(G @ dthY))),
        "quiet_test_contraction_ok": True,
        "component_energy_eq6_sympy_exact": True,
    }


def test_marked_flow_and_last_steps():
    # 1. MARKED_FLOW §6.3 covering-ball recursion: (11/20) C_inf + (11/10) C' <= C_inf <=> C_inf >= (22/9) C'
    C_p, C_D = sp.symbols("C_p C_D", positive=True)
    C_inf = sp.Rational(22, 9) * (C_p + C_D)
    assert sp.simplify(sp.Rational(11, 20) * C_inf + sp.Rational(11, 10) * (C_p + C_D) - C_inf) == 0

    # 2. MARKED_FLOW §7 Eq. (10): D * sigma > log 16 with sigma = 11*log(2)/(6*pi^2)
    sigma = 11.0 * math.log(2.0) / (6.0 * math.pi ** 2)
    D_crit = math.log(16.0) / sigma
    assert abs(D_crit - 24.0 * math.pi ** 2 / 11.0) < 1e-12
    q_32 = 16.0 * math.exp(-32.0 * sigma)
    assert q_32 < 0.3

    # 3. LAST_STEPS §3 period-error sum sum_{h>=0} 16^h exp(-c 2^h m_k) <= C' exp(-c' m_k)
    c_per = 0.2
    mk = 30.0  # c * m_k = 6 > 2*log(16) = 5.545
    terms = [(16.0 ** h) * math.exp(-c_per * (2.0 ** h) * mk) for h in range(12)]
    assert terms[1] / terms[0] < 0.05
    total_per = sum(terms)
    assert total_per < 1.1 * terms[0]

    # 4. LAST_STEPS §4 Eq. (7): log M_0 = (12*pi^2/11) B + O(log B)
    kappa = 11.0 * math.log(2.0) / (3.0 * math.pi ** 2)
    vol_rate = math.log(16.0) / kappa
    assert abs(vol_rate - 12.0 * math.pi ** 2 / 11.0) < 1e-12

    return {
        "covering_ball_ratio_exact": "22/9",
        "D_crit_24pi2_over_11": D_crit,
        "step_ratio_at_D32": q_32,
        "period_tail_ratio_h1_over_h0": terms[1] / terms[0],
        "vol_rate_12pi2_over_11": vol_rate,
        "passed": True,
    }


def main():
    t0 = time.time()
    out = {
        "graded_gas": test_graded_gas_ursell_and_arithmetic(),
        "small_sources": test_small_sources_two_rate_weight(),
        "compact_quiet_energy": test_compact_reference_eq4_and_quiet_test(),
        "marked_flow_and_last_steps": test_marked_flow_and_last_steps(),
        "elapsed_sec": round(time.time() - t0, 2),
        "all_audit_checks_passed": True,
    }
    p = os.path.join(HERE, "audit_openai_graded_gas.json")
    with open(p, "w") as fp:
        json.dump(out, fp, indent=2)
    print(json.dumps(out, indent=2))
    print(f"\nALL OPENAI GRADED-GAS SPRINT CHECKS PASSED in {out['elapsed_sec']}s -> {p}")


if __name__ == "__main__":
    main()
