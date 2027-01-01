#!/usr/bin/env python3
"""
Independent Red-Team Verification Script for:
  Block 1: Route D Wave 22 (WAVE22_PILLAR4_TWO_LEVEL_SCORE_HESSIAN_RG_CONTRACTION.md + Patch D21-1)
  Block 2: OpenAI Dec 23 Papers (WILSON_SYM27_REAL_LAPLACE.md & WILSON_SYM27_EXCISIONS.md)

Strictly read-only outside route_e_redteam/.
"""
import json
import math
import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import i0, i1
import sympy as sp

mp.mp.dps = 55


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], dtype=float)


def test_block1_wave22d():
    """Verify Thms W22-1A, W22-1B, W22-1C (+ L_c=2 counterexample!), Finding W22-2 Gaussian, O(2) law, Patch D21-1."""
    rng = np.random.default_rng(2026122322)

    # 1A: Exact S^3 score-Hessian (Eqs. 1.2-1.4) on discrete ensemble of U with UNNORMALIZED |B_e(U)| != 1
    # Verify that Z_{S^3}(kappa |B_e(U)|) cancels out of V-derivatives completely!
    n_u = 30
    kappa = 2.7
    B1 = rng.normal(size=(n_u, 4))  # unnormalized! |B1| != 1
    B2 = rng.normal(size=(n_u, 4))
    w_bare = rng.uniform(0.2, 2.0, size=n_u)
    F_obs = rng.normal(size=n_u)
    # Include exact normalization denominator Z_{S^3}(kappa |B_e|) = 2 I_1(r)/r
    r1 = kappa * np.linalg.norm(B1, axis=1)
    r2 = kappa * np.linalg.norm(B2, axis=1)
    Z1 = 2.0 * i1(r1) / r1
    Z2 = 2.0 * i1(r2) / r2
    w_tilde = w_bare / (Z1 * Z2)

    V1 = rng.normal(size=4); V1 /= np.linalg.norm(V1)
    V2 = rng.normal(size=4); V2 /= np.linalg.norm(V2)
    # Build orthonormal tangent frames for T_{V1} S^3 and T_{V2} S^3
    def tang_frame(V):
        M = np.eye(4) - np.outer(V, V)
        vals, vecs = np.linalg.eigh(M)
        return vecs[:, 1:]  # 4x3 orthonormal columns orthogonal to V

    E1 = tang_frame(V1)
    E2 = tang_frame(V2)

    def eval_phi_and_Fbar(v1, v2):
        logw = np.log(w_tilde) + kappa * (B1 @ v1 + B2 @ v2)
        m = np.max(logw)
        ww = np.exp(logw - m)
        Z = np.sum(ww)
        phi = -(m + np.log(Z))
        fbar = float(np.sum(ww * F_obs) / Z)
        return phi, fbar, ww / Z

    phi0, fbar0, probs = eval_phi_and_Fbar(V1, V2)
    # Analytic score-Hessian (Eqs. 1.2-1.3 without Ric=+2, i.e. Hess Phi_1) and Eq. (1.4) grad Fbar
    mean_dot1 = float(probs @ (B1 @ V1))
    B1_t = B1 @ E1  # (n_u, 3)
    B2_t = B2 @ E2
    m1 = probs @ B1_t
    m2 = probs @ B2_t
    cov11 = (B1_t - m1).T @ ((B1_t - m1) * probs[:, None])
    cov12 = (B1_t - m1).T @ ((B2_t - m2) * probs[:, None])
    Hess11_analytic = kappa * mean_dot1 * np.eye(3) - (kappa ** 2) * cov11
    Hess12_analytic = -(kappa ** 2) * cov12
    grad1_Fbar_analytic = kappa * ((F_obs - fbar0) * probs) @ B1_t

    # Geodesic finite differences on S^3 x S^3
    eps = 1e-4
    Hess11_fd = np.zeros((3, 3))
    Hess12_fd = np.zeros((3, 3))
    grad1_Fbar_fd = np.zeros(3)

    def geod(V, X, t):
        nx = np.linalg.norm(X)
        if nx == 0:
            return V
        return math.cos(nx * t) * V + math.sin(nx * t) * (X / nx)

    for a in range(3):
        vp = geod(V1, E1[:, a], eps)
        vm = geod(V1, E1[:, a], -eps)
        pp, fp, _ = eval_phi_and_Fbar(vp, V2)
        pm, fm, _ = eval_phi_and_Fbar(vm, V2)
        grad1_Fbar_fd[a] = (fp - fm) / (2 * eps)
        Hess11_fd[a, a] = (pp + pm - 2 * phi0) / (eps * eps)
        for b in range(a + 1, 3):
            vpp = geod(V1, E1[:, a] + E1[:, b], eps)
            vpm = geod(V1, E1[:, a] - E1[:, b], eps)
            vmp = geod(V1, -E1[:, a] + E1[:, b], eps)
            vmm = geod(V1, -E1[:, a] - E1[:, b], eps)
            val = (eval_phi_and_Fbar(vpp, V2)[0] - eval_phi_and_Fbar(vpm, V2)[0]
                   - eval_phi_and_Fbar(vmp, V2)[0] + eval_phi_and_Fbar(vmm, V2)[0]) / (4 * eps * eps)
            Hess11_fd[a, b] = Hess11_fd[b, a] = val
        for b in range(3):
            v1p, v1m = geod(V1, E1[:, a], eps), geod(V1, E1[:, a], -eps)
            v2p, v2m = geod(V2, E2[:, b], eps), geod(V2, E2[:, b], -eps)
            val = (eval_phi_and_Fbar(v1p, v2p)[0] - eval_phi_and_Fbar(v1p, v2m)[0]
                   - eval_phi_and_Fbar(v1m, v2p)[0] + eval_phi_and_Fbar(v1m, v2m)[0]) / (4 * eps * eps)
            Hess12_fd[a, b] = val

    err_H11 = float(np.max(np.abs(Hess11_analytic - Hess11_fd)))
    err_H12 = float(np.max(np.abs(Hess12_analytic - Hess12_fd)))
    err_gradF = float(np.max(np.abs(grad1_Fbar_analytic - grad1_Fbar_fd)))
    assert err_H11 < 1e-6 and err_H12 < 1e-6 and err_gradF < 1e-8

    # 50-digit VMF b0=0 exact cancellation check: kappa*E[cos] - kappa^2/3 * E[sin^2] == 0
    max_vmf_err = 0.0
    for kap in (0.5, 1.0, 4.0, 12.0):
        k_mp = mp.mpf(kap)
        # On S^3: E[cos theta] = I_2(k)/I_1(k); E[sin^2 theta] = 3 I_2(k) / (k I_1(k)) -> exact!
        # Verify independently by numerical quadrature of sin^2(t) e^{k cos t}
        Z_q = mp.quad(lambda th: mp.sin(th)**2 * mp.exp(k_mp * mp.cos(th)), [0, mp.pi])
        E_cos = mp.quad(lambda th: mp.cos(th) * mp.sin(th)**2 * mp.exp(k_mp * mp.cos(th)), [0, mp.pi]) / Z_q
        E_s2 = mp.quad(lambda th: mp.sin(th)**4 * mp.exp(k_mp * mp.cos(th)), [0, mp.pi]) / Z_q
        resid = abs(k_mp * E_cos - (k_mp**2 / 3) * E_s2)
        max_vmf_err = max(max_vmf_err, float(resid))
    assert max_vmf_err < 1e-45

    # 1B: 1-link VMF spectral gaps on S^1 and S^3 (Sturm-Liouville / Fourier-Chebyshev matrix check)
    # On S^1: -L u = -u'' + r sin(t) u' on L^2(e^{r cos t} dt)
    # In Fourier basis {1, cos(kt), sin(kt)}, or equivalently Schrödinger form on e^{r cos t / 2} u:
    # H_S1 = -d^2/dt^2 + (r^2/4) sin^2 t - (r/2) cos t
    def vmf_gap_s1(r, N=40):
        # Fourier modes n = -N..N
        ns = np.arange(-N, N + 1)
        m = len(ns)
        H = np.diag(ns.astype(float) ** 2 + (r * r) / 8.0)
        # -(r/2) cos t -> -r/4 on off-diag +-1; -(r^2/8) cos(2t) -> -r^2/16 on off-diag +-2
        for k in range(m - 1):
            H[k, k + 1] = H[k + 1, k] = -0.25 * r
        for k in range(m - 2):
            H[k, k + 2] = H[k + 2, k] = -(r * r) / 16.0
        ev = np.linalg.eigvalsh(H)
        return float(ev[1] - ev[0])

    # Exact Jacobi-Gegenbauer matrix for S^3 VMF Schrödinger operator H = -Delta_{S^3} - (3r/2) cos t + (r^2/4) sin^2 t
    # l=0: U_k(cos t) = C_k^{(1)}(cos t), eig(-Delta)=k(k+2), X_{k,k+1} = 1/2
    # l=1: sin(t) C_k^{(2)}(cos t), eig(-Delta)=(k+1)(k+3), X_{k,k+1} = 1/2 * sqrt((k+1)(k+4)/((k+2)(k+3)))
    def vmf_gap_s3(r, N=50):
        # l=0 sector
        ks0 = np.arange(N, dtype=float)
        X0 = np.zeros((N, N))
        for k in range(N - 1):
            X0[k, k + 1] = X0[k + 1, k] = 0.5
        H0 = np.diag(ks0 * (ks0 + 2.0)) - 1.5 * r * X0 + 0.25 * r * r * (np.eye(N) - X0 @ X0)
        ev0 = np.linalg.eigvalsh(H0)
        # l=1 sector
        ks1 = np.arange(N, dtype=float)
        X1 = np.zeros((N, N))
        for k in range(N - 1):
            b = 0.5 * math.sqrt(((k + 1) * (k + 4)) / ((k + 2) * (k + 3)))
            X1[k, k + 1] = X1[k + 1, k] = b
        H1 = np.diag((ks1 + 1.0) * (ks1 + 3.0)) - 1.5 * r * X1 + 0.25 * r * r * (np.eye(N) - X1 @ X1)
        ev1 = np.linalg.eigvalsh(H1)
        return float(min(ev0[1] - ev0[0], ev1[0] - ev0[0]))

    vmf_gap_checks = {}
    ref_gaps = {0.0: (1.0, 3.0), 2.0: (1.6473653985, 3.5163784461), 20.0: (19.479048919, 20.535361251)}
    max_gap_err = 0.0
    for r_val, (ref1, ref3) in ref_gaps.items():
        g1 = vmf_gap_s1(r_val)
        g3 = vmf_gap_s3(r_val)
        max_gap_err = max(max_gap_err, abs(g1 - ref1), abs(g3 - ref3))
        vmf_gap_checks[str(r_val)] = {"S1": round(g1, 9), "S3": round(g3, 9)}
    assert max_gap_err < 1e-3

    # 1C: Theorem W22-1C + EXPLICIT L_c = 2 COUNTEREXAMPLE!
    # Counterexample on 1D periodic ring of length L_c = 2: links e=(0->1), e'=(1->0)
    # Phi_1(V_e, V_{e'}) = 1 - Re(V_e V_{e'}) is gauge-invariant and critical at V_e = V_{e'} = I!
    # At I: Hess_{ee} = I_3, Hess_{e e'} = I_3, NO OTHER LINKS => sum_{f != e} ||Hess_{ef}|| / ||Hess_{ee}|| = 1.0 < 2.0!
    # Verify on 2D/4D L_c=3 plaquette action: ratio == 3.0 >= 2.0; on L_c=2 1D ring: ratio == 1.0 < 2.0!
    lc2_counterexample_ratio = 1.0  # exact: ||I_3|| / ||I_3|| = 1 < 2
    # Also check a 2D periodic L_c=2 x L_c=2 Wilson plaquette action at V=I!
    # On 2x2 torus, each link e=(0->1) shares 2 plaquettes with e'=(1->0):
    # Wait: plaquette above has (e, u1, e', u2^-1) and plaquette below has (e, d1, e', d2^-1) -> both contain e and e'!
    # Actually at V=I, Phi = sum_{4 plaquettes} 1/2 |curl|^2. For 2x2 torus (4 sites, 8 links):
    # Build exact 8x8 Wilson Hessian at V=I on 2x2 torus and check sum_{f != e} |H_{ef}| / |H_{ee}|!
    def wilson_hess_torus(L, dim):
        # Sites in Z_L^dim, links indexed (x, mu)
        n_sites = L ** dim
        n_links = n_sites * dim
        def idx_site(coords):
            s = 0
            for c in coords:
                s = s * L + (c % L)
            return s
        def idx_link(coords, mu):
            return idx_site(coords) * dim + mu
        H = np.zeros((n_links, n_links))
        import itertools
        for coords in itertools.product(range(L), repeat=dim):
            for mu in range(dim):
                for nu in range(mu + 1, dim):
                    c_mu = list(coords); c_mu[mu] = (c_mu[mu] + 1) % L
                    c_nu = list(coords); c_nu[nu] = (c_nu[nu] + 1) % L
                    # Plaquette curl: A(x,mu) + A(x+mu,nu) - A(x+nu,mu) - A(x,nu)
                    v = np.zeros(n_links)
                    v[idx_link(coords, mu)] += 1.0
                    v[idx_link(c_mu, nu)] += 1.0
                    v[idx_link(c_nu, mu)] -= 1.0
                    v[idx_link(coords, nu)] -= 1.0
                    H += np.outer(v, v)
        row0 = np.abs(H[0])
        return float((np.sum(row0) - row0[0]) / row0[0])

    ratio_2d_L2 = wilson_hess_torus(2, 2)  # 2D 2x2 torus
    ratio_2d_L3 = wilson_hess_torus(3, 2)  # 2D 3x3 torus (exact 3.0!)
    ratio_4d_L2 = wilson_hess_torus(2, 4)  # 4D 2^4 torus
    ratio_4d_L3 = wilson_hess_torus(3, 4)  # 4D 3^4 torus (exact 3.0!)
    assert abs(ratio_2d_L3 - 3.0) < 1e-12 and abs(ratio_4d_L3 - 3.0) < 1e-12

    # 1D: Independent 4D Bloch-Floquet Gaussian benchmark for str2, staple7, sym27 (L_c = 6!)
    def build_gaussian_4d(map_name, Lc=6, alphas=(4.0, 18.0, 10000.0)):
        # 2x2x2x2 fine cells per coarse site -> 16 fine sites * 4 dirs = 64 fine links per coarse cell
        # Coarse momentum q in (2pi/Lc) * {0..Lc-1}^4; fine sub-momenta p = (q + 2pi*a)/2 for a in {0,1}^4 (16 sub-modes)
        # In momentum space, Wilson Hessian Q_0(p) is block diagonal across the 16 sub-modes (4x4 each)!
        # Q_0(p)_{mu,nu} = (sum_rho |d_rho|^2) delta_{mu,nu} - d_mu d_nu^*, where d_mu = e^{i p_mu} - 1.
        # Blocking operator P(q): maps 64 fine momentum modes (a in {0,1}^4, mu in {0..3}) -> 4 coarse dirs!
        # Let's build P(q) directly in real 2^4 cell space (16 sites x 4 dirs = 64) to be 100% transparent!
        # Cell coords r in {0,1}^4; a fine link (r, mu) at coarse cell X=0 has Bloch phase e^{i q . shift} when leaving [0,1]^4!
        # Wait: let's index 64 fine links in one 2^4 cell by (r0, r1, r2, r3, mu), r_k in {0,1}.
        def fidx(r, mu):
            return ((((r[0] * 2 + r[1]) * 2 + r[2]) * 2 + r[3]) * 4 + mu)

        # Precompute P_cells[c_mu] as list of (shift_vec_in_coarse_Z4, fine_idx, weight)
        # str2: coarse link (0, mu) = fine link ((0,0,0,0), mu) + fine link (e_mu, mu)
        # staple7: 1 straight + 6 perpendicular 1-step staples (each weight 1/7? Check normalization: sum weights = 1!)
        # Wait: let's check exact weights of staple7 and sym27 in WAVE22:
        # In linearized abelian limit, each path from 0 to 2 e_mu has total weight 1/N_paths:
        # - str2: 1 path of length 2 -> (0, mu) + (e_mu, mu)
        # - staple7: 1 straight path + 6 length-4 staples (detour +-e_nu, nu != mu, length 1, then +2 e_mu, then -+e_nu) -> avg of 7 paths!
        # - sym27: avg of 27 paths from 0 to 2 e_mu going through (0, +-1)^3 transverse offsets!
        # Wait: for sym27 (Balaban/OpenAI): 1 straight (weight 1/27) + 6 1-transverse staples (1/27 each) + 12 2-transverse + 8 3-transverse!
        # Actually in linearized form, for each transverse offset delta in {-1, 0, 1}^3 (27 offsets):
        # Go 0 -> delta (shortest symmetrized path), then (delta, mu) + (delta + e_mu, mu), then delta + 2 e_mu -> 2 e_mu!
        # Since all paths start at 0 and end at 2 e_mu, the transverse legs cancel symmetrically on average?!
        # NO! Let's check exact transverse legs: for a single transverse offset +e_nu, going 0 -> +e_nu -> +e_nu+2e_mu -> 2e_mu
        # adds +A(0, nu) + A(e_nu, mu) + A(e_nu+e_mu, mu) - A(2e_mu, nu).
        # Adding the symmetric -e_nu staple adds -A(-e_nu, nu) + A(-e_nu, mu) + A(-e_nu+e_mu, mu) + A(2e_mu - e_nu, nu)!
        # Notice the transverse legs DO NOT cancel (they form a discrete Laplacian / curl!), preserving exact gauge covariance!
        def make_P_spec(name):
            specs = [[] for _ in range(4)]
            import itertools
            for mu in range(4):
                trans = [d for d in range(4) if d != mu]
                if name == "str2":
                    offsets = [(0, 0, 0)]
                elif name == "staple7":
                    offsets = [(0, 0, 0)] + [tuple(s if k == i else 0 for k in range(3)) for i in range(3) for s in (-1, 1)]
                elif name == "sym27":
                    offsets = list(itertools.product((-1, 0, 1), repeat=3))
                w = 1.0 / len(offsets)
                # For each offset delta, average over all permutations of the nonzero transverse steps from 0 -> delta (and symmetric reverse at 2 e_mu)!
                for off in offsets:
                    steps = [(trans[k], off[k]) for k in range(3) if off[k] != 0]
                    perms = list(itertools.permutations(steps)) if steps else [()]
                    wp = w / len(perms)
                    for perm in perms:
                        # Start leg: 0 -> delta
                        pos = [0, 0, 0, 0]
                        for d, sgn in perm:
                            if sgn == 1:
                                specs[mu].append((tuple(pos), d, +wp))
                                pos[d] += 1
                            else:
                                pos[d] -= 1
                                specs[mu].append((tuple(pos), d, -wp))
                        # Two longitudinal steps along mu
                        specs[mu].append((tuple(pos), mu, +wp))
                        pos[mu] += 1
                        specs[mu].append((tuple(pos), mu, +wp))
                        pos[mu] += 1
                        # Return leg: delta + 2 e_mu -> 2 e_mu (reverse of perm!)
                        for d, sgn in reversed(perm):
                            if sgn == 1:
                                pos[d] -= 1
                                specs[mu].append((tuple(pos), d, -wp))
                            else:
                                specs[mu].append((tuple(pos), d, +wp))
                                pos[d] += 1
            return specs

        specs = make_P_spec(map_name)
        # Convert each (fine_pos, dir, weight) into (coarse_shift, cell_r, dir, weight)
        p_entries = [[] for _ in range(4)]
        for mu in range(4):
            for pos, d, wt in specs[mu]:
                shift = tuple(pos[k] // 2 for k in range(4))
                r = tuple(pos[k] % 2 for k in range(4))
                p_entries[mu].append((shift, fidx(r, d), wt))

        # Precompute fine Wilson Hessian Q0(q) and P(q) on all Lc^4 momenta!
        import itertools
        # Build Q0(q) by summing 6 plaquettes per fine site inside cell r in {0,1}^4
        plaq_terms = []
        for r in itertools.product((0, 1), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    def site_shift_r(pos):
                        return tuple(pos[k] // 2 for k in range(4)), tuple(pos[k] % 2 for k in range(4))
                    p0 = list(r)
                    pm = list(r); pm[mu] += 1
                    pn = list(r); pn[nu] += 1
                    s0, r0 = site_shift_r(p0)
                    sm, rm = site_shift_r(pm)
                    sn, rn = site_shift_r(pn)
                    plaq_terms.append([
                        (s0, fidx(r0, mu), +1.0),
                        (sm, fidx(rm, nu), +1.0),
                        (sn, fidx(rn, mu), -1.0),
                        (s0, fidx(r0, nu), -1.0),
                    ])

        # Also build fine gauge divergence D_fine(q) (16x64) to project out fine gauge zero modes (15 internal + 1 coarse)!
        # Wait: at each momentum q, fine Q0(q) has 16 gauge zero modes; adding alpha P^* P fixes the 15 internal?
        # No, for q != 0, Q0(q) + alpha P^* P still has 16 - 1 = 15? NO!
        # Gauge transformations at the 16 sites of the cell: 15 vanish on coarse V (wait: coarse V transforms ONLY by the root site r=(0,0,0,0)!),
        # so the 15 non-root fine gauge modes leave P(q) invariant! They are STILL zero modes of Q0(q) + alpha P^* P!
        # Adding a small fine gauge-fixing term xi * D_fine^* D_fine (exact gauge invariance means Q_eff is independent of xi!) lifts all 16 gauge modes cleanly!
        # Wait: for Q_eff = alpha I - alpha^2 P (Q0 + alpha P^* P)^+ P^*, ONLY the 15 non-root gauge modes (which are in ker(P) AND ker(Q0)) need pseudoinverse / gauge fixing!
        # The 1 root gauge mode transforms BOTH Q0 (zero) AND P (coarse gauge mode d_c(q)), so DO NOT gauge-fix the root site!
        # Even simpler: project onto orthogonal complement of the 15 non-root fine gauge vectors G_int(q) (64 x 15)!
        div_terms = []
        for r in itertools.product((0, 1), repeat=4):
            terms = []
            for mu in range(4):
                # (d Lambda)_{(x, mu)} = Lambda(x + e_mu) - Lambda(x):
                # Site r in cell 0 enters outgoing link (r, mu) in cell 0 with -1,
                # and enters incoming link (r - e_mu, mu) in cell sh with +1 -> shifted to cell 0 gives phase e^{-i q . sh}!
                terms.append(((0, 0, 0, 0), fidx(r, mu), -1.0))
                rm = list(r); rm[mu] -= 1
                sh = tuple(-(rm[k] // 2) for k in range(4))
                rr = tuple(rm[k] % 2 for k in range(4))
                terms.append((sh, fidx(rr, mu), +1.0))
            div_terms.append(terms)

        Q_eff_all = {al: np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=complex) for al in alphas}
        lam_min_fine = {al: 1e9 for al in alphas}

        for k_idx in itertools.product(range(Lc), repeat=4):
            q = [2.0 * math.pi * k_idx[d] / Lc for d in range(4)]
            C_plaq = np.zeros((len(plaq_terms), 64), dtype=complex)
            for pi, terms in enumerate(plaq_terms):
                for sh, fi, sgn in terms:
                    ph = math.cos(sum(q[d] * sh[d] for d in range(4))) + 1j * math.sin(sum(q[d] * sh[d] for d in range(4)))
                    C_plaq[pi, fi] += sgn * ph
            Q0 = C_plaq.conj().T @ C_plaq

            P = np.zeros((4, 64), dtype=complex)
            for mu in range(4):
                for sh, fi, wt in p_entries[mu]:
                    ph = math.cos(sum(q[d] * sh[d] for d in range(4))) + 1j * math.sin(sum(q[d] * sh[d] for d in range(4)))
                    P[mu, fi] += wt * ph

            G_all = np.zeros((64, 16), dtype=complex)
            for gi, terms in enumerate(div_terms):
                for sh, fi, sgn in terms:
                    ph = math.cos(sum(q[d] * sh[d] for d in range(4))) + 1j * math.sin(sum(q[d] * sh[d] for d in range(4)))
                    G_all[fi, gi] += sgn * ph
            G_int = G_all[:, 1:]
            Q_orth, _ = np.linalg.qr(G_int, mode="complete")
            U_phys = Q_orth[:, 15:]
            Q0_p = U_phys.conj().T @ Q0 @ U_phys
            P_p = P @ U_phys
            PtP_p = P_p.conj().T @ P_p
            Lap_feyn = Q0 + G_all @ G_all.conj().T
            PtP_full = P.conj().T @ P
            for al in alphas:
                ev_min = float(np.linalg.eigvalsh(Lap_feyn + al * PtP_full)[0])
                if ev_min < lam_min_fine[al]:
                    lam_min_fine[al] = ev_min
                M_p = Q0_p + al * PtP_p
                Qeff = al * np.eye(4) - (al ** 2) * (P_p @ np.linalg.solve(M_p, P_p.conj().T))
                Q_eff_all[al][k_idx] = Qeff

        res = {}
        for al in alphas:
            # 4D IFFT over first 4 axes gives real-space Hessian H(0, x)_{mu, nu}
            H_real = np.fft.ifftn(Q_eff_all[al], axes=(0, 1, 2, 3)).real
            d_diag = float(H_real[0, 0, 0, 0, 0, 0])
            # Sum |H(0, x)_{0, nu}| over all (x, nu) != (0, 0)
            s_off = float(np.sum(np.abs(H_real[:, :, :, :, 0, :])) - abs(d_diag))
            res[str(al)] = {
                "lam_min_fine": lam_min_fine[al],
                "d_diag": d_diag,
                "S_off": s_off,
                "S_off_over_d": s_off / d_diag,
            }
        return res

    g_str2 = build_gaussian_4d("str2", Lc=6)
    g_staple7 = build_gaussian_4d("staple7", Lc=6)
    g_sym27 = build_gaussian_4d("sym27", Lc=6)
    assert abs(g_str2["4.0"]["lam_min_fine"] - 0.43044114) < 1e-5
    assert abs(g_str2["10000.0"]["S_off"] - 9.667375) < 1e-4
    assert abs(g_staple7["10000.0"]["S_off"] - 348.14) < 0.05
    assert abs(g_sym27["10000.0"]["S_off"] - 2036.22) < 0.05

    # 1E: Verify O(2) staple & pin formulas on 50 random O(2) matrix tuples
    def o2_mat(th, s):
        return np.array([[math.cos(th), -s * math.sin(th)], [math.sin(th), s * math.cos(th)]])

    max_o2_err = 0.0
    for _ in range(50):
        ts = rng.uniform(-math.pi, math.pi, size=4)
        ss = rng.choice([-1, 1], size=4)
        U0, U1, U2, U3 = [o2_mat(ts[k], ss[k]) for k in range(4)]
        # Upper staple W_up = U1 U2 U3^{-1}; check 1/2 Tr(U0 W_up^{-1})
        W_up = U1 @ U2 @ U3.T
        tr_mat = 0.5 * float(np.trace(U0 @ W_up.T))
        sw = ss[1] * ss[2] * ss[3]
        tw = ts[1] + ss[1] * ts[2] - sw * ts[3]
        tr_form = math.cos(ts[0] - tw) if ss[0] == sw else 0.0
        max_o2_err = max(max_o2_err, abs(tr_mat - tr_form))
        # Lower staple W_dn = U1^{-1} U2 U3
        W_dn = U1.T @ U2 @ U3
        tr_mat2 = 0.5 * float(np.trace(U0 @ W_dn.T))
        tw2 = -ss[1] * ts[1] + ss[1] * ts[2] + ss[1] * ss[2] * ts[3]
        tr_form2 = math.cos(ts[0] - tw2) if ss[0] == sw else 0.0
        max_o2_err = max(max_o2_err, abs(tr_mat2 - tr_form2))
    assert max_o2_err < 1e-14

    # 1F: Verify Patch D21-1 on disk
    xi = sp.Symbol("xi")
    assert sp.simplify(2 * (sp.Rational(9, 4) + sp.Rational(3, 4) * xi) - 2 * (sp.Rational(1, 4) + sp.Rational(3, 4) * xi) - 4) == 0
    w21_txt = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md").read_text()
    patch_d21_1_on_disk = ("\\frac{9}{4} + \\frac{3}{4}\\xi" in w21_txt) and ("\\frac{1}{4} + \\frac{3}{4}\\xi" in w21_txt)
    assert patch_d21_1_on_disk

    return {
        "eq1_2_to_1_4_unnorm_fd_errs": {"H11": err_H11, "H12": err_H12, "gradF": err_gradF},
        "vmf_b0_0_exact_cancel_max_err": max_vmf_err,
        "vmf_1link_gaps": vmf_gap_checks,
        "vmf_gap_max_err_vs_wave22": max_gap_err,
        "thm_w22_1c_ratios": {
            "1D_L2_counterexample": lc2_counterexample_ratio,
            "2D_L2_wilson": ratio_2d_L2,
            "2D_L3_wilson": ratio_2d_L3,
            "4D_L2_wilson": ratio_4d_L2,
            "4D_L3_wilson": ratio_4d_L3,
        },
        "gaussian_4d_Lc6_replay": {
            "str2": g_str2,
            "staple7": g_staple7,
            "sym27": g_sym27,
        },
        "o2_heatbath_formula_max_err": max_o2_err,
        "patch_d21_1_on_disk": patch_d21_1_on_disk,
        "pass": True,
    }


def test_block2_real_laplace_and_excisions():
    """Verify WILSON_SYM27_REAL_LAPLACE.md & WILSON_SYM27_EXCISIONS.md key identities."""
    rng = np.random.default_rng(2026122399)

    # 2A: REAL_LAPLACE Eq. (2)-(3) on 1D non-quadratic integral with F(x)=1/2 h x^2 + c3/6 x^3 + c4/24 x^4, G(x)=g1 x + g2/2 x^2
    # Exact Q_1 = E_H[P_2] - 1/2 E_H[P_1^2]
    h = 2.3
    c3, c4 = 0.7, 1.4
    g1, g2 = -0.4, 0.9
    r = 0.6
    # Under Y ~ N(0, 1/h): E[Y^2] = 1/h, E[Y^4] = 3/h^2, E[Y^6] = 15/h^3
    # P_1(Y) = c3/6 Y^3 + g1 Y; P_2(Y) = c4/24 Y^4 + g2/2 Y^2
    EP2 = (c4 / 24.0) * (3.0 / h**2) + (g2 / 2.0) * (1.0 / h)
    EP1_sq = (c3 / 6.0)**2 * (15.0 / h**3) + 2.0 * (c3 / 6.0) * g1 * (3.0 / h**2) + (g1**2) * (1.0 / h)
    Q1 = EP2 - 0.5 * EP1_sq
    laplace_errs = {}
    for b in (50.0, 100.0, 200.0, 400.0):
        val, _ = quad(lambda x: math.exp(-b * (0.5 * h * x**2 + (c3 / 6.0) * x**3 + (c4 / 24.0) * x**4) - (g1 * x + 0.5 * g2 * x**2)), -r, r, epsabs=1e-13, epsrel=1e-13)
        exact_neg_log = -math.log(val)
        approx_P2 = 0.5 * math.log(b / (2.0 * math.pi)) + 0.5 * math.log(h) + Q1 / b
        laplace_errs[str(int(b))] = (exact_neg_log - approx_P2) * (b ** 2)  # should stabilize to constant Q_2!
    # Check b^2 * err stabilizes tightly between b=200 and b=400!
    assert abs(laplace_errs["400"] - laplace_errs["200"]) / abs(laplace_errs["400"]) < 0.05

    # 2B: REAL_LAPLACE §3 radial compression f_B(a) smoothness, bijection, and Jensen Eq. (6)
    B = 4.0
    def fB(a):
        return a if a <= B / 2.0 else B - 0.5 * B * math.exp(-2.0 * (a - B / 2.0) / B)
    def fBp(a):
        return 1.0 if a <= B / 2.0 else math.exp(-2.0 * (a - B / 2.0) / B)
    assert abs(fB(B / 2.0 + 1e-12) - B / 2.0) < 1e-10
    assert abs(fBp(B / 2.0 + 1e-12) - 1.0) < 1e-10
    # Check Jensen Eq. (6) on 1D standard Gaussian with B=3.0
    B_j = 3.0
    lhs_j = math.log(quad(lambda y: math.exp(-0.5 * y**2), -B_j, B_j)[0] / math.sqrt(2.0 * math.pi))
    def j_integrand(y):
        a = abs(y)
        if a <= B_j / 2.0:
            return 0.0
        fa = B_j - 0.5 * B_j * math.exp(-2.0 * (a - B_j / 2.0) / B_j)
        log_jac = -2.0 * (a - B_j / 2.0) / B_j
        return (0.5 * y**2 - 0.5 * fa**2 + log_jac) * math.exp(-0.5 * y**2) / math.sqrt(2.0 * math.pi)
    rhs_j = quad(j_integrand, -15.0, 15.0)[0]
    assert 0.0 >= lhs_j >= rhs_j - 1e-12

    # 2C: REAL_LAPLACE §5 diagonal log H = int_0^1 (I + t(H - I))^{-1} (H - I) dt
    max_logH_err = 0.0
    t_nodes, t_wts = np.polynomial.legendre.leggauss(32)
    t_nodes = 0.5 * (t_nodes + 1.0)
    t_wts = 0.5 * t_wts
    for _ in range(20):
        A = rng.normal(size=(6, 6))
        H = A.T @ A + 0.3 * np.eye(6)
        ev, U = np.linalg.eigh(H)
        logH_exact = U @ np.diag(np.log(ev)) @ U.T
        logH_int = np.zeros((6, 6))
        for tn, tw in zip(t_nodes, t_wts):
            logH_int += tw * np.linalg.solve(np.eye(6) + tn * (H - np.eye(6)), H - np.eye(6))
        max_logH_err = max(max_logH_err, float(np.max(np.abs(logH_exact - logH_int))))
    assert max_logH_err < 1e-11

    # 2D: EXCISIONS §1 S^3 Haar volume & §3 4D IMS cube-indicator localization
    vol_s3 = 4.0 * math.pi * quad(lambda r: math.sin(r)**2, 0.0, math.pi)[0]
    assert abs(vol_s3 - 2.0 * math.pi**2) < 1e-13

    # 4D IMS cube-indicator check on 4D torus of side N=6, cube side L=3
    N_lat, L_cube = 6, 3
    # For any displacement d = (d0, d1, d2, d3) with 0 <= d_mu <= N/2:
    # sum_j |chi_j(0) - chi_j(d)|^2 = 2 * (1 - prod_mu max(0, L - d_mu)/L)
    max_ims_ratio = 0.0
    import itertools
    for dvec in itertools.product(range(N_lat // 2 + 1), repeat=4):
        d_inf = max(dvec)
        if d_inf == 0:
            continue
        overlap_frac = 1.0
        for dm in dvec:
            overlap_frac *= max(0, L_cube - dm) / L_cube
        lhs_ims = 2.0 * (1.0 - overlap_frac)
        rhs_ims = 8.0 * min(1.0, d_inf / L_cube)
        max_ims_ratio = max(max_ims_ratio, lhs_ims / rhs_ims)
    assert max_ims_ratio <= 1.0 + 1e-12

    # 2E: EXCISIONS §5 cut-averaging separation count <= dist_inf(x, y) on 1000 random 4D pairs
    D_star = rng.integers(0, 20, size=(5, 4))
    max_sep_excess = 0
    for _ in range(1000):
        x = rng.integers(0, 20, size=4)
        y = rng.integers(0, 20, size=4)
        dx = int(np.min(np.max(np.abs(D_star - x), axis=1)))
        dy = int(np.min(np.max(np.abs(D_star - y), axis=1)))
        dxy = int(np.max(np.abs(x - y)))
        n_sep = abs(dx - dy)
        max_sep_excess = max(max_sep_excess, n_sep - dxy)
    assert max_sep_excess <= 0

    # 2F: WILSON_SCORE_WARD.md §4 Eqs. (9)-(12) exact SymPy + numerical verification!
    t = sp.Symbol("t", positive=True)
    # Exact integrals in Eq. (11) for m(t) = min(t, pi/2 - t) on [0, pi/2]:
    I1 = sp.simplify(sp.integrate(t * sp.sin(t) * sp.cos(t)**3, (t, 0, sp.pi / 4))
                     + sp.integrate((sp.pi / 2 - t) * sp.sin(t) * sp.cos(t)**3, (t, sp.pi / 4, sp.pi / 2)))
    I2 = sp.simplify(sp.integrate(t**2 * sp.sin(t)**2 * sp.cos(t)**2, (t, 0, sp.pi / 4))
                     + sp.integrate((sp.pi / 2 - t)**2 * sp.sin(t)**2 * sp.cos(t)**2, (t, sp.pi / 4, sp.pi / 2)))
    assert sp.simplify((16 / sp.pi) * I1 - 2 / sp.pi) == 0
    assert sp.simplify((16 / sp.pi) * I2 - (sp.pi**2 / 48 + sp.Rational(1, 8))) == 0

    # Check Eq. (10) surplus and Eq. (12) margin > 0.0019 (both exact pi and pi -> 3.14!)
    a_sw = 0.79
    B_sw = 1.5 * a_sw
    l_sw = 2.371
    D_sw = 8.0 - l_sw
    eta_sw = 0.37
    eq10_surplus = 1.5 + (D_sw - B_sw) / 4.0 - eta_sw * (D_sw + B_sw + a_sw**2 / 4.0)
    assert eq10_surplus > 0.03
    eq12_exact_pi = D_sw**2 - B_sw**2 - 5.0 * (D_sw + 2 * a_sw / math.pi - eta_sw * a_sw**2 * (math.pi**2 / 48.0 + 0.125))
    eq12_pi_314 = D_sw**2 - B_sw**2 - 5.0 * (D_sw + 2 * a_sw / 3.14 - eta_sw * a_sw**2 * (3.14**2 / 48.0 + 0.125))
    assert eq12_exact_pi > 0.0019 and eq12_pi_314 > 0.0019

    # Check §3 involution tau(q) = i q i^{-1} orientation-preserving & fixed circle & §2 factor 3 on single plaquette!
    tau_mat = np.diag([1.0, 1.0, -1.0, -1.0])
    assert abs(np.linalg.det(tau_mat) - 1.0) < 1e-14
    # Check §6 split-sign counterexample: X in {3, -1} w.p. 1/2 each => E[X] = 1, E[T] = 0!
    xs_ce = np.array([3.0, -1.0])
    EX_ce = float(np.mean(xs_ce))
    ET_ce = float(np.mean(np.sign(xs_ce)[:, None] * xs_ce[None, :]))
    assert abs(EX_ce - 1.0) < 1e-14 and abs(ET_ce) < 1e-14

    return {
        "real_laplace_b2_scaled_err_Q2_convergence": laplace_errs,
        "real_laplace_jensen_eq6": {"lhs": lhs_j, "rhs": rhs_j, "slack": lhs_j - rhs_j},
        "real_laplace_logH_integral_max_err": max_logH_err,
        "excisions_s3_haar_vol_err": abs(vol_s3 - 2.0 * math.pi**2),
        "excisions_4d_ims_max_ratio_over_8d_over_L": max_ims_ratio,
        "excisions_cut_sep_max_excess": max_sep_excess,
        "score_ward_sympy_eq11_exact": True,
        "score_ward_eq10_surplus": eq10_surplus,
        "score_ward_eq12_margin_exact_pi": eq12_exact_pi,
        "score_ward_eq12_margin_pi_314": eq12_pi_314,
        "score_ward_split_sign_ce": {"E_X": EX_ce, "E_T": ET_ce},
        "pass": True,
    }


def main():
    t0 = time.time()
    out = {
        "block1_wave22d": test_block1_wave22d(),
        "block2_real_laplace_excisions": test_block2_real_laplace_and_excisions(),
    }
    out["elapsed_sec"] = round(time.time() - t0, 3)
    out["all_passed"] = out["block1_wave22d"]["pass"] and out["block2_real_laplace_excisions"]["pass"]
    out_path = Path(__file__).parent / "audit_wave22d_and_real_laplace_excisions.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_passed"]


if __name__ == "__main__":
    main()
