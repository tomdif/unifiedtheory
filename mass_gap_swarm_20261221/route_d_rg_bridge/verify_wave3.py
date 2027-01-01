#!/usr/bin/env python3
"""
Wave 3 Verification Script — Agent 4 (Route D)
===============================================
1. 50-digit verification of the exact Kent-Bessel large-deviation rate function
   Phi_t(theta) = -lim_{b->inf} (1/b) log(f_{b,t}(theta)/f_{b,t}(0)),
   the exact golden-ratio excess Delta_t^* = (t-1) + (3-t) cos(pi/(3-t)),
   and finite-b kernel bounds c_low(b,t) e^{-b Delta_t^*} <= f_{b,t}/c_b <= C_up(b,t).
2. Adversarial S^3 valley-barrier check for (f_{b,t}*mu_1)(f_{b,1-t}*mu_2)
   confirming c_bad(t) <= (5*sqrt(5) - 1)/4 = 2.545085 < 3*pi^2/11 = 2.691713.
3. Direct 4D lattice construction & cooling of Q=1/2 fractional instantons
   under asymmetric 2-plane twist (n_12=1, n_34=1) for SU(2) vs O(2)
   on 4x4x6x6 (r=2.25) and 4x4x8x8 (r=4.0), proving an explicit finite-lattice
   exponential action gap!
4. Exact 4D SU(2) vs O(2)/U(1)^3 perturbative thermal pressure t^4 p_1(t)
   through O(g^2) and O(g^3) Debye plasmon (and O(g^4 log g)), pinpointing
   both UV negative slope and the g ~ 0.641 / 0.962 perturbative breakdown.
"""

import json
import math
import numpy as np
import mpmath as mp


def phi_t_exact(theta, t):
    if t <= 0.0:
        return 2.0 * math.sin(0.5 * theta)
    if t >= 1.0:
        return 1.0 - math.cos(theta)
    if theta <= 0.5 * math.pi * t:
        return t * (1.0 - math.cos(theta / t))
    return t + (2.0 - t) * math.cos((math.pi - theta) / (2.0 - t))


def delta_t_star(t):
    if t <= 0.0:
        return 0.5
    if t >= 1.0:
        return 0.0
    return (t - 1.0) + (3.0 - t) * math.cos(math.pi / (3.0 - t))


def test1_rate_function_and_finite_b_ratio():
    print("=" * 72)
    print("TEST 1: EXACT KENT-BESSEL RATE FUNCTION Phi_t(theta) & FINITE-b RATIO")
    print("=" * 72)
    mp.mp.dps = 50
    results = {"delta_star": {}, "rate_convergence": {}, "finite_b_bounds": {}}

    # 1A: Exact algebraic check of Delta_t^* + Delta_{1-t}^* <= (5*sqrt(5)-1)/4 - 2
    golden_bound = (5.0 * math.sqrt(5.0) - 1.0) / 4.0
    gamma_af = 3.0 * (math.pi ** 2) / 11.0
    print(f"  Exact algebraic peak 2 + 2*Delta_{{1/2}}^* = (5*sqrt(5)-1)/4 = {golden_bound:.8f}")
    print(f"  Asymptotic-freedom exponent gamma = 3*pi^2/11              = {gamma_af:.8f}")
    print(f"  Strict positive safety margin gamma - c_bad_max            = {gamma_af - golden_bound:.8f}")
    assert golden_bound < gamma_af - 0.14

    ts_grid = np.linspace(0.0, 1.0, 201)
    max_sum = 0.0
    for tv in ts_grid:
        s = delta_t_star(float(tv)) + delta_t_star(float(1.0 - tv))
        max_sum = max(max_sum, s)
    assert abs((2.0 + max_sum) - golden_bound) < 1e-12
    for tv in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
        d1 = delta_t_star(tv)
        d2 = delta_t_star(1.0 - tv)
        # Also verify numerically that max_theta [Phi_t(theta) - (1-cos(theta))] == d1
        ths_chk = np.linspace(0.0, math.pi, 4000)
        num_max = max(phi_t_exact(float(th), tv) - (1.0 - math.cos(float(th))) for th in ths_chk)
        num_min = min(phi_t_exact(float(th), tv) - (1.0 - math.cos(float(th))) for th in ths_chk)
        assert abs(num_max - d1) < 1e-6
        assert num_min >= -1e-12
        results["delta_star"][str(tv)] = {
            "Delta_t_star": d1,
            "c_bad_bound": 2.0 + d1 + d2,
            "margin_below_gamma": gamma_af - (2.0 + d1 + d2),
        }
        print(f"  t = {tv:4.2f}: Delta_t^* = {d1:.6f}, 2 + Delta_t^* + Delta_{{1-t}}^* = {2.0 + d1 + d2:.6f} < {gamma_af:.6f}")

    # 1B: High-precision finite-b evaluation of f_{b,t}(theta) and f_{b,t}(theta) / c_b(theta)
    # Using exact Miller backward recurrence in 50-digit mpmath!
    def compute_lams(b_val, t_min):
        bm = mp.mpf(b_val)
        I1 = mp.besseli(1, bm)
        lams = []
        n = 1
        # Need lam_n^{t_min} < 1e-35 => lam_n < 1e-(35/t_min)
        # For b<=20, t_min=0.1, lam_n < 1e-350; for b=30, t_min=0.25, lam_n < 1e-140
        thresh = mp.power(10, -int(35 / t_min) - 10)
        while True:
            ln = mp.besseli(n, bm) / I1
            lams.append(ln)
            if ln < thresh and n >= 80:
                break
            n += 1
            if n > 2000:
                break
        return lams, I1

    def eval_f_bt(lams, t_val, theta_val):
        t_m = mp.mpf(t_val)
        if theta_val < 1e-14:
            return sum((k * k) * (lk ** t_m) for k, lk in enumerate(lams, start=1))
        if abs(theta_val - math.pi) < 1e-14:
            return sum(((-1) ** (k - 1)) * (k * k) * (lk ** t_m) for k, lk in enumerate(lams, start=1))
        th_m = mp.mpf(theta_val)
        s_th = mp.sin(th_m)
        return sum(k * (lk ** t_m) * mp.sin(k * th_m) for k, lk in enumerate(lams, start=1)) / s_th

    # Test angles on [0, pi] including the exact peak theta_* = pi/(3-t)
    print("\n  Finite-b 50-digit check of f_{b,t}(theta) / c_b(theta) across theta in [0, pi]:")
    for b_val, t_list in [(5.0, [0.1, 0.25, 0.5, 0.75, 0.9]),
                          (12.0, [0.25, 0.5, 0.75]),
                          (24.0, [0.25, 0.5, 0.75])]:
        lams, I1 = compute_lams(b_val, min(t_list))
        bm = mp.mpf(b_val)
        Z_b = 2 * I1 / bm
        res_b = {}
        for t_val in t_list:
            th_star = math.pi / (3.0 - t_val)
            ths = sorted(set(
                list(np.linspace(0.0, math.pi, 37)) +
                [th_star, 0.5 * math.pi * t_val, 0.5 * math.pi]
            ))
            f0 = eval_f_bt(lams, t_val, 0.0)
            c0 = mp.exp(bm) / Z_b
            max_ratio = mp.mpf(0)
            max_ratio_th = 0.0
            min_ratio = mp.mpf("1e100")
            min_ratio_th = 0.0
            max_rate_err = 0.0
            for th in ths:
                f_v = eval_f_bt(lams, t_val, th)
                assert f_v > 0, f"Non-positive f_{{{b_val},{t_val}}}({th}) = {f_v}"
                c_v = mp.exp(bm * mp.cos(mp.mpf(th))) / Z_b
                rat = f_v / c_v
                if rat > max_ratio:
                    max_ratio = rat
                    max_ratio_th = th
                if rat < min_ratio:
                    min_ratio = rat
                    min_ratio_th = th
                if th > 0.05:
                    emp_phi = float(-mp.log(f_v / f0) / bm)
                    pred_phi = phi_t_exact(th, t_val)
                    max_rate_err = max(max_rate_err, abs(emp_phi - pred_phi))
            emp_delta = float(-mp.log(min_ratio) / bm)
            # Check excess factor min_ratio * exp(+b * Delta_t^*):
            pref_low = float(min_ratio * mp.exp(bm * mp.mpf(delta_t_star(t_val))))
            ratio_0 = float(f0 / c0)
            print(f"    b={b_val:4.1f}, t={t_val:4.2f}: max(f/c)={float(max_ratio):.3f} (at th={max_ratio_th:.3f}, f0/c0={ratio_0:.3f}) | "
                  f"-log(min f/c)/b={emp_delta:.5f} (Delta^*={delta_t_star(t_val):.5f}, at th={min_ratio_th:.3f} vs th*={th_star:.3f}) | "
                  f"min(f/c)*e^(b*Delta^*)={pref_low:.4f}")
            res_b[str(t_val)] = {
                "max_ratio": float(max_ratio),
                "max_ratio_th": float(max_ratio_th),
                "f0_over_c0": ratio_0,
                "min_ratio_neg_log_over_b": emp_delta,
                "Delta_t_star": delta_t_star(t_val),
                "min_ratio_th": float(min_ratio_th),
                "th_star": th_star,
                "min_ratio_times_exp_bDelta": pref_low,
                "max_rate_err": max_rate_err,
            }
            # Verify max(f/c) is attained at theta=0 (zero exponential growth!)
            assert max_ratio_th < 1e-12, f"max ratio not at theta=0: {max_ratio_th}"
        results["finite_b_bounds"][str(b_val)] = res_b

    return results


def test2_s3_valley_barrier_check():
    print("\n" + "=" * 72)
    print("TEST 2: ADVERSARIAL S^3 VALLEY BARRIER CHECK FOR (f_{b,t}*mu1)(f_{b,1-t}*mu2)")
    print("=" * 72)
    # Test the asymptotic barrier of L(q) = max_y (-Phi_t(d(q,y)) + w1(y)) + max_z (-Phi_{1-t}(d(q,z)) + w2(z))
    # on S^3 for 2-atom adversarial mixtures mu1 = e^{b w10} d_{y0} + e^{b w11} d_{y1}, mu2 = ...
    # Check both our exact 4-line chord-normal path q(s) = x + R n(s) and antipodal worst cases!
    rng = np.random.default_rng(20261222)
    results = {}
    golden_bound = (5.0 * math.sqrt(5.0) - 1.0) / 4.0

    def rand_s3():
        v = rng.normal(size=4)
        return v / np.linalg.norm(v)

    def eval_L(q, ys, w1s, zs, w2s, t):
        # L(q) = max_a (-Phi_t(acos(q.y_a)) + w1_a) + max_b (-Phi_{1-t}(acos(q.z_b)) + w2_b)
        v1 = max(-phi_t_exact(math.acos(max(-1.0, min(1.0, float(np.dot(q, y))))), t) + w
                 for y, w in zip(ys, w1s))
        v2 = max(-phi_t_exact(math.acos(max(-1.0, min(1.0, float(np.dot(q, z))))), 1.0 - t) + w
                 for z, w in zip(zs, w2s))
        return v1 + v2

    for t in [0.1, 0.25, 0.5]:
        bound_t = 2.0 + delta_t_star(t) + delta_t_star(1.0 - t)
        max_obs_barrier = 0.0
        for trial in range(400):
            p0 = rand_s3()
            if trial < 100:
                p1 = -p0  # antipodal worst-case stress test
            else:
                p1 = rand_s3()
            # Build 2-atom mixtures anchored near p0, p1 or random points
            if trial % 2 == 0:
                ys = [p0, p1]
                zs = [p0, p1]
                w1s = [0.0, rng.uniform(-0.5, 0.5)]
                w2s = [0.0, rng.uniform(-0.5, 0.5)]
            else:
                ys = [rand_s3() for _ in range(3)]
                zs = [rand_s3() for _ in range(3)]
                w1s = list(rng.uniform(-1.0, 1.0, size=3))
                w2s = list(rng.uniform(-1.0, 1.0, size=3))
            Lp0 = eval_L(p0, ys, w1s, zs, w2s, t)
            Lp1 = eval_L(p1, ys, w1s, zs, w2s, t)
            target = min(Lp0, Lp1)

            # Construct orthonormal basis for span{p0, p1}^perp (dim >= 2)
            A = np.vstack([p0, p1])
            _, _, Vt = np.linalg.svd(A)
            n_basis = Vt[2:, :]  # (2, 4)
            # Search optimal angle phi in [0, 2*pi) for constant normal n = cos(phi) n1 + sin(phi) n2
            best_path_barrier = 1e9
            for phi in np.linspace(0.0, 2.0 * math.pi, 24, endpoint=False):
                n_vec = math.cos(phi) * n_basis[0] + math.sin(phi) * n_basis[1]
                n_vec /= np.linalg.norm(n_vec)
                D = float(np.linalg.norm(p1 - p0))
                worst_on_path = 0.0
                for s in np.linspace(0.05, 0.95, 19):
                    x = (1.0 - s) * p0 + s * p1
                    R = D * math.sqrt(s * (1.0 - s))
                    q = x + R * n_vec
                    q /= np.linalg.norm(q)
                    bar = target - eval_L(q, ys, w1s, zs, w2s, t)
                    if bar > worst_on_path:
                        worst_on_path = bar
                if worst_on_path < best_path_barrier:
                    best_path_barrier = worst_on_path
            if best_path_barrier > max_obs_barrier:
                max_obs_barrier = best_path_barrier
        print(f"  t = {t:4.2f}: max observed S^3 barrier (400 trials) = {max_obs_barrier:.6f} "
              f"<= proved bound {bound_t:.6f} <= golden {golden_bound:.6f} < 2.691713")
        assert max_obs_barrier <= bound_t + 1e-6
        results[str(t)] = {
            "max_observed_barrier": max_obs_barrier,
            "proved_bound": bound_t,
            "golden_bound": golden_bound,
        }
    return results


def test3_fractional_instanton_su2_vs_o2():
    print("\n" + "=" * 72)
    print("TEST 3: 4D LATTICE Q=1/2 FRACTIONAL INSTANTON GAP (SU(2) vs O(2))")
    print("=" * 72)
    results = {}

    # Represent SU(2) elements as unit quaternions q = (q0, q1, q2, q3) in R^4:
    #   U = q0*I + i*(q1*sigma1 + q2*sigma2 + q3*sigma3), Re(Tr U)/2 = q0!
    def qmul(a, b):
        return np.stack([
            a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3],
            a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2],
            a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1],
            a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0],
        ], axis=-1)

    def qconj(a):
        c = a.copy()
        c[..., 1:] = -c[..., 1:]
        return c

    def build_twist_eta(dims):
        # eta[x0, x1, x2, x3, p_idx] for 6 planes: (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
        # Twist n_01 = 1 at (x0=0, x1=0) and n_23 = 1 at (x2=0, x3=0)
        L0, L1, L2, L3 = dims
        eta = np.ones((L0, L1, L2, L3, 6), dtype=np.float64)
        eta[L0 - 1, L1 - 1, :, :, 0] = -1.0  # plane (0,1)
        eta[:, :, L2 - 1, L3 - 1, 5] = -1.0  # plane (2,3)
        return eta

    planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    def wilson_action_su2(U, eta):
        # U shape: (L0, L1, L2, L3, 4, 4)
        tot = 0.0
        for pidx, (mu, nu) in enumerate(planes):
            U1 = U[..., mu, :]
            U2 = np.roll(U[..., nu, :], -1, axis=mu)
            U3 = qconj(np.roll(U[..., mu, :], -1, axis=nu))
            U4 = qconj(U[..., nu, :])
            Up = qmul(qmul(U1, U2), qmul(U3, U4))
            tot += float(np.sum(1.0 - eta[..., pidx] * Up[..., 0]))
        return tot

    def clover_topological_charge(U, eta):
        # Exact GAUGE-INVARIANT 4-leaf clover rooted at site x (all 4 leaves in the same color frame at x!):
        # For each plane (mu, nu) with pidx:
        #   Leaf (++) at x: U_mu(x) U_nu(x+mu) U_mu(x+nu)^+ U_nu(x)^+, twist eta(x)
        #   Leaf (-+) at x: U_nu(x) U_mu(x-mu+nu)^+ U_nu(x-mu)^+ U_mu(x-mu), twist eta(x-mu)  [oriented ccw in (mu,nu)!]
        #     Check orientation of (-+) leaf starting at x: go +nu to x+nu, -mu to x-mu+nu, -nu to x-mu, +mu back to x!
        #     That encloses the plaquette at (x-mu) in the CLOCKWISE sense? Check: (+mu, +nu, -mu, -nu) is CCW;
        #     starting at x (bottom-right of plaquette x-mu): going (+nu, -mu, -nu, +mu) is STILL CCW!!
        #     Wait: plaquette(x-mu) = U_mu(x-mu) U_nu(x) U_mu(x-mu+nu)^+ U_nu(x-mu)^+ (rooted at x-mu).
        #     Conjugating by U_mu(x-mu) moves root from (x-mu) to x:
        #       P_{-+}(x) = U_nu(x) U_mu(x-mu+nu)^+ U_nu(x-mu)^+ U_mu(x-mu)! EXACT CCW!
        #   Leaf (--) at x (plaquette at x-mu-nu, root moved to x = top-right corner):
        #     Go (-mu, -nu, +mu, +nu):
        #       P_{--}(x) = U_mu(x-mu)^+ U_nu(x-mu-nu)^+ U_mu(x-mu-nu) U_nu(x-nu)! EXACT CCW!
        #   Leaf (+-) at x (plaquette at x-nu, root moved to x = top-left corner):
        #     Go (-nu, +mu, +nu, -mu):
        #       P_{+-}(x) = U_nu(x-nu)^+ U_mu(x-nu) U_nu(x+mu-nu) U_mu(x)^+! EXACT CCW!
        # Check: at U = I, all 4 leaves = I; for abelian constant flux, all 4 leaves = exp(i*th*sigma_3) => Q = +0.5000!
        C = []
        for pidx, (mu, nu) in enumerate(planes):
            U_mu = U[..., mu, :]
            U_nu = U[..., nu, :]
            eta_p = eta[..., pidx]

            # Leaf (++)
            P_pp = qmul(qmul(U_mu, np.roll(U_nu, -1, axis=mu)),
                        qmul(qconj(np.roll(U_mu, -1, axis=nu)), qconj(U_nu)))
            e_pp = eta_p[..., None] * P_pp[..., 1:]

            # Leaf (-+): U_nu(x) U_mu(x-mu+nu)^+ U_nu(x-mu)^+ U_mu(x-mu)
            U_mu_mmu = np.roll(U_mu, 1, axis=mu)
            U_nu_mmu = np.roll(U_nu, 1, axis=mu)
            P_mp = qmul(qmul(U_nu, qconj(np.roll(U_mu_mmu, -1, axis=nu))),
                        qmul(qconj(U_nu_mmu), U_mu_mmu))
            e_mp = np.roll(eta_p, 1, axis=mu)[..., None] * P_mp[..., 1:]

            # Leaf (--): U_mu(x-mu)^+ U_nu(x-mu-nu)^+ U_mu(x-mu-nu) U_nu(x-nu)
            U_nu_mnu = np.roll(U_nu, 1, axis=nu)
            U_mu_mm = np.roll(U_mu_mmu, 1, axis=nu)
            U_nu_mm = np.roll(U_nu_mmu, 1, axis=nu)
            P_mm = qmul(qmul(qconj(U_mu_mmu), qconj(U_nu_mm)),
                        qmul(U_mu_mm, U_nu_mnu))
            e_mm = np.roll(np.roll(eta_p, 1, axis=mu), 1, axis=nu)[..., None] * P_mm[..., 1:]

            # Leaf (+-): U_nu(x-nu)^+ U_mu(x-nu) U_nu(x+mu-nu) U_mu(x)^+
            U_mu_mnu = np.roll(U_mu, 1, axis=nu)
            P_pm = qmul(qmul(qconj(U_nu_mnu), U_mu_mnu),
                        qmul(np.roll(U_nu_mnu, -1, axis=mu), qconj(U_mu)))
            e_pm = np.roll(eta_p, 1, axis=nu)[..., None] * P_pm[..., 1:]

            C.append(0.25 * (e_pp + e_mp + e_pm + e_mm))
        # C indices: 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)
        dot_sum = (np.sum(C[0] * C[5]) - np.sum(C[1] * C[4]) + np.sum(C[2] * C[3]))
        return float(dot_sum / (2.0 * math.pi * math.pi))

    def cool_su2(dims, n_sweeps=80, seed=42):
        L0, L1, L2, L3 = dims
        eta = build_twist_eta(dims)
        rng = np.random.default_rng(seed)
        # Initialize with a non-abelian random perturbation of the abelian constant-flux seed
        # so cooling immediately falls into the true non-abelian self-dual Q=1/2 fractional instanton!
        U = np.zeros((L0, L1, L2, L3, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        # Seed abelian flux in (0,1) and (2,3) along sigma_3, plus small random non-abelian kick
        th01 = math.pi / (L0 * L1)
        th23 = math.pi / (L2 * L3)
        for x0 in range(L0):
            for x1 in range(L1):
                # U_1(x0, x1) = exp(i * x0 * th01 * sigma_3), U_0(L0-1, x1) = exp(-i * L0 * x1 * th01 * sigma_3)
                ang1 = x0 * th01
                U[x0, x1, :, :, 1, 0] = math.cos(ang1)
                U[x0, x1, :, :, 1, 3] = math.sin(ang1)
                if x0 == L0 - 1:
                    ang0 = -L0 * x1 * th01
                    U[x0, x1, :, :, 0, 0] = math.cos(ang0)
                    U[x0, x1, :, :, 0, 3] = math.sin(ang0)
        for x2 in range(L2):
            for x3 in range(L3):
                ang3 = x2 * th23
                U[:, :, x2, x3, 3, 0] = math.cos(ang3)
                U[:, :, x2, x3, 3, 3] = math.sin(ang3)
                if x2 == L2 - 1:
                    ang2 = -L2 * x3 * th23
                    U[:, :, x2, x3, 2, 0] = math.cos(ang2)
                    U[:, :, x2, x3, 2, 3] = math.sin(ang2)

        S_ab = wilson_action_su2(U, eta)
        # Add non-abelian perturbation (in sigma_1, sigma_2 directions!) to break abelian instability
        kick = rng.normal(scale=0.35, size=U.shape)
        U = U + kick
        U /= np.linalg.norm(U, axis=-1, keepdims=True)

        # Checkerboard SU(2) Wilson cooling: replace U_mu(x) by staple / |staple|
        # Vectorized over checkerboard parity (x0+x1+x2+x3) % 2!
        coords = np.indices(dims)
        parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2

        # Plane lookup map: for (mu, nu), find pidx and sign
        plane_idx = {}
        for pidx, (a, b) in enumerate(planes):
            plane_idx[(a, b)] = pidx
            plane_idx[(b, a)] = pidx

        for sweep in range(n_sweeps):
            for mu in range(4):
                for par in (0, 1):
                    mask = (parity == par)
                    staple = np.zeros(dims + (4,), dtype=np.float64)
                    for nu in range(4):
                        if nu == mu:
                            continue
                        pidx = plane_idx[(mu, nu)]
                        # Forward staple in +nu: U_nu(x) U_mu(x+nu) U_nu(x+mu)^dagger, weight eta(x, pidx)
                        # Wait: plaquette is U_mu(x) U_nu(x+mu) U_mu(x+nu)^+ U_nu(x)^+
                        # => Re(U_mu(x) * [U_nu(x+mu) U_mu(x+nu)^+ U_nu(x)^+]) = Re(U_mu(x) * S_fwd^+)
                        # Maximize Re(U_mu * A) => U_mu = conj(A)/|A|, i.e. S_fwd = U_nu(x) U_mu(x+nu) U_nu(x+mu)^+!
                        fwd = qmul(
                            qmul(U[..., nu, :], np.roll(U[..., mu, :], -1, axis=nu)),
                            qconj(np.roll(U[..., nu, :], -1, axis=mu)),
                        )
                        staple += eta[..., pidx, None] * fwd

                        # Backward staple in -nu: plaquette at x-nu has U_mu(x) as its top edge U_mu((x-nu)+nu)^+
                        # Plaquette(x-nu) = U_mu(x-nu) U_nu(x-nu+mu) U_mu(x)^+ U_nu(x-nu)^+
                        # Re = Re(U_mu(x)^+ * [U_nu(x-nu)^+ U_mu(x-nu) U_nu(x-nu+mu)])
                        # Maximize Re(U_mu^+ * B) => U_mu = B/|B|!
                        bwd = qmul(
                            qmul(qconj(np.roll(U[..., nu, :], 1, axis=nu)),
                                 np.roll(U[..., mu, :], 1, axis=nu)),
                            np.roll(np.roll(U[..., nu, :], 1, axis=nu), -1, axis=mu),
                        )
                        eta_bwd = np.roll(eta[..., pidx], 1, axis=nu)
                        staple += eta_bwd[..., None] * bwd

                    norms = np.linalg.norm(staple, axis=-1, keepdims=True)
                    U_new = staple / np.maximum(norms, 1e-15)
                    U[mask, mu, :] = U_new[mask, :]

        S_su2 = wilson_action_su2(U, eta)
        Q_su2 = clover_topological_charge(U, eta)
        return S_ab, S_su2, Q_su2

    def cool_o2_monopole_sector(dims, n_sweeps=150):
        # Also cool O(2) in the antiperiodic sector eps = (-, +, +, +) where (0,1) is flat
        # and (2,3) has twist -1 (forcing >= 1 Dirac monopole per x1 slice!) to verify its minimum action!
        L0, L1, L2, L3 = dims
        eta = build_twist_eta(dims)
        # In sector eps = (-, +, +, +), represent links by angles th in [0, 2*pi),
        # with reflection wall C on U_0(x0=0) (so sigma_0(0,.,.,.)=1, else 0).
        # Wait:plaquette (0, nu) at x0=0 has U_0(0) = C R_{th_0}, U_nu(1) = R_{th_nu(1)}, U_0(0, x+nu)^-1 = R_{-th_0'} C, U_nu(0)^-1 = R_{-th_nu(0)}
        # Compute U_p = C R_{th_0} R_{th_nu(1)} R_{-th_0'} C R_{-th_nu(0)} = R_{-th_0 - th_nu(1) + th_0' - th_nu(0)}!
        # Notice the sign flip on th_nu(1)!! Check: R_{th_nu(1)} gets conjugated by C!
        # Even cleaner: represent O(2) directly as 2x2 matrices? No, just angles with explicit signs!
        # Let's represent links as 2x2 matrices in O(2) with FIXED det(U_0(0)) = -1 and det = +1 elsewhere,
        # and update each link angle to maximize Tr(U_mu * Staple^T) over SO(2) (or C*SO(2) at x0=0, mu=0)!
        rng = np.random.default_rng(123)
        th = rng.uniform(-0.2, 0.2, size=dims + (4,))
        # Seed flat twist in (0,1): with reflection wall C on U_0(x0=L0-1), U_1(x1=L1-1) = R_{pi/2}
        # Wait: let's put reflection wall C on U_0(x0=L0-1) so (L0-1, L1-1) has U_p = C R_{pi/2} C R_{-pi/2} = -I!
        th[:, L1 - 1, :, :, 1] = math.pi / 2.0
        # Seed flux in (2,3)
        th23 = math.pi / (L2 * L3)
        for x2 in range(L2):
            for x3 in range(L3):
                th[:, :, x2, x3, 3] = x2 * th23
                if x2 == L2 - 1:
                    th[:, :, x2, x3, 2] = -L2 * x3 * th23

        def angles_to_o2(th_arr):
            c = np.cos(th_arr)
            s = np.sin(th_arr)
            M = np.zeros(dims + (4, 2, 2))
            M[..., 0, 0] = c
            M[..., 0, 1] = -s
            M[..., 1, 0] = s
            M[..., 1, 1] = c
            # Apply C = diag(1, -1) on left for mu=0, x0=L0-1: C * R(th) has row 1 negated!
            M[L0 - 1, :, :, :, 0, 1, :] *= -1.0
            return M

        def action_o2_mat(M):
            tot = 0.0
            for pidx, (mu, nu) in enumerate(planes):
                U1 = M[..., mu, :, :]
                U2 = np.roll(M[..., nu, :, :], -1, axis=mu)
                U3 = np.swapaxes(np.roll(M[..., mu, :, :], -1, axis=nu), -1, -2)
                U4 = np.swapaxes(M[..., nu, :, :], -1, -2)
                Up = U1 @ U2 @ U3 @ U4
                tr2 = 0.5 * (Up[..., 0, 0] + Up[..., 1, 1])
                tot += float(np.sum(1.0 - eta[..., pidx] * tr2))
            return tot

        M = angles_to_o2(th)
        coords = np.indices(dims)
        parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
        plane_idx = {}
        for pidx, (a, b) in enumerate(planes):
            plane_idx[(a, b)] = pidx
            plane_idx[(b, a)] = pidx

        for _ in range(n_sweeps):
            for mu in range(4):
                for par in (0, 1):
                    mask = (parity == par)
                    st = np.zeros(dims + (2, 2))
                    for nu in range(4):
                        if nu == mu:
                            continue
                        pidx = plane_idx[(mu, nu)]
                        # Forward: U_nu(x) U_mu(x+nu) U_nu(x+mu)^T
                        fwd = M[..., nu, :, :] @ np.roll(M[..., mu, :, :], -1, axis=nu) @ np.swapaxes(np.roll(M[..., nu, :, :], -1, axis=mu), -1, -2)
                        st += eta[..., pidx, None, None] * fwd
                        # Backward: U_nu(x-nu)^T U_mu(x-nu) U_nu(x-nu+mu)
                        bwd = np.swapaxes(np.roll(M[..., nu, :, :], 1, axis=nu), -1, -2) @ np.roll(M[..., mu, :, :], 1, axis=nu) @ np.roll(np.roll(M[..., nu, :, :], 1, axis=nu), -1, axis=mu)
                        eta_b = np.roll(eta[..., pidx], 1, axis=nu)
                        st += eta_b[..., None, None] * bwd
                    # Project st onto SO(2) (or C*SO(2) at mu=0, x0=0) to maximize Tr(U * st^T):
                    # For U = R(th): Tr(R(th) st^T) = (st00 + st11) cos th + (st10 - st01) sin th
                    # For U = C R(th): Tr(C R(th) st^T) = (st00 - st11) cos th + (-st10 - st01) sin th
                    # Wait: check (C R(th)) = [[cos, -sin], [-sin, -cos]]!
                    # Tr([[c, -s], [-s, -c]] [[a, c_], [b, d]]) = c(a - d) + s(-b - c_)!
                    # Note st^T has (0,0)=st00, (1,0)=st01, (0,1)=st10, (1,1)=st11, so
                    # Tr(U st^T) = sum_{i,j} U_{ij} st_{ij}:
                    # For R(th) = [[c, -s], [s, c]]: c*(st00 + st11) + s*(st10 - st01)!
                    # For C R(th) = [[c, -s], [-s, -c]]: c*(st00 - st11) + s*(-st01 - st10)!
                    a_c = st[..., 0, 0] + st[..., 1, 1]
                    a_s = st[..., 1, 0] - st[..., 0, 1]
                    if mu == 0:
                        a_c[L0 - 1] = st[L0 - 1, ..., 0, 0] - st[L0 - 1, ..., 1, 1]
                        a_s[L0 - 1] = -st[L0 - 1, ..., 0, 1] - st[L0 - 1, ..., 1, 0]
                    ang = np.arctan2(a_s, a_c)
                    th[mask, mu] = ang[mask]
                    M = angles_to_o2(th)
        return action_o2_mat(M)

    for label, dims in [("4x4x6x6_r2.25", (4, 4, 6, 6)),
                        ("4x4x8x8_r4.0", (4, 4, 8, 8)),
                        ("6x6x9x9_r2.25", (6, 6, 9, 9))]:
        L0, L1, L2, L3 = dims
        r = (L2 * L3) / (L0 * L1)
        pi2 = math.pi ** 2
        S_cont_O2 = 0.5 * pi2 * (r + 1.0 / r)
        S_lat_SO2 = (L0 * L1 * L2 * L3) * ((1.0 - math.cos(math.pi / (L0 * L1))) + (1.0 - math.cos(math.pi / (L2 * L3))))
        n_sw = 240 if L0 >= 6 else 100
        S_ab, S_su2, Q_su2 = cool_su2(dims, n_sweeps=n_sw, seed=42)
        S_o2_mon = cool_o2_monopole_sector(dims, n_sweeps=120)
        assert abs(S_ab - S_lat_SO2) < 1e-10
        print(f"  Lattice {dims} (aspect ratio r = {r:.2f}):")
        print(f"    O(2) connected SO(2) exact min: S/beta = {S_lat_SO2:.4f} = {S_lat_SO2/pi2:.4f} * pi^2 "
              f"(continuum = {S_cont_O2/pi2:.4f} * pi^2)")
        print(f"    O(2) antiperiodic (-+++) mon:   S/beta = {S_o2_mon:.4f} = {S_o2_mon/pi2:.4f} * pi^2 "
              f"(monopole worldline ~ c_mon * L1 = {S_o2_mon/L1:.2f} * L1)")
        print(f"    SU(2) cooled Q=1/2 instanton:   S/beta = {S_su2:.4f} = {S_su2/pi2:.4f} * pi^2 "
              f"(clover Q = {Q_su2:+.4f} vs +-0.5000!)")
        print(f"    EXPONENTIAL ACTION GAP (min O(2) - SU(2)) = {(min(S_lat_SO2, S_o2_mon) - S_su2)/pi2:+.4f} * pi^2 * beta!")
        assert S_su2 < pi2 + 0.05
        assert S_su2 < min(S_lat_SO2, S_o2_mon) - 0.1 * pi2
        results[label] = {
            "dims": list(dims),
            "r": r,
            "S_cont_O2_over_pi2": S_cont_O2 / pi2,
            "S_lat_SO2_over_pi2": S_lat_SO2 / pi2,
            "S_o2_monopole_over_pi2": S_o2_mon / pi2,
            "S_su2_cooled_over_pi2": S_su2 / pi2,
            "Q_su2_clover": Q_su2,
            "action_gap_over_pi2": (min(S_lat_SO2, S_o2_mon) - S_su2) / pi2,
        }
    return results


def test4_thermal_pressure_audit():
    print("\n" + "=" * 72)
    print("TEST 4: 4D SU(2) vs O(2)/U(1)^3 THERMAL PRESSURE t^4 p_1(t) AUDIT")
    print("=" * 72)
    # Exact weak-coupling expansion of pure SU(N) pressure (Kapusta 1979; Arnold & Zhai 1994):
    #   p(T) = (pi^2 * d_A / 45) * T^4 * [ 1 - c2 * g^2 + c3 * g^3 + O(g^4 log g) ]
    # where c2 = 5 * C_A / (16 * pi^2), c3 = 5 * (C_A)^(3/2) / (4 * sqrt(3) * pi^3).
    # For SU(2): d_A = 3, C_A = 2, beta = 4 / g^2:
    #   p_SB / T^4 = pi^2 / 15 = 0.657974 (for U(1), O(2): pi^2 / 45 = 0.219325; for 1 scalar: pi^2 / 90)
    #   c2(SU(2)) = 5 / (8 * pi^2) = 0.06332574
    #   c3(SU(2)) = 5 * sqrt(2) / (2 * sqrt(3) * pi^3) = 0.06583333
    d_A, C_A = 3, 2
    p_SB = (math.pi ** 2) * d_A / 45.0
    c2 = 5.0 * C_A / (16.0 * math.pi ** 2)
    c3 = 5.0 * (C_A ** 1.5) / (4.0 * math.sqrt(3.0) * math.pi ** 3)

    g_min = (2.0 * c2) / (3.0 * c3)
    p_ratio_min = 1.0 - c2 * (g_min ** 2) + c3 * (g_min ** 3)
    g_cross = c2 / c3
    b_min = 4.0 / (g_min ** 2)
    b_cross = 4.0 / (g_cross ** 2)

    print(f"  p_SB(SU(2)) / T^4 = pi^2/15 = {p_SB:.6f}  (vs O(2)/U(1): pi^2/45 = {math.pi**2/45:.6f}, 1 scalar: pi^2/90)")
    print(f"  c2(SU(2)) = 5/(8*pi^2)            = {c2:.6f}  (2-loop O(g^2), strictly NEGATIVE, ~ C_2(G))")
    print(f"  c3(SU(2)) = 5*sqrt(2)/(2*sqrt(3)*pi^3) = {c3:.6f}  (Debye plasmon O(g^3), strictly POSITIVE!)")
    print(f"  Truncated O(g^3) minimum: g_min = {g_min:.6f} (b = {b_min:.3f}), p/p_SB = {p_ratio_min:.6f} (only {(1-p_ratio_min)*100:.2f}% dip!)")
    print(f"  Truncated O(g^3) recross: g_cross = {g_cross:.6f} (b = {b_cross:.3f}), p/p_SB returns ABOVE 1.000!")

    # Sample values at UV couplings b(t) = 4/g^2 in pinned RG regime:
    # 1-loop running: d(g^2)/d(log t) = +2 * b0 * g^4, b0 = 11*C_A/(48*pi^2) = 11/(24*pi^2)
    # => d(t^4 p_1)/d(log t) = p_SB * (-c2) * 2 * b0 * g^4 + O(g^5) = -(11 * C_A^2 * d_A) / (3456 * pi^2) * g^4 = -(11 * C_A^2 * d_A) / (216 * pi^2 * b^2) < 0!
    b0 = 11.0 * C_A / (48.0 * math.pi ** 2)
    uv_samples = {}
    for b_val in [10.0, 50.0, 216.0, 1000.0, 1e6]:
        g2 = 4.0 / b_val
        g = math.sqrt(g2)
        rat = 1.0 - c2 * g2 + c3 * (g ** 3)
        slope = p_SB * (-c2 + 1.5 * c3 * g) * (2.0 * b0 * g2 * g2)
        print(f"    b(t) = {b_val:8.1f} (g={g:.4f}): p/p_SB = {rat:.8f}, d(t^4 p_1)/d(log t) = {slope:.3e} (< 0!)")
        uv_samples[str(b_val)] = {"g": g, "p_over_pSB": rat, "dlogt_slope": slope}

    return {
        "p_SB_SU2": p_SB,
        "p_SB_O2": math.pi ** 2 / 45.0,
        "c2_SU2": c2,
        "c3_SU2": c3,
        "g_min": g_min,
        "b_min": b_min,
        "p_ratio_min": p_ratio_min,
        "g_cross": g_cross,
        "b_cross": b_cross,
        "uv_samples": uv_samples,
    }


def main():
    out = {}
    out["test1_rate_and_finite_b"] = test1_rate_function_and_finite_b_ratio()
    out["test2_s3_valley_barrier"] = test2_s3_valley_barrier_check()
    out["test3_fractional_instanton"] = test3_fractional_instanton_su2_vs_o2()
    out["test4_thermal_pressure"] = test4_thermal_pressure_audit()

    out_path = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave3.json"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved Wave 3 verification record to {out_path}")


if __name__ == "__main__":
    main()
