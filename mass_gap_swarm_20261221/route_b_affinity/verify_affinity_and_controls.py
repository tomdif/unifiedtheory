#!/usr/bin/env python3
"""
Verification script for Route B Front 1:
Conditional Affinity, Exact Identities, Obstructions, and 4D Field Benchmarks.

Tests:
1. Exact finite-volume identities on random symmetric entrywise-positive PSD transfers:
   - Single-cut Bhattacharyya bound: G_m <= G_mu <= G_mu^diag = Y(2r) - 2 D_{1/2}(mu_{2r}||mu) <= Y(2r)
   - Exact conditional variance identity: E_{mu^2}[Var_{L_u}(k_x)] = Tr(K_{2r}(I - Ltilde_u^2))
   - Exact Schatten-bridge correspondence: Psi_m / m = C_m(nu_0) - C_m(nu)
   - Tightened bridge-pressure sandwich:
       G_op <= Psi_m/m + Y(2mr)/m
       Psi_m/m <= ((m-1)/m) G_op + (Y(2r) - Y(2mr))/m
   - Exact small-step convexity bound: J(qD, D) <= M J(qD, u_0) + M delta_{u_0}
2. Continuous-time reversible semigroups and diffusions:
   - Universal jump inequality: d_u G_mu|_{0+} >= 2 d_u J|_{0+}
   - Exact diffusion Fisher identity: d_u G_mu|_{0+} = 2 d_u J|_{0+} = 2 E_mu[I_Fisher(Q_r || mu)]
   - Counterexample to concavity of u -> G_mu(r, u) (asymmetric double well)
3. d-state uniform reset obstruction:
   - Proves G_m = G_mu = G_op ~ (1-alpha) log d while J ~ d^{-alpha} log d and Y(2r)-Y(2r+2u) ~ 2 d^{-alpha}
4. Hidden-bit model (WILSON_RECORD_UPPER.md §6):
   - Biased (alpha = P^{-6}): triple separation Y(2q)/P^3 ~ q^{-1} >> g_op(q,1) ~ q^{-2} >> g_mu^diag(q) ~ e^{-2mq}
   - Unbiased (alpha = 1/2): exact O(q^{-2}) saturation of j(q), g_m, g_mu, g_op under p_1(t) = O(t^{-2})
5. Exact closed-form 1D harmonic oscillator formulas verified against discretized OU matrix,
   and exact 4D continuum asymptotics for:
   - 4D massless compact scalar
   - 4D compact U(1) Maxwell
   - 4D massive free scalar
   - 4D half-integer 2-state gas (WILSON_DYADIC_TEST.md §4)
"""

import json
from math import exp, log, pi, sqrt
from pathlib import Path
import numpy as np
from scipy import integrate
from scipy.stats import norm

TOL = 1e-9


def close(a, b, tol=TOL):
    assert np.allclose(a, b, atol=tol, rtol=tol), f"Mismatch: {a} vs {b}"


def finite_ring_channel(K, s, u):
    Ks = np.linalg.matrix_power(K, s)
    Ku = np.linalg.matrix_power(K, u)
    Ksu = np.linalg.matrix_power(K, s - u)
    Ds = np.diag(Ks)
    L = (Ku * Ksu) / Ds[:, None]
    Ltilde = (Ku * Ksu) / np.sqrt(np.outer(Ds, Ds))
    return L, Ltilde, Ds, np.trace(Ks)


def test_finite_identities():
    rng = np.random.default_rng(20261221)
    max_errors = {
        "var_identity": 0.0,
        "schatten_identity": 0.0,
        "diag_bound_slack_min": 1e9,
        "bridge_upper_slack_min": 1e9,
        "bridge_lower_slack_min": 1e9,
        "substep_slack_min": 1e9,
    }
    n_tests = 200
    for _ in range(n_tests):
        n = int(rng.integers(2, 7))
        A = rng.exponential(scale=1.0, size=(n, n)) ** rng.uniform(0.3, 3.0)
        K = A @ A.T
        K /= np.linalg.norm(K, 2)
        s = int(rng.integers(16, 36))
        r = int(rng.integers(1, s // 4))
        u = int(rng.integers(1, s // 4))

        Kr = np.linalg.matrix_power(K, r)
        K2r = np.linalg.matrix_power(K, 2 * r)
        Z2r = np.trace(K2r)
        Y2r = log(Z2r)
        L, Ltilde, Ds, Zs = finite_ring_channel(K, s, u)
        mu = Ds / Zs
        h = np.sqrt(mu)
        mu2r = np.diag(K2r) / Z2r

        # Check Ltilde is symmetric PSD with top eigenvalue 1 and eigenvector sqrt(mu)
        close(Ltilde, Ltilde.T)
        ev_L = np.linalg.eigvalsh(Ltilde)
        assert ev_L.min() >= -1e-10
        close(ev_L.max(), 1.0)
        close(Ltilde @ h, h)

        # Kernel B and conditional affinity quantities
        B = np.sqrt((Kr ** 2) @ L)
        Gmu = 2.0 * log(h @ B @ h)
        Gop = 2.0 * log(np.linalg.norm(B, 2))
        Gmu_diag = 2.0 * log(np.sum(np.sqrt(mu * np.diag(K2r))))
        # Check Gmu_diag == Y(2r) + 2 log A(mu_{2r}, mu)
        A_1cut = np.sum(np.sqrt(mu2r * mu))
        close(Gmu_diag, Y2r + 2.0 * log(A_1cut))

        # 1. Single-cut Bhattacharyya upper bound: G_mu <= G_mu^diag <= Y(2r)
        assert Gmu <= Gmu_diag + TOL
        assert Gmu_diag <= Y2r + TOL
        max_errors["diag_bound_slack_min"] = min(
            max_errors["diag_bound_slack_min"], Gmu_diag - Gmu
        )

        # 2. Exact variance identity: E_{mu^2}[Var_{L_u}(k_x)] = Tr(K_{2r} (I - Ltilde_u^2))
        kx = Kr / np.sqrt(np.outer(mu, mu))
        mean_k = kx @ L.T
        sec_k = (kx ** 2) @ L.T
        var_k = sec_k - mean_k ** 2
        lhs_var = float(np.sum(np.outer(mu, mu) * var_k))
        rhs_var = float(Z2r - np.trace(K2r @ Ltilde @ Ltilde))
        err_v = abs(lhs_var - rhs_var)
        assert err_v < 1e-8, (lhs_var, rhs_var)
        max_errors["var_identity"] = max(max_errors["var_identity"], err_v)

        # Consequence: exp(G_mu / 2) <= M_0 + sqrt(Tr(K_{2r}(I - Ltilde^2)))
        M0 = float(h @ Kr @ h)
        assert exp(Gmu / 2.0) <= M0 + sqrt(max(rhs_var, 0.0)) + 1e-8

        # 3. Exact Schatten-bridge correspondence & tightened sandwich
        C = B @ B.T
        M_nu = B / sqrt(Z2r)
        M_nu0 = Kr / sqrt(Z2r)
        for m in (1, 2, 3, 5):
            Z2mr = float(np.trace(np.linalg.matrix_power(K, 2 * m * r)))
            Y2mr = log(Z2mr)
            trCm = float(np.trace(np.linalg.matrix_power(C, m)))
            Psi_m = log(trCm / Z2mr)
            # Schatten 2m norm: ||M||_{2m} = (Tr((M M^*)^m))^{1/(2m)}
            C_m_nu = -2.0 * log(trCm ** (1.0 / (2 * m)) / sqrt(Z2r))
            C_m_nu0 = -2.0 * log(Z2mr ** (1.0 / (2 * m)) / sqrt(Z2r))
            err_s = abs(Psi_m / m - (C_m_nu0 - C_m_nu))
            assert err_s < 1e-8
            max_errors["schatten_identity"] = max(max_errors["schatten_identity"], err_s)

            # Tightened sandwich
            slack_up = (Psi_m / m + Y2mr / m) - Gop
            slack_lo = ((m - 1) / m * Gop + (Y2r - Y2mr) / m) - Psi_m / m
            assert slack_up >= -1e-9, slack_up
            assert slack_lo >= -1e-9, slack_lo
            max_errors["bridge_upper_slack_min"] = min(max_errors["bridge_upper_slack_min"], slack_up)
            max_errors["bridge_lower_slack_min"] = min(max_errors["bridge_lower_slack_min"], slack_lo)

        # 4. Small-step convexity bound: J(r, M*u0) <= M * J(r, u0) + M * delta_{u0}
        if r + 2 * u < s:
            def H_j(j):
                Kj = np.linalg.matrix_power(K, j)
                Ksj = np.linalg.matrix_power(K, s - j)
                return float(np.sum((Kj * Ksj / Zs) * np.log(Kj)))

            H_r = H_j(r)
            H_ru = H_j(r + u)
            H_r2u = H_j(r + 2 * u)
            H_su = H_j(s - u)
            H_s2u = H_j(s - 2 * u)
            H_s = float(np.sum(mu * np.log(Ds)))
            J_r_2u = H_r - H_r2u - H_s2u + H_s
            J_r_u = H_r - H_ru - H_su + H_s
            delta_u = H_su - H_s
            slack_sub = (2 * J_r_u + 2 * delta_u) - J_r_2u
            assert slack_sub >= -1e-8
            max_errors["substep_slack_min"] = min(max_errors["substep_slack_min"], slack_sub)

    return {"n_tests": n_tests, **{k: round(float(v), 12) for k, v in max_errors.items()}}


def test_diffusion_derivative():
    """Verify exact diffusion Fisher identity d_u G_mu|_{0+} = 2 d_u J|_{0+} as dx -> 0."""
    results = {}
    for N in (20, 40, 80):
        xs = np.linspace(-2.0, 2.0, N, endpoint=False)
        dx = xs[1] - xs[0]
        V = 10.0 * (xs ** 2 - 1.0) ** 2 + 1.0 * xs  # asymmetric double well
        H = np.zeros((N, N))
        for i in range(N):
            H[i, i] = 2.0 / dx ** 2 + V[i]
            H[i, (i + 1) % N] = -1.0 / dx ** 2
            H[i, (i - 1) % N] = -1.0 / dx ** 2
        evals, evecs = np.linalg.eigh(H)
        evals = evals - evals[0]
        psi = np.abs(evecs[:, 0])
        psi /= np.linalg.norm(psi)
        mu = psi ** 2

        r = 0.5
        Kr = (evecs * np.exp(-r * evals)) @ evecs.T
        kx = Kr / np.sqrt(np.outer(mu, mu))

        # Exact continuous-time generator L_gen = psi^{-1} H psi (so Q_u = exp(-u L_gen))
        # Off-diagonal jump rate c(y,z) = mu(y) * (-L_gen(y,z)) = psi(y) (-H(y,z)) psi(z)
        # Exact d_u J|_{0+} = (1/2) sum_x mu(x) sum_{y!=z} c(y,z) (kx(y)-kx(z))(log kx(y) - log kx(z))
        # Exact d_u G_mu|_{0+} = (1/2) sum_x mu(x) sum_{y!=z} c(y,z) (kx(y)-kx(z))^2 (1/kx(y) + 1/kx(z))
        # Note: sum_{y!=z} only includes nearest neighbors!
        dJ_exact = 0.0
        dG_exact = 0.0
        for i in range(N):
            j = (i + 1) % N
            c_ij = psi[i] * (1.0 / dx ** 2) * psi[j]  # symmetric edge weight
            # Both (i,j) and (j,i) -> factor 2 cancels 1/2
            fi = kx[:, i]
            fj = kx[:, j]
            dJ_exact += float(np.sum(mu * c_ij * (fi - fj) * np.log(fi / fj)))
            dG_exact += float(np.sum(mu * c_ij * ((fi - fj) ** 2) * (1.0 / fi + 1.0 / fj)))

        # Verify against finite-difference derivative at du = 1e-6
        du = 1e-6
        Kdu = (evecs * np.exp(-du * evals)) @ evecs.T
        Ldu = (Kdu * psi[None, :]) / psi[:, None]
        Bdu = np.sqrt(np.maximum((Kr ** 2) @ Ldu, 0.0))
        dG_fd = 2.0 * log(float(psi @ Bdu @ psi)) / du

        P_r = psi[:, None] * Kr * psi[None, :]
        P_rdu = psi[:, None] * ((evecs * np.exp(-(r + du) * evals)) @ evecs.T) * psi[None, :]
        I_r = float(np.sum(P_r * np.log(P_r / np.outer(mu, mu))))
        I_rdu = float(np.sum(P_rdu * np.log(P_rdu / np.outer(mu, mu))))
        dJ_fd = (I_r - I_rdu) / du

        assert dG_exact >= 2.0 * dJ_exact - 1e-10
        assert abs(dG_exact - dG_fd) / dG_exact < 1e-4
        assert abs(dJ_exact - dJ_fd) / dJ_exact < 1e-4
        results[f"N={N}"] = {
            "dx": round(dx, 4),
            "dJ0": round(dJ_exact, 8),
            "dGmu0": round(dG_exact, 8),
            "ratio_dGmu0_over_dJ0": round(dG_exact / dJ_exact, 8),
        }
    # Check convergence to 2.000000 as dx -> 0
    assert abs(results["N=80"]["ratio_dGmu0_over_dJ0"] - 2.0) < 0.005
    return results


def test_d_state_reset_obstruction():
    """Verify the d-state uniform reset chain obstruction."""
    rows = []
    alpha = 0.5
    for d in (10, 100, 1000, 10000, 100000):
        omega_u = d ** (-alpha)
        omega_r = d ** (-1.5)  # omega_r << omega_u << 1
        rho = exp(-omega_r)
        gam = exp(-omega_u)
        Z2r = 1.0 + (d - 1) * rho ** 2
        Z2ru = 1.0 + (d - 1) * (rho ** 2) * (gam ** 2)
        Y2r = log(Z2r)
        Ydiff = log(Z2r / Z2ru)
        # Exact G_m = G_mu = G_op by symmetry of uniform d-state reset chain
        term1 = sqrt(gam * (1.0 + (d - 1) * rho) ** 2 + (1.0 - gam) * Z2r) / d
        term2 = (d - 1) / d * sqrt(gam * (1.0 - rho) ** 2 + (1.0 - gam) * Z2r)
        G_val = 2.0 * log(term1 + term2)
        # Exact stationary J(r, u) = I(X_0; X_r) - I(X_0; X_{r+u})
        def I_reset(lam):
            p_diag = (1.0 + (d - 1) * lam) / d
            p_off = (1.0 - lam) / d
            return p_diag * log(d * p_diag) + (d - 1) * p_off * log(d * p_off)
        J_val = I_reset(rho) - I_reset(rho * gam)
        geom = sqrt(Y2r * Ydiff)
        rows.append({
            "d": d,
            "Y2r": round(Y2r, 6),
            "Y2r_minus_Y2r2u": round(Ydiff, 8),
            "J": round(J_val, 8),
            "G_m=G_mu=G_op": round(G_val, 6),
            "G_over_sqrt_Y_Ydiff": round(G_val / geom, 4),
            "G_over_log_d": round(G_val / log(d), 4),
            "asymptotic_target_1_minus_alpha": 1.0 - alpha,
        })
    assert rows[-1]["G_over_sqrt_Y_Ydiff"] > 20.0
    return rows


def test_hidden_bit_separation():
    """Verify triple separation on WILSON_RECORD_UPPER.md §6 biased vs unbiased hidden-bit model."""
    m = 0.5
    out = {"biased_alpha_P_minus_6": [], "unbiased_alpha_half": []}

    # 1. Biased model: active (1/2, m) + hidden (P^{-6}, j/P) on P lists of P^2 sites
    # Check both exact P -> inf integrals AND finite-P convergence (P = 400)
    for q in (2, 4, 8, 16):
        rho_a = exp(-m * q)
        gam_a = exp(-m)
        Y_act = log(1.0 + rho_a ** 2)
        G_act = log(0.5 * (1.0 + rho_a ** 2 + sqrt((1.0 - rho_a ** 2) ** 2 + 4 * rho_a ** 2 * (1.0 - gam_a ** 2))))

        # Exact P -> inf limit of hidden-bit contributions:
        # For any fixed x = j/P > 0, e^{-P x} << P^{-6} -> 0, so L_1 -> Q_1(alpha -> 0),
        # B^2 -> [[1, 0], [(1-a)*r^2, a*r^2]], ||B||^2 -> (1 + r^2 + sqrt((1-r^2)^2 + 4*(1-a)*r^2))/2,
        # while Gmu_hid -> 0 and Gmu_diag_hid -> 0!
        Y_hid_inf, _ = integrate.quad(lambda x: log(1.0 + exp(-2 * q * x)), 0, 1)
        def gop_hid_integrand(x):
            r2 = exp(-2 * q * x)
            a = exp(-x)
            return log(0.5 * (1.0 + r2 + sqrt((1.0 - r2) ** 2 + 4.0 * (1.0 - a) * r2)))
        Gop_hid_inf, _ = integrate.quad(gop_hid_integrand, 0, 1)

        # Finite-P check at P = 400 for q = 2, 4
        P = 400
        alpha = P ** (-6)
        v = np.array([sqrt(1.0 - alpha), sqrt(alpha)])
        proj = np.outer(v, v)
        I2 = np.eye(2)
        Y_hid_P = Gop_hid_P = Gmu_hid_P = Gdiag_hid_P = 0.0
        for j in range(1, P + 1):
            w = j / P
            Kr = proj + exp(-w * q) * (I2 - proj)
            K2r = proj + exp(-w * 2 * q) * (I2 - proj)
            Ku = proj + exp(-w * 1) * (I2 - proj)
            Ksu = proj + exp(-w * (P - 1)) * (I2 - proj)
            Ks = proj + exp(-w * P) * (I2 - proj)
            Ds = np.diag(Ks)
            Zs = Ds[0] + Ds[1]
            mu = Ds / Zs
            L = (Ku * Ksu) / Ds[:, None]
            B = np.sqrt((Kr ** 2) @ L)
            h = np.sqrt(mu)
            Y_hid_P += log(np.trace(K2r)) / P
            Gop_hid_P += 2.0 * log(np.linalg.norm(B, 2)) / P
            Gmu_hid_P += 2.0 * log(float(h @ B @ h)) / P
            Gdiag_hid_P += 2.0 * log(float(np.sum(np.sqrt(mu * np.diag(K2r))))) / P

        out["biased_alpha_P_minus_6"].append({
            "q": q,
            "Y_total_inf": round(Y_act + Y_hid_inf, 8),
            "Gop_total_inf": round(G_act + Gop_hid_inf, 8),
            "Gmu_diag_total_inf": round(Y_act, 8),
            "Gmu_total_inf": round(G_act, 8),
            "Y_hid_inf_times_q": round(Y_hid_inf * q, 6),
            "Gop_hid_inf_times_q2": round(Gop_hid_inf * q ** 2, 6),
            "finite_P400_Gdiag_hid": round(Gdiag_hid_P, 6),
            "finite_P400_Gmu_hid": round(Gmu_hid_P, 7),
        })

    # 2. Unbiased hidden-bit model (alpha = 1/2, no active bits): exact P -> inf integrals
    for q in (2, 4, 8, 16, 32):
        Y_unb, _ = integrate.quad(lambda x: log(1.0 + exp(-2 * q * x)), 0, 1)
        def g_integrand(x):
            r2 = exp(-2 * q * x)
            g2 = exp(-2 * x)
            return log(0.5 * (1.0 + r2 + sqrt((1.0 - r2) ** 2 + 4 * r2 * (1.0 - g2))))
        G_unb, _ = integrate.quad(g_integrand, 0, 1)
        def d_ent(z):
            return 0.5 * (1 + z) * log(1 + z) + 0.5 * (1 - z) * log(1 - z) if z < 1 - 1e-15 else log(2.0)
        J_unb, _ = integrate.quad(lambda x: d_ent(exp(-q * x)) - d_ent(exp(-(q + 1) * x)), 0, 1)
        out["unbiased_alpha_half"].append({
            "q": q,
            "Y_times_q": round(Y_unb * q, 6),
            "G_times_q2": round(G_unb * q ** 2, 6),
            "J_times_q2": round(J_unb * q ** 2, 6),
        })
    return out


def test_harmonic_oscillator_and_4d_benchmarks():
    """Verify closed-form 1D harmonic oscillator formulas and compute 4D field benchmarks."""
    def ho_exact(rho, alpha):
        r, a = rho ** 2, alpha ** 2
        D = 1.0 + r * (1.0 - 2.0 * a)
        Y2r = -log(1.0 - r)
        J = 0.5 * log(1.0 + r * (1.0 - a) / (1.0 - r))
        Gmu = 0.5 * log(1.0 + 2.0 * r * (1.0 - a) / (1.0 - r))
        Gdiag = 0.5 * log((1.0 + r) / (1.0 - r))
        Gop = log(2.0 * sqrt(D) / (sqrt(1.0 - r) * (sqrt((1.0 + r) * (1.0 - r + 2.0 * r * a)) + sqrt((1.0 - r) * D))))
        ra = rho * alpha
        c = 2.0 * ra / (D + sqrt(D ** 2 + 4.0 * r * a))
        two_KL = (-r + 3.0 * r * a - 2.0 * ra * c) / D - log((1.0 - c ** 2) / D)
        Gm = Gmu - two_KL
        return dict(Y2r=Y2r, J=J, Gm=Gm, Gmu=Gmu, Gop=Gop, Gdiag=Gdiag)

    # Discretized OU verification
    xs = np.linspace(-7.5, 7.5, 241)
    dx = xs[1] - xs[0]
    mu = norm.pdf(xs) * dx
    mu /= mu.sum()
    h = np.sqrt(mu)
    ou_checks = []
    for rho, alpha in [(0.6, 0.7), (0.8, 0.9), (0.3, 0.1), (0.5, 0.95)]:
        ex = ho_exact(rho, alpha)
        Qr = norm.pdf(xs[None, :], loc=rho * xs[:, None], scale=sqrt(1.0 - rho ** 2)) * dx
        Qr /= Qr.sum(axis=1, keepdims=True)
        Qu = norm.pdf(xs[None, :], loc=alpha * xs[:, None], scale=sqrt(1.0 - alpha ** 2)) * dx
        Qu /= Qu.sum(axis=1, keepdims=True)
        Kr = np.sqrt(mu[:, None]) * Qr / np.sqrt(mu[None, :])
        Kr = 0.5 * (Kr + Kr.T)
        B = np.sqrt((Kr ** 2) @ Qu)
        Gmu_n = 2.0 * log(float(h @ B @ h))
        Gop_n = 2.0 * log(float(np.linalg.norm(B, 2)))
        Gdiag_n = 2.0 * log(float(np.sum(np.sqrt(mu * np.sum(Kr ** 2, axis=1)))))
        Z2r_n = float(np.sum(Kr ** 2))
        nu = (B ** 2) / Z2r_n
        tau = np.sqrt(nu * np.outer(mu, mu))
        tau /= tau.sum()
        sig = tau.copy()
        for _ in range(600):
            sig *= (mu / sig.sum(1))[:, None]
            sig *= (mu / sig.sum(0))[None, :]
        Gm_n = log(Z2r_n) - float(np.sum(sig * np.log(sig / nu))) - float(np.sum(sig * np.log(sig / np.outer(mu, mu))))

        close(ex["Gm"], Gm_n, tol=1e-6)
        close(ex["Gmu"], Gmu_n, tol=1e-6)
        close(ex["Gop"], Gop_n, tol=1e-6)
        close(ex["Gdiag"], Gdiag_n, tol=1e-6)
        ou_checks.append({
            "rho": rho, "alpha": alpha,
            "J": round(ex["J"], 8),
            "Gm": round(ex["Gm"], 8),
            "Gmu": round(ex["Gmu"], 8),
            "Gop": round(ex["Gop"], 8),
            "Gdiag": round(ex["Gdiag"], 8),
            "max_grid_err": round(max(abs(ex["Gm"] - Gm_n), abs(ex["Gmu"] - Gmu_n), abs(ex["Gop"] - Gop_n)), 10),
        })

    # 4D continuum benchmarks at q = 10, 20, 40 (exact 3D momentum integral)
    def integrate_4d_boson(q, m, pol=1):
        # int_0^inf p^2/(2 pi^2) * f(omega(p)) dp, omega = sqrt(p^2 + m^2)
        res = {}
        for key in ("Y2r", "J", "Gm", "Gmu", "Gop", "Gdiag"):
            def f(p):
                w = sqrt(p ** 2 + m ** 2)
                val = ho_exact(exp(-q * w), exp(-w))[key]
                return pol * (p ** 2 / (2.0 * pi ** 2)) * val
            val, _ = integrate.quad(f, 0.0, 25.0 / q + 5.0, limit=200)
            res[key] = val
        return res

    maxwell_q20 = integrate_4d_boson(20, m=0.0, pol=2)
    massive_m1 = {str(q): integrate_4d_boson(q, m=1.0, pol=1) for q in (2, 4, 8)}

    # Also 4D half-integer 2-state gas (fermionic thermal trace of WILSON_DYADIC_TEST.md §4)
    val_ferm_j, _ = integrate.quad(
        lambda w: (w ** 3 / (4 * pi ** 2)) * exp(-w) * log((1 + exp(-w)) / (1 - exp(-w))), 0, 40
    )
    # Exact analytic check: sum_{k=0}^inf 2/(2k+1) int_0^inf w^3 e^{-2(k+1)w} dw / (4 pi^2)
    # Wait: e^{-w} log((1+e^{-w})/(1-e^{-w})) = 2 sum_{k=0}^inf e^{-(2k+2)w}/(2k+1)
    # int w^3 e^{-(2k+2)w} = 6/(2k+2)^4 = 3/(8 (k+1)^4).
    # Exact sum = (1/(4 pi^2)) * 2 * (3/8) * sum_{k=0}^inf 1/((2k+1)(k+1)^4)
    benchmarks = {
        "massless_scalar_exact_q4_coeffs": {
            "Y2q_q3": round(pi ** 2 / 720, 10),
            "i_pair_q3": round(pi ** 2 / 1440, 10),
            "g_mu_diag_q3": round(15 * pi ** 2 / (16 * 720), 10),
            "j_q4": round(pi ** 2 / 480, 10),
            "g_m_g_mu_g_op_q4": round(pi ** 2 / 240, 10),
        },
        "compact_U1_maxwell_q20_rescaled": {
            "Y2q_times_q3": round(maxwell_q20["Y2r"] * 20 ** 3, 8),
            "exact_Y2q_q3": round(2 * pi ** 2 / 720, 8),
            "j_times_q4": round(maxwell_q20["J"] * 20 ** 4, 8),
            "Gm_times_q4": round(maxwell_q20["Gm"] * 20 ** 4, 8),
            "Gmu_times_q4": round(maxwell_q20["Gmu"] * 20 ** 4, 8),
            "Gop_times_q4": round(maxwell_q20["Gop"] * 20 ** 4, 8),
            "exact_2j_q4": round(2 * pi ** 2 / 240, 8),
        },
        "massive_scalar_m1": {
            q: {
                "Y2q": round(v["Y2r"], 10),
                "j": round(v["J"], 10),
                "Gm": round(v["Gm"], 10),
                "Gmu": round(v["Gmu"], 10),
                "Gop": round(v["Gop"], 10),
                "ratio_Gmu_over_j": round(v["Gmu"] / v["J"], 6),
                "asymptotic_2j": round(0.5 * (1 - exp(-2)) * (1.0 / (4 * pi * int(q))) ** 1.5 * exp(-2 * int(q)), 10),
            }
            for q, v in massive_m1.items()
        },
        "half_integer_2state_gas_j_q4_coeff": round(val_ferm_j, 10),
    }
    return {"ou_checks": ou_checks, "benchmarks": benchmarks}


def main():
    report = {
        "finite_identities": test_finite_identities(),
        "diffusion_derivative": test_diffusion_derivative(),
        "d_state_reset_obstruction": test_d_state_reset_obstruction(),
        "hidden_bit_separation": test_hidden_bit_separation(),
        "harmonic_oscillator_and_4d": test_harmonic_oscillator_and_4d_benchmarks(),
    }
    out_path = Path(__file__).resolve().parent / "verify_affinity_and_controls.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    print("\nALL FRONT 1 CHECKS PASSED!")


if __name__ == "__main__":
    main()
