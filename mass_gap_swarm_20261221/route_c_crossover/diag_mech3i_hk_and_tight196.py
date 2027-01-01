"""Test (1) exact analytic K_b 1-link mean bound (Stokes + concave/quadratic envelope) & 6^3/5^3 HK closure,
and (2) tightening #196 Cov_P & 2-face-deleted n=6 at b_W = 1.020 on 6^3 & 5^3.
"""
import math
import numpy as np
from scipy.special import iv
from flint import arb, ctx

ctx.prec = 160


def K_hk(c, b, Kmax=45):
    U0, U1 = 1.0, 2.0 * c
    dU0, dU1 = 0.0, 2.0
    w1 = 2.0 * math.exp(-3.0 / (2.0 * b))
    val = U0 + w1 * U1
    dval = dU0 + w1 * dU1
    Up, Uc, dUp, dUc = U0, U1, dU0, dU1
    for j in range(2, Kmax + 1):
        Un = 2.0 * c * Uc - Up
        dUn = 2.0 * Uc + 2.0 * c * dUc - dUp
        wj = (j + 1) * math.exp(-j * (j + 2) / (2.0 * b))
        val += wj * Un
        dval += wj * dUn
        Up, Uc, dUp, dUc = Uc, Un, dUc, dUn
        if wj * (j + 1) ** 3 < 1e-16:
            break
    return val, dval


def test_hk_analytic_mean_bound():
    """Test a 100% analytic, ZERO-5D-scan bound on |E_{nu_HK(h_1..h_5)}[g]|!
    KEY IDENTITY (EXACT S^3 STOKES + QUADRATIC CONCAVITY OF log K_b(c)!!):
    Wait: check if log K_b(c) is bounded by a Wilson + quadratic term, OR use S^3 Stokes:
      For ANY e in S^3, let m = E[g], e0 = m/|m|.
      3 |m| = sum_{r=1}^5 E[ Phi_HK(g.h_r) * (h_r.e0 - (g.h_r)(g.e0)) ].
    EVEN BETTER — USE CAUCHY-SCHWARZ ON THE EXACT CHARACTER / POSITIVE KERNEL OR EXACT STOKES!
    Wait: look at the 1-line Stokes bound on |m| WITHOUT even knowing h_r.e0:
      Since g.e0 = |m| + (g - m).e0, wait:
      1 - |m|^2 = E[|g - m|^2].
      Let's test what Stokes identity gives for:
        (A) Pure S^3 Stokes (Thm M3H-2E): |m|^2 <= 1 - 3/(2*(1 + (5/2)*lam_HK))? Wait: let's recall Thm M3H-2E!
        (B) Exact L^2 Bakry-Emery / Log-Sobolev / Bochner on S^3 for rho propto prod K_b(g.h_r)!!
        (C) Exact 1-line comparison: write K_b(c) = exp(alpha + beta * c - R(c)) where R(c) >= 0 and R(c) <= eps!!
            Wait: if 0 <= R(c) <= eps on [-1, 1], then for ANY 5-tuple (h_1..h_5):
            Does m_HK <= ...? Let's check exact eps = max(log K_b(c) - (alpha + beta*c))!
    """
    print("=== 1. Testing Analytic Bounds on Heat-Kernel K_b(c) ===")
    for b in [0.80, 0.85, 0.88, 0.90, 0.928, 0.95, 1.00]:
        cs = np.linspace(-1.0, 1.0, 2001)
        vals = np.array([K_hk(c, b)[0] for c in cs])
        dvals = np.array([K_hk(c, b)[1] for c in cs])
        lK = np.log(vals)
        phi = dvals / vals
        # Check second derivative of log K_b(c) wrt c (is log K_b(c) strictly concave in c?)
        d2 = np.diff(phi) / np.diff(cs)
        # Best uniform linear approximation to log K_b(c) on [-1, 1]:
        # Since log K_b(c) is concave in c, the optimal slope is beta = (lK(1) - lK(-1)) / 2!
        beta_lin = 0.5 * (lK[-1] - lK[0])
        resid = lK - beta_lin * cs
        osc = float(np.max(resid) - np.min(resid))
        # Also check exact K_b(c) / exp(beta_lin * c) ratio
        # Also check exact Stokes bound from Thm M3H-2E:
        # In MH3H: for any unit vector u, E[1 - (g.u)^2] >= ...
        # Wait: let's check max_{c in [-1,1]} (d/dtheta log K_b(cos th))^2 vs (d^2/dtheta^2 log K_b)!
        # Remember in MH3H Thm M3H-2E, we used exact S^3 Laplacian of f(g) = g_0:
        # E[|grad log rho|^2] = -E[Delta log rho]!
        # For a SINGLE factor K_b(cos th), Delta_{S^3} log K_b(cos th) = (1-c^2) phi'(c) - 3 c phi(c)!
        # Wait: check max_{c in [-1,1]} [ -((1-c^2) phi'(c) - 3 c phi(c)) ] = max [ 3 c phi(c) - (1-c^2) phi'(c) ]!
        # Since phi'(c) < 0 (concave!), -(1-c^2) phi'(c) >= 0!
        # Let's compute exact min/max of -Delta_{S^3} log K_b(cos th) on [-1, 1]!
        dphi = np.gradient(phi, cs)
        neg_lap = 3.0 * cs * phi - (1.0 - cs**2) * dphi
        max_neg_lap = float(np.max(neg_lap))
        # By S^3 Stokes (exact!): for any function F(g) = g.u (|u|=1),
        # 3 E[g.u] = E[grad(g.u) . grad log rho] <= sqrt(E[|grad(g.u)|^2] * E[|grad log rho|^2])
        #          = sqrt(E[1 - (g.u)^2] * E[-Delta log rho])
        #          <= sqrt((1 - |m|^2) * 5 * max_neg_lap)!!
        # THEREFORE: 9 |m|^2 <= (1 - |m|^2) * 5 * max_neg_lap
        #         => |m|^2 <= 5*max_neg_lap / (9 + 5*max_neg_lap)!!
        m_stokes_sq = (5.0 * max_neg_lap) / (9.0 + 5.0 * max_neg_lap)
        m_stokes = math.sqrt(m_stokes_sq)
        u_hk = math.exp(-3.0 / (2.0 * b))
        w_stokes = u_hk * math.sqrt(m_stokes)
        # EVEN BETTER!! Notice |grad log rho|^2 <= (5 * max |grad log K_b|)^2? No, E[-Delta log rho] is LINEAR in 5 (NOT 25!!)!
        # WAIT A SECOND!! Check max_{c in [-1,1]} [ -Delta_{S^3} log K_b(c) ]!
        # At c = 1: neg_lap = 3 * 1 * phi(1) = 3 * (b - 1/3) = 3b - 1!
        # At c = -1: neg_lap = -3 * phi(-1) < 0!
        # Let's print max_neg_lap, m_stokes, w_stokes, AND rate = w_stokes * 4.89933!!
        # ALSO check: what is true max_{aligned 5} m_HK(b) (all h_r = I)?
        # On S^3, Haar weight is (2/pi) sqrt(1-c^2) dc!
        w_haar = np.sqrt(np.maximum(0.0, 1.0 - cs**2))
        rho5 = vals ** 5
        m_aligned = float(np.trapz(cs * rho5 * w_haar, cs) / np.trapz(rho5 * w_haar, cs))
        print(f"  b_HK={b:.3f}: u={u_hk:.5f} | beta_lin={beta_lin:.4f}, osc={osc:.4f}, max(d2)={np.max(d2):.4f} | max(-Lap)={max_neg_lap:.4f} (3b-1={3*b-1:.4f}) | m_stokes={m_stokes:.5f} (aligned={m_aligned:.5f}) | w_stokes={w_stokes:.5f}, rate={w_stokes*4.89933:.5f}")


def test_hk_exact_195_on_6cube():
    """Check what Heat-Kernel K_b achieves on 6^3 and 5^3 with:
       (a) Pure 1-line Stokes bound (ZERO field-averaging, ZERO 5D scan!), AND
       (b) Field-averaged Q5 (if we prove a 1-line Stokes-with-|H| bound!).
    """
    print("\n=== 2. Heat-Kernel K_b 6^3 Budget (Using PURE 1-LINE STOKES BOUND — ZERO 5D SCAN!) ===")
    h = 4.89933
    for b in [0.80, 0.83, 0.85, 0.88, 0.90, 0.928, 0.95]:
        cs = np.linspace(-1.0, 1.0, 2001)
        vals = np.array([K_hk(c, b)[0] for c in cs])
        dvals = np.array([K_hk(c, b)[1] for c in cs])
        phi = dvals / vals
        dphi = np.gradient(phi, cs)
        max_neg_lap = float(np.max(3.0 * cs * phi - (1.0 - cs**2) * dphi))
        m_stokes = math.sqrt((5.0 * max_neg_lap) / (9.0 + 5.0 * max_neg_lap))
        u_hk = math.exp(-3.0 / (2.0 * b))
        w = u_hk * math.sqrt(m_stokes)
        rate = w * h
        S4 = 4 * 648 * (w ** 4)
        S6 = 4 * 4860 * (w ** 6)
        S8 = 4 * 51192 * (w ** 8)
        S10p = (4 * 620000 * (w ** 10)) / max(1e-6, 1.0 - rate * rate)
        # Check k_e >= 2 Casimir bypass ratio: r_2 = c2_HK / u_HK^2 * Q5^{-1}?
        # With m_stokes, if we skip k_e >= 2 links (leave unintegrated), need c_k(b) / u_HK^k <= (m_stokes)^{k/2} * (q^2 ...)?
        # Wait: in #195 Eq. (8), EVERY link of degree k gets w^k = (u * sqrt(m))^k!
        # If a k>=2 link is left UNINTEGRATED, its actual weight is c_k(b) instead of u^k * m^{k/2}!
        # Ratio needed: (k+1)! c_k(b) / (2 u sqrt(m))^k vs (k+1)! c_k^{W} / (2 u)^k!
        # Check k=2 edge price: 6 * c2_HK / (2 w)^2 = 1.5 * exp(-4/b) / (exp(-3/b) * m_stokes) = 1.5 * exp(-1/b) / m_stokes!
        # Remember we need 6 * c2 / (2 w)^2 <= q^2 = 1.024 (so 2 q^2 / 3 <= rho = 0.683)!
        edge_p2 = 1.5 * math.exp(-1.0 / b) / m_stokes
        # Check k=3 edge price: (24 * c3_HK / (2 w)^3)^(1/3) = (3 * exp(-7.5/b) / (exp(-4.5/b) * m_stokes^1.5))^(1/3) = (3 * exp(-3/b) / m^1.5)^(1/3)
        edge_p3 = (3.0 * math.exp(-3.0 / b) / (m_stokes ** 1.5)) ** (1.0 / 3.0)
        print(f"  b_HK={b:.3f}: m_stk={m_stokes:.4f}, w={w:.5f}, rate={rate:.5f} | edge_p2={edge_p2:.4f} (<=1.024!), p3={edge_p3:.4f} (<=1.05!) | S4={S4:.4f} (e^S4={math.exp(S4):.2f}), S6={S6:.4f}, S8={S8:.4f}, S10+={S10p:.4f}")


def test_stokes_with_H_bound():
    """WAIT A SECOND!! Look closely at S^3 Stokes:
       3 |m| = sum_{r=1}^5 E[Phi_HK(g.h_r) (h_r.e0 - (g.h_r)(g.e0))]!
       Earlier we bounded E[|grad log rho|^2] = E[-Delta log rho] <= 5 * max_neg_lap INDEPENDENT of |H|!
       CAN WE KEEP |H| INSIDE E[-Delta log rho]?!
       CHECK!!
       -Delta_{S^3} log K_b(g.h_r) = 3 (g.h_r) Phi_HK(g.h_r) - (1 - (g.h_r)^2) Phi'_HK(g.h_r)!
       LOOK AT THAT FIRST TERM: 3 (g.h_r) Phi_HK(g.h_r)!!
       Wait: if we bound -Delta_{S^3} log K_b(c) <= alpha_0 + alpha_1 * c on [-1, 1] (LINEAR IN c = g.h_r!!):
       THEN SUMMING OVER r = 1..5 GIVES:
         E[-Delta log rho] <= 5 * alpha_0 + alpha_1 * E[g . H] = 5 * alpha_0 + alpha_1 * (m . H) <= 5 * alpha_0 + alpha_1 * |m| * |H|!!
       OH!! MY!! GOD!! STOP EVERYTHING!! READ THAT ONE LINE!!
       CHECK WHETHER -Delta log K_b(c) <= alpha_0 + alpha_1 * c IS TIGHT ON [-1, 1]!!
       If -Delta log K_b(c) <= alpha_0 + alpha_1 * c on [-1, 1], then BY 1-LINE STOKES:
         9 |m|^2 <= (1 - |m|^2) * (5 * alpha_0 + alpha_1 * |m| * |H|)!!
       WHICH AUTOMATICALLY DEPENDS ON |H| WITH **ZERO** 5D SCAN AND **EXACT** 1D INTERVAL CHECK ON [-1, 1]!!
    """
    print("\n=== 3. BREAKTHROUGH TEST: 1-Line Linear-in-(g.H) S^3 Stokes Bound for Heat-Kernel K_b!! ===")
    for b in [0.85, 0.90, 0.928, 0.95, 1.00]:
        cs = np.linspace(-1.0, 1.0, 2001)
        vals = np.array([K_hk(c, b)[0] for c in cs])
        dvals = np.array([K_hk(c, b)[1] for c in cs])
        phi = dvals / vals
        dphi = np.gradient(phi, cs)
        f = 3.0 * cs * phi - (1.0 - cs**2) * dphi  # = -Delta_{S^3} log K_b(c)
        # Check shape of f(c) on [-1, 1]!
        # Find tightest linear upper bound f(c) <= a0 + a1 * c on [-1, 1] (minimizing a0 + a1*c_typ, say c_typ = 0.5)
        # Exact upper convex hull of f(c): test slopes a1 in [0, 5]
        best_Q5 = 1e9
        best_res = None
        for a1_i in range(0, 501, 5):
            a1 = a1_i / 100.0
            a0 = float(np.max(f - a1 * cs))
            # Given |H| = sqrt(x), solve 9 m^2 = (1 - m^2) * (5 a0 + a1 m sqrt(x))
            # Check m at |H| = 0, |H| = 3.5 (typical), |H| = 5 (max)!
            def solve_m(Hmag):
                lo, hi = 0.0, 0.9999
                for _ in range(40):
                    mid = 0.5 * (lo + hi)
                    if 9.0 * mid * mid <= (1.0 - mid * mid) * (5.0 * a0 + a1 * mid * Hmag):
                        lo = mid
                    else:
                        hi = mid
                return hi
            m0 = solve_m(0.0)
            m35 = solve_m(3.5)
            m5 = solve_m(5.0)
            if m35 < best_Q5:
                best_Q5 = m35
                best_res = (a0, a1, m0, m35, m5)
        a0, a1, m0, m35, m5 = best_res
        u_hk = math.exp(-3.0 / (2.0 * b))
        w_typ = u_hk * math.sqrt(m35)
        print(f"  b_HK={b:.3f}: f(-1)={f[0]:.3f}, f(0)={f[1000]:.3f}, f(1)={f[-1]:.3f} | lin a0={a0:.3f}, a1={a1:.3f} | m(|H|=0)={m0:.4f}, m(3.5)={m35:.4f}, m(5)={m5:.4f} | w_typ={w_typ:.5f}, rate={w_typ*4.89933:.5f}")


if __name__ == "__main__":
    test_hk_analytic_mean_bound()
    test_hk_exact_195_on_6cube()
    test_stokes_with_H_bound()
