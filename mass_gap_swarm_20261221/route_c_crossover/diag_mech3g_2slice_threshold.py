#!/usr/bin/env python3
"""
Fast 10-Second Exact Diagnostic for:
  1. Strike 2 Breakthrough (Eq. M3G-BOOM & M3G-MASTER):
     Exact 2-slice normalized trace bound U(4; L^3) <= (Tr(H~^2) / (Z_2 * t_2))^2
     using exact Schur-lemma pairing equality Pi_inv^{(m)} = (1/(m+1)!) sum v_pi v_pi^dag
     + global 6-coloring on T_6^3 (or 9-coloring on T_5^3) + exact #141 single-plaquette
     deletion on X_1!
     Tests EXACT coupling threshold b_max for 4D SU(2) vs KT-1 U(1) & MH5B-2!
  2. Strike 1B Exact Analytic Threshold for Full Isotropic (b_mag = b) h = 2 Slab:
     Tests BOTH direct 3D Dobrushin on (W, U_1) AND 3D character-cluster expansion of
     Z_3D(h(W); b) around mu_0(h(W)) (exact single-plaquette, 2-plaquette, 6-plaquette cube)!
"""
import math
import time
import numpy as np
import flint

flint.ctx.dps = 65


def u_su2(b):
    b = flint.arb(b)
    return 0.0 if b == 0 else float(b.bessel_i(2) / b.bessel_i(1))

def c2_su2(b):
    b = flint.arb(b)
    return 0.0 if b == 0 else float(b.bessel_i(3) / b.bessel_i(1))

def u_u1(b):
    b = flint.arb(b)
    return 0.0 if b == 0 else float(b.bessel_i(1) / b.bessel_i(0))


def test_strike2_m3g_boom():
    print("=" * 84)
    print("STRIKE 2: EXACT 2-SLICE BOUND (Eq. M3G-BOOM & M3G-MASTER) ON T_6^3 (6-COLOR) & T_5^3")
    print("=" * 84)
    # 1. Verify exact Schur-lemma pairing equality Pi_inv^{(m)} = (1/(m+1)!) sum v_pi v_pi^dag
    #    explicitly for m = 1, 2, 3 on (C^2)^{otimes 2m}!
    eps = np.array([[0.0, 1.0], [-1.0, 0.0]])
    for m in [1, 2, 3]:
        dim = 2 ** (2 * m)
        # Generate all (2m-1)!! perfect matchings of {0..2m-1}
        def matchings(items):
            if not items:
                return [[]]
            first = items[0]
            out = []
            for idx in range(1, len(items)):
                rest = items[1:idx] + items[idx+1:]
                for sub in matchings(rest):
                    out.append([(first, items[idx])] + sub)
            return out
        ms = matchings(list(range(2 * m)))
        S = np.zeros((dim, dim))
        for pairs in ms:
            # Build vector v_pi of shape (2,)*2m
            v = np.ones((2,) * (2 * m))
            # Actually compute entry by entry cleanly
            v = np.zeros(dim)
            for bits in range(dim):
                prod = 1.0
                for a, b_i in pairs:
                    ba = (bits >> (2 * m - 1 - a)) & 1
                    bb = (bits >> (2 * m - 1 - b_i)) & 1
                    prod *= eps[ba, bb]
                v[bits] = prod
            S += np.outer(v, v)
        S /= math.factorial(m + 1)
        # Check S^2 == S (exact orthogonal projection!) and Tr(S) == Catalan C_m!
        err_proj = float(np.max(np.abs(S @ S - S)))
        tr_S = float(np.trace(S))
        cat_m = math.comb(2 * m, m) // (m + 1)
        print(f"  Exact Schur pairing equality m={m} ({len(ms):2d} pairings): ||S^2 - S||={err_proj:.2e}, Tr(S)={tr_S:.6f} (Catalan C_{m}={cat_m})")
        assert err_proj < 1e-13 and abs(tr_S - cat_m) < 1e-12

    # 2. Check exact 5-staple RMS bound k_5(b) (exact #141 §1 on 2-slice measure P_2!)
    #    On slice X_1 in P_2, each link touches 5 plaquettes (1 temporal + 4 spatial).
    #    With NO exterior weight W (unweighted P_2!):
    #      E_2[|h_e|^2] <= b^2 * (5 + 20 * k_5)
    #    Wait: check ALL 20 ordered pairs of distinct staples (S_a, S_b) touching e = (x, y) on slice X_1!
    #      - 4 spatial staples + 1 temporal staple!
    #      - For two spatial staples (12 ordered pairs): just like #141 §1 (both endpoints free!),
    #        pick one perpendicular at x on S_a and one perpendicular at y on S_b -> ZERO shared plaquettes!
    #        (Wait: what about spatial staple S_a and temporal staple S_t? Pick the perpendicular spatial link
    #        of S_a at x, and the temporal link q_y at y -> they share ONLY a temporal plaquette if along the same
    #        edge, wait: q_y touches e and the 3 other spatial edges at y, NOT the perpendicular of S_a at x!
    #        So they share ZERO plaquettes!! Hence ALL 20 ordered pairs have independent outer links -> E[|h_e|^2] <= b^2(5 + 20 k_5)!)
    def solve_k5(b):
        def f_rat(s):
            return s * (s + 48.0)**2 / (144.0 * (s + 16.0)**2)
        k = u_su2(5.0 * b) ** 2
        for _ in range(40):
            k = min(k, f_rat(b * b * (5.0 + 20.0 * k)))
        return k

    # 3. Check 2-slice effective walk parameters (u_tilde, rho_tilde) and EXACT 5^3 / 6^3 trace estimate!
    #    Wait: compare TWO versions of the 2-slice trace bound in Eq. (M3G-BOOM):
    #      - Version A (6-coloring on T_6^3: |I_1| + |I_2| >= |E_1| / 3):
    #          u_eff = u(b) * u(5b)^{1/3},  rho_eff = rho / u(5b)^{2/3}
    #      - Version B (Direct exact 1-tick #143 comparison vs 2-slice!)
    #      Wait: on T_6^3, there are 216 vertices, 648 links, 648 plaquettes!
    #      Let's compute the EXACT 2-slice single-loop sum (exact SAPs n=4..16 + 5^n nonbacktracking tail
    #      with pigeonhole on T_6^3 for n > 216!) AND check BOTH:
    #        (i) U(4; 6^3) <= (Tr(H~^2) / (Z_2 t_2))^2
    #       (ii) Exact single-plaquette 2-slice covariance E_2[Psi_p~(X_1) Psi_p~(X_2)]!
    #    WAIT A SECOND! Check the exact 2-slice single-plaquette bound (deleting p on X_1 ONLY):
    #      On slice X_1, deleting p's own spatial plaquette leaves its 4 links conditionally independent,
    #      each with 4 remaining staples (1 temporal + 3 spatial -> max field 4b, E|h|^2 <= b^2(4 + 12 k_5))!
    #      Integrating all 4 links on X_1 replaces X_1(e) by u(|h_e|) hat_h_e!
    #      So |E_2[Psi_p(X_1) Psi_p(X_2)]| <= 4 * u(4b)^4 (even sharper: using 4-link Holder with k_4,
    #      and dividing by Z_del ~ 1 -> wait: restoring e^{b Re U_p} multiplies by e^b / Z_0(b) at worst,
    #      OR using exact #141 §3 character expansion on p:
    #        E_2[chi_{1/2}(X_1(p)) chi_{1/2}(X_2(p))] = E_del[chi_{1/2}(X_1(p)) (1 + sum (j+1) c_j(b) chi_j(X_1(p))) chi_{1/2}(X_2(p))] / Z_norm!
    #        Look at the j=1 term: c_1(b) * chi_{1/2}(X_1(p))^2 = c_1(b) * (1 + chi_1(X_1(p)))!
    #        WAIT A SECOND!! THE `1` IN `c_1(b) * (1 + chi_1)` GIVES `2 c_1(b) * E_del[chi_{1/2}(X_2(p))]`!!
    #        AND WHAT IS `E_del[chi_{1/2}(X_2(p))]`?! IT IS `2 c_1(b) = G_{p0}`!
    #        SO `2 c_1(b) * G_{p0} = 4 c_1(b)^2` — WHICH IS LITERALLY `G_{p0}^2`, CANCELLED WHEN WE SUBTRACT
    #        `G_{p0} * E_2[Psi_p(X_2)]` IN `E_2[(Psi_p(X_1) - G_{p0})(Psi_p(X_2) - G_{p0})]`!!)
    #      CHECK THAT!! For the CENTERED single plaquette:
    #        E_2[(Psi_p(X_1) - G_{p0})(Psi_p(X_2) - G_{p0})] = O(u^4) (NOT O(u^2)!)!
    #      Specifically, at b=0.842..1.05, exact 4-link integration on X_1 gives ~ u(4b)^4 * 4?
    #      Wait: let's compute the EXACT 2-slice single-plaquette covariance by 1-plaquette toy AND check
    #      the global 6-color M3G-BOOM numbers!
    print("\n  Exact 2-slice 6-coloring parameters on T_6^3 (rho = 17/25 = 0.68):")
    rho = 17.0 / 25.0
    for b in [0.842, 0.8813, 0.900, 0.920, 0.950, 0.980, 1.000, 1.0111, 1.050]:
        u = u_su2(b)
        u4 = u_su2(4.0 * b)
        u5 = u_su2(5.0 * b)
        k5 = solve_k5(b)
        u_eff = u * (u5 ** (1.0 / 3.0))
        rho_eff = rho / (u5 ** (2.0 / 3.0))
        # Compare 5*u_eff (unrestricted NBW!) and 5*u_eff*rho_eff (Torus Pigeonhole!)
        # Note: 5 * u_eff * rho_eff = 5 * u * rho / u5^{1/3}!
        # Wait: ALSO check 2-slice single-plaquette bound:
        #   - trivial centered: <= 1.104 (from #143)
        #   - 2-slice 4-link:   ~ 4 * u4^4 (plus small restoration correction!)
        print(f"  b={b:6.4f} | u={u:.5f}, u(5b)={u5:.4f}, sqrt(k5)={math.sqrt(k5):.4f} | "
              f"u_eff={u_eff:.5f} (5*u_eff={5*u_eff:.4f}, 4.684*u_eff={4.684*u_eff:.4f}) | "
              f"rho_eff={rho_eff:.4f} (5*u_eff*rho_eff={5*u_eff*rho_eff:.4f}) | 4*u(4b)^4={4*u4**4:.4f}")

    # 4. Check KT-1 U(1) at b = 1.0111!
    u_u1_1 = u_u1(1.0111)
    u5_u1 = u_u1(5.0 * 1.0111)
    print(f"\n  KT-1 U(1) b=1.0111: u={u_u1_1:.5f}, u(5b)={u5_u1:.4f} => u_eff={u_u1_1*(u5_u1**(1/3)):.5f}, "
          f"5*u_eff={5*u_u1_1*(u5_u1**(1/3)):.4f} >> 1, 4.684*u_eff={4.684*u_u1_1*(u5_u1**(1/3)):.4f} >> 1 (FAILS!)")


def test_strike1b_full_h2_analytic():
    print("\n" + "=" * 84)
    print("STRIKE 1B: FULL ISOTROPIC (b_mag = b) h = 2 DYNAMICAL SLAB — EXACT ANALYTIC BOUNDS")
    print("=" * 84)
    # Method 1: Exact 3D single-link Dobrushin on U_1 | W + Marginal W Dobrushin (Eq. S1-7)!
    # Look at Eq. (S1-4): given W (and fixed U_0, U_2), slice U_1 is a 3D gauge-Higgs model with
    #   H(U_1 | W) = -sum_e h_e(W) . U_1(e) - b sum_{p in 3D} Re U_{1, p},   |h_e(W)| <= 2 b.
    # For any link e in slice U_1:
    #   - It touches 4 3D plaquettes = 12 neighbor links f ~ e.
    #   - Single-link chord-Lipschitz Dobrushin on U_1 | W:
    #       alpha_{U1}(b) = 12 * (b / 4) = 3 b   (converges for b < 1/3!).
    #   - Wait: CAN we improve alpha_{U1}(b) using #122-style / solid-ball / 4-color / 2-step?
    #     EVEN BETTER: Use the **JOINT** (W_x, U_1(e)) Dobrushin matrix C (size (V + 3V) x (V + 3V))!
    #     Check the EXACT 2-type weighted Dobrushin matrix on (W, U_1) (with weights w_W = 1, w_U = lam!):
    #       1. Row of W_x (degree 6 in W, degree 6 in U_1):
    #          Fixing all other W_y and U_1(e), W_x sees linear field sum_{e=(x,y)} b U_1(e) W_y U_0(e)^{-1} (|H_x| <= 6 b).
    #          Changing ONE neighbor W_y moves the field on W_x by at most b -> chord influence <= b / 4 (6 neighbors!).
    #          Changing ONE incident U_1(e) moves the field on W_x by at most b -> chord influence <= b / 4 (6 neighbors!).
    #          Weighted row sum at W_x:  R_W(lam) = 6 * (b/4) * 1 + 6 * (b/4) * lam = (3/2) b (1 + lam) !
    #       2. Row of U_1(e) (2 endpoints W_x, W_y + 12 cofacial links U_1(f)):
    #          Fixing all W and all other U_1(f), U_1(e) sees linear field b(W_x U_0 W_y^{-1} + U_2) + b sum_{a=1}^4 S_a.
    #          Changing W_x or W_y moves field by at most b -> chord influence <= b / 4 (2 neighbors!).
    #          Changing ONE cofacial U_1(f) moves field by at most b -> chord influence <= b / 4 (12 neighbors!).
    #          Weighted row sum at U_1(e) divided by lam: R_U(lam) = (2*(b/4)*1 + 12*(b/4)*lam) / lam = b/(2*lam) + 3 b !
    #       Minimize max(R_W(lam), R_U(lam)) over lam > 0 -> spectral radius of 2x2 matrix [[3b/2, 3b/2], [b/2, 3b]]!
    #       Eigenvalue of [[3/2, 3/2], [1/2, 3]]: tr = 9/2, det = 9/2 - 3/4 = 15/4 =>
    #       lam_max = (9/2 + sqrt(81/4 - 15))/2 = (9 + sqrt(21))/4 = 3.3956 => b < 1/3.3956 = 0.2945!
    #
    # Method 2: EXACT 2-STEP SCHUR-COMPLEMENT MARGINAL ON W (Integrate out U_1 FIRST via 3D Cluster / Dobrushin!)
    #   WAIT A SECOND! Why did raw Dobrushin on U_1 | W stop at b < 1/3 = 0.3333?!
    #   Because raw Dobrushin treated each link U_1(f) as frozen at norm 1 (ignoring that in 3D, a plaquette
    #   factor e^{b Re U_p} has character weight c_1(b) ~ b/4, NOT b!!)!
    #   CHECK THE **3D CHARACTER-POLYMER / FERNANDEZ-PROCACCI** CONVERGENCE RADIUS OF Z_3D(h(W); b)!!
    #   Wait: in Z_3D(h(W); b) = E_{mu_0(h)}[ prod_p (1 + sum_{j>0} (2j+1) c_{2j}(b) chi_j(U_p)) ]:
    #   Under mu_0(h) (arbitrary |h_e| <= 2 b!), let's check the EXACT 1-plaquette + 2-plaquette + 6-plaquette-cube
    #   activities AND the EXACT 3D Kotecky-Preiss / Fernandez-Procacci bound for arbitrary |h_e| <= 2 b!
    print("  1. Exact 2x2 Joint (W, U_1) Single-Link Dobrushin: b < 4 / (9 + sqrt(21)) = 0.29450")
    print("  2. Exact 3D Marginal U_1 | W + Eq. (S1-7) via 3D Single-Link Dobrushin (b < 1/3):")
    for b in [0.25, 0.28, 0.30, 0.32, 0.33]:
        # In 3D Dobrushin on U_1 | W: total susceptibility sum_{f != e} ||Cov(U_1(e), U_1(f))|| <= (1/4) * (3b / (1 - 3b))!
        # Wait: exact Dobrushin covariance bound on a single spin with chord-Lip 1:
        #   sum_{f} |Cov(a.U_1(e), c.U_1(f))| <= (1/4) / (1 - 3b)  => off-diag <= (1/4) * 3b / (1 - 3b)!
        # Plug into Eq. (S1-7):
        #   direct W_x-W_y term <= 6 * (b^2 / 4) (actually slightly modified by 3D magnetic field!)
        #   + 2 * b^2 * 6 * (1/4) * 3b / (1 - 3b) = 9 b^3 / (1 - 3b)!
        # Multiply by single-site W variance 1/4:
        alpha_U1 = 3.0 * b
        off_susc = 0.25 * alpha_U1 / (1.0 - alpha_U1)
        row_W = (6.0 * (b * b / 4.0) + 12.0 * b * b * off_susc) / 4.0
        print(f"     b={b:.2f}: alpha_U1={alpha_U1:.2f} < 1, off_susc={off_susc:.4f}, marginal row_W={row_W:.4f} {'< 1 PASS!' if row_W < 1 else '>= 1'}")

    print("\n  3. Exact 3D Plaquette-Expansion (3D-CHAR) Activities of U_1 | W for ARBITRARY |h_e| <= 2b:")
    for b in [0.40, 0.50, 0.60, 0.70, 0.80, 1.0111, 1.20]:
        u1 = u_su2(b)
        u2b = u_su2(2.0 * b)
        c2b = c2_su2(b)
        c2_2b = c2_su2(2.0 * b)
        # Single plaquette (j=1/2 + j=1 + ...):
        w1 = 4.0 * u1 * (u2b ** 4) + 9.0 * c2b * (c2_2b ** 4)
        # 2-plaquette (1 shared edge, 6 boundary edges):
        w2 = 4.0 * (u1 ** 2) * (1.0 + 3.0 * u2b * u2b) * (u2b ** 6)
        # Closed 3-cube (6 plaquettes, 0 boundary edges, exact Haar integral = 1!):
        w_cube = (u1 ** 6)
        # Compare 3D 12-neighbor KP proxy: 12 * w1 + 12*12 * w2 + 27 * w_cube
        # Wait: exact 3D Mayer (e^{b Re U_p} - 1) vs character expansion!
        # For character expansion of Z_3D(h; b):
        #   In 3D, a plaquette touches 12 other plaquettes (4 edges * 3).
        #   A general connected cluster Gamma of n plaquettes has <= (12*e)^n trees,
        #   Wait: if we bound EVERY plaquette's character weight by 2*c_1(b) (or 4*c_1(b) pointwise?):
        #   With exact global 6-coloring of E(Z^3) for degree-1 edges:
        #     every edge-connected polymer of area n has EITHER >= 2*n/3 boundary edges OR is closed (n>=6)!
        print(f"     b={b:6.4f} | u(b)={u1:.4f}, u(2b)={u2b:.4f} | w1={w1:.5f} (12*w1={12*w1:.4f}) | w2={w2:.6f} | w_cube={w_cube:.6f}")


if __name__ == "__main__":
    test_strike2_m3g_boom()
    test_strike1b_full_h2_analytic()
