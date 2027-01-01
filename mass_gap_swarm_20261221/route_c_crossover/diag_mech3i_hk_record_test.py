"""5-second check of exact Heat-Kernel K_b #203 delta_HK (via Wilson comparison) + exact zero-omission tail on 6^3!"""
import math
import numpy as np
from scipy.special import iv


def K_hk(c, b, Kmax=45):
    U0, U1 = 1.0, 2.0 * c
    w1 = 2.0 * math.exp(-3.0 / (2.0 * b))
    val = U0 + w1 * U1
    Up, Uc = U0, U1
    for j in range(2, Kmax + 1):
        Un = 2.0 * c * Uc - Up
        wj = (j + 1) * math.exp(-j * (j + 2) / (2.0 * b))
        val += wj * Un
        Up, Uc = Uc, Un
        if wj * (j + 1) ** 2 < 1e-16:
            break
    return val


def exact_wilson_M11_tr4(beta, A, B, th=0.0):
    """Exact Tr(|M_{11}^{W}(A,B)|^4) at Wilson coupling beta (for aligned worst-case A=B=3)."""
    na, np_ = 28, 28
    xa, wa = np.polynomial.legendre.leggauss(na)
    alphas = 0.5 * math.pi * (xa + 1.0)
    walphas = 0.5 * math.pi * wa * (2.0 / math.pi) * (np.sin(alphas) ** 2)
    xp, wp = np.polynomial.legendre.leggauss(np_)
    phis = 0.5 * math.pi * (xp + 1.0)
    wphis = 0.5 * math.pi * wp * 0.5 * np.sin(phis)
    ca, sa = np.cos(alphas)[:, None], np.sin(alphas)[:, None]
    cp, sp = np.cos(phis)[None, :], np.sin(phis)[None, :]
    W = walphas[:, None] * wphis[None, :]
    g0, g1, gp = ca * np.ones_like(cp), sa * cp, sa * sp
    H0 = B * math.cos(th) + g0
    H1 = B * math.sin(th) + g1
    Hn = np.sqrt(H0**2 + H1**2 + gp**2)
    bH = beta * Hn
    zH = np.where(bH < 1e-8, 1.0 + bH**2/8.0, 2.0 * iv(1, bH) / bH)
    uH = np.where(bH < 1e-8, bH/4.0, iv(2, bH) / iv(1, bH))
    wt = W * np.exp(beta * A * g0) * zH
    Z = float(np.sum(wt))
    fac = np.where(Hn < 1e-12, 0.0, uH / Hn)
    C = np.zeros((4, 4))
    C[0, 0] = np.sum(wt * g0 * fac * H0) / Z
    C[0, 1] = np.sum(wt * g0 * fac * H1) / Z
    C[1, 0] = np.sum(wt * g1 * fac * H0) / Z
    C[1, 1] = np.sum(wt * g1 * fac * H1) / Z
    C[2, 2] = np.sum(wt * 0.5 * (gp**2) * fac) / Z
    C[3, 3] = C[2, 2]
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    basis = [I2, 1j * sx, 1j * sy, 1j * sz]
    M = sum(C[i, j] * np.kron(basis[i], basis[j]) for i in range(4) for j in range(4) if C[i, j] != 0)
    sv = np.linalg.svd(M, compute_uv=False)
    return float(np.sum(sv**4)), float(sv[0])


def check_hk_203_delta_via_wilson_compare():
    """Check #203 Eq. (8) Minkowski comparison of 7-factor Heat-Kernel pair nu_HK to Wilson pair nu_W(beta)!
    WAIT A SECOND!! Look at the 7 factors in nu_HK(g, h) vs nu_W(g, h):
      f(g, h) = r(g.h) * prod_{r=1}^3 r(g.S_r) * prod_{r=1}^3 r(h.T_r) * prod_{r=1}^3 g_theta(...)
    where r(c) = K_b(c) / (r_0 exp(beta * c))!
    Earlier we got 1-factor L2 <= 0.0752 at b_HK = 0.850!
    Wait: for 7 factors (or 6 factors if we keep K_b(g.h) exact!):
      How big is ||f / (nu_W f) - 1||_{L^2(nu_W)}?
      Let's compute BOTH:
      (A) Telescoping L^2 bound (like #203 Eq. 9): eps = 7 * (1+d)^6 * l / (1-d)^7 (careful: (1+d)^6/(1-d)^7 blows up if d=0.136 -> 2.15/0.36 = 6x!!).
      (B) MUCH SHARPER DIRECT RATIO BOUND!!
          Notice f(g, h) = prod_{i=1}^7 r_i!
          By exact telescoping of log f(g, h) = sum_{i=1}^7 log r_i:
          WAIT A SECOND!!
          Let delta_i = log r_i - c_i where |delta_i| <= osc/2 = 0.0786!
          Wait: sum_{i=1}^7 |delta_i| <= 7 * 0.0786 = 0.550.
          Even better: let h(g, h) = log f(g, h) - E[log f] = sum_{i=1}^7 (log r_i - E[log r_i])!
          Then ||h||_{L^2(nu_W)} <= sum_{i=1}^7 ||log r_i - const||_{L^2(nu_W)}!
          AND FOR ANY BOUNDED RANDOM VARIABLE X WITH |X| <= M:
            |e^X - 1| <= (e^M - 1)/M * |X|  (wait: check! For X in [-M, M], (e^X - 1)/X is increasing, so |e^X - 1| <= ((e^M - 1)/M) * |X|!!)
          CHECK THAT!!
          At M = 7 * 0.0786 = 0.550: (e^0.550 - 1) / 0.550 = 1.333 (INSTEAD OF (1+d)^6/(1-d)^7 = 6.0 — A 4.5x CRUSH!!)!
          AND ||f / E[f] - 1||_{L^2} <= ||f / e^{const} - 1||_{L^2} / (E[f] / e^{const})!
          EVEN BETTER: since E[e^X] >= e^{E[X]} = 1 (by Jensen when E[X] = 0!!),
          choosing const = E[log f] GUARANTEES E[f / e^{const}] = E[e^X] >= 1 AUTOMATICALLY (ZERO DENOMINATOR LOSS!!)!
          WAIT A SECOND!! STOP EVERYTHING!! CHECK THAT 2-LINE LEMMA!!
          LEMMA: Let X = log f - E[log f], with |X| <= 2 * 7 * (osc/2) = 7 * osc? Wait: |log r_i - const_i| <= osc/2 => |log r_i - E[log r_i]| <= osc!
          Actually, just pick DETERMINISTIC const_i = mid(log r_i) so |Y_i| = |log r_i - const_i| <= osc/2 = eps_0!
          Then Y = sum_{i=1}^7 Y_i has |Y| <= 7 * eps_0 =: M!
          Now: by optimality of the mean in L^2:
            ||e^Y / E[e^Y] - 1||_2 <= ||e^Y - 1||_2 / E[e^Y] <= ((e^M - 1) / M) * ||Y||_2 / e^{-M}?
          NO! Even better: pick const = log E[e^Y] (no, pick const = E[Y], so X = Y - E[Y] has E[X] = 0 and E[e^X] >= 1 by Jensen!!)!
          Then:
            ||f / E[f] - 1||_2 = ||e^X / E[e^X] - 1||_2 = SD(e^X) / E[e^X] <= ||e^X - 1||_2 / E[e^X] <= ||e^X - 1||_2 (since E[e^X] >= 1!!)!
          And since X = sum (Y_i - E[Y_i]) has |X| <= 7 * osc: wait, |Y_i| <= eps_0 => |Y_i - E[Y_i]| <= 2 eps_0 = osc (actually <= eps_0 + |E[Y_i]|)!
          Compute BOTH the exact L^2 norm of Y_i = log(K_b(c)) - beta*c - const AND resulting W_tilde^{HK} right now!
    """
    print("=== 1. Sharp Log-Jensen L^2 Bound on Heat-Kernel #203 delta_HK ===")
    cs = np.linspace(-1.0, 1.0, 2001)
    wh = (2.0 / math.pi) * np.sqrt(np.maximum(0.0, 1.0 - cs * cs))

    def c_w(n, t):
        return 1.0 if n == 0 else float(iv(n + 1, t) / iv(1, t))

    for b in [0.80, 0.83, 0.85, 0.88, 0.90]:
        vals = np.array([K_hk(c, b) for c in cs])
        lK = np.log(vals)
        # Choose beta to minimize L^2 norm of Y(c) = lK(c) - beta*c - c0 under field 4*beta
        best = (1e9, None)
        for beta in np.linspace(0.55 * b, 1.0 * b, 46):
            y = lK - beta * cs
            c0 = float(np.trapz(y * wh, cs))
            yn = y - c0
            c1 = float(np.trapz(yn * (2.0 * cs) * wh, cs))
            c2 = float(np.trapz(yn * (4.0 * cs**2 - 1.0) * wh, cs))
            rem = float(np.max(np.abs(yn - c1 * (2.0 * cs) - c2 * (4.0 * cs**2 - 1.0))))
            n1 = math.sqrt(1.0 + 3.0 * c_w(2, 4 * beta))
            n2 = math.sqrt(1.0 + 3.0 * c_w(2, 4 * beta) + 5.0 * c_w(4, 4 * beta))
            l2_y = abs(c1) * n1 + abs(c2) * n2 + rem
            osc = float(np.max(y) - np.min(y))
            # For 6 external factors (keep temporal K_b(g.h) exact OR include all 7):
            # Let's include all 7 factors so nu_W is 100% pure Wilson at beta!
            # Wait: for X = sum_{i=1}^7 (Y_i - E[Y_i]), |X| <= 7 * osc, and ||X||_2 <= sum ||Y_i - E[Y_i]||_2 <= 7 * l2_y!
            # Wait: check ||e^X - 1||_2 <= ((e^M - 1)/M) * ||X||_2 with M = 7 * osc?
            # Even better: X = Y - E[Y] has max(X) <= sum (max Y_i - min Y_i) = 7 * osc,
            # OR shift by deterministic mid_i: Y_i in [-osc/2, +osc/2] => Y = sum Y_i in [-3.5 osc, +3.5 osc]!
            # Then E[e^Y] >= exp(-3.5 osc)? No, better: E[e^Y] >= 1 + E[Y] >= 1 - ||Y||_2!
            # Check BOTH:
            # Method A (deterministic shift so |Y| <= 3.5 osc = M1):
            #   SD(e^Y) / E[e^Y] <= ||e^Y - 1||_2 / (1 - ||e^Y - 1||_2)  (since E[e^Y] >= 1 - E[|e^Y - 1|] >= 1 - ||e^Y - 1||_2!!)
            #   AND ||e^Y - 1||_2 <= ((e^{M1} - 1)/M1) * ||Y||_2  where M1 = 3.5 * osc (HALF as large as 7*osc!!)!
            #   WAIT A SECOND!! CHECK THAT!!
            #   For deterministic shift c0_i = (max y + min y)/2: |Y_i| <= osc/2, so |Y| <= 3.5 * osc!
            #   Wait: then Y_i has nonzero Haar mean (c0_mid - c0_haar)! Let's compute ||y - c0_mid||_2 directly!
            c0_mid = 0.5 * (float(np.max(y)) + float(np.min(y)))
            ym = y - c0_mid
            # Expand ym = m0 + c1 U_1 + c2 U_2 + rem -> ||ym||_2 <= |m0| + |c1|*n1 + |c2|*n2 + rem
            m0 = c0 - c0_mid
            l2_ym = abs(m0) + abs(c1) * n1 + abs(c2) * n2 + rem
            M1 = 3.5 * osc
            e_err = ((math.exp(M1) - 1.0) / M1) * (7.0 * l2_ym)
            if e_err < 0.95:
                eps_A = e_err / (1.0 - e_err)
            else:
                eps_A = 1e9
            # Method B (zero-mean X = Y - E[Y] -> E[e^X] >= 1 by Jensen, M2 = 7 * osc):
            M2 = 7.0 * osc
            eps_B = ((math.exp(M2) - 1.0) / M2) * (7.0 * l2_y)
            eps = min(eps_A, eps_B)
            if eps < best[0]:
                best = (eps, (beta, osc, l2_y, l2_ym, eps_A, eps_B))
        eps, (beta, osc, l2_y, l2_ym, eps_A, eps_B) = best
        # Compute sum_{j>=1} alpha_j^{HK} * r_j(4*beta)^2!
        u_hk = math.exp(-3.0 / (2.0 * b))
        s_ar2 = 0.0
        for j in range(1, 13):
            cm = math.exp(-(j - 1) * (j + 1) / (2.0 * b))
            cj = math.exp(-j * (j + 2) / (2.0 * b))
            cp = math.exp(-(j + 1) * (j + 3) / (2.0 * b))
            aj = j * cm + (j + 2) * cp - 2.0 * u_hk * (j + 1) * cj
            rj = sum((2 * i + 1) * c_w(2 * i, 4 * beta) for i in range(j + 1)) / (j + 1)
            s_ar2 += aj * (rj ** 2)
        C_mink = math.sqrt(s_ar2)
        # Base Wilson W at beta (aligned worst case A=B=3):
        tr4_w, _ = exact_wilson_M11_tr4(beta, 3.0, 3.0, 0.0)
        a1_hk = 1.0 + 3.0 * math.exp(-4.0 / b) - 4.0 * (u_hk ** 2)
        W_base = (a1_hk ** 2) * tr4_w
        W_tilde = (W_base ** 0.25 + C_mink * eps) ** 4
        delta_hk = math.exp(648 * (u_hk ** 4) * W_tilde) - 1.0
        print(f"  b_HK={b:.3f}: beta={beta:.3f}, osc={osc:.4f}, eps={eps:.4f} (A={eps_A:.4f}, B={eps_B:.4f}) | C_mink={C_mink:.4f}, W_base={W_base:.5f} => W_tilde={W_tilde:.5f} => delta_HK={delta_hk:.5f}")


if __name__ == "__main__":
    check_hk_203_delta_via_wilson_compare()
