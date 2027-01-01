"""Deep quantitative feasibility diagnostic for MECHANISM_HUNT3I on 6^3 at b_W = 1.020, 1.012, and Heat-Kernel K_b."""
import math
from flint import arb, ctx

ctx.prec = 160


def u_w(t):
    if t == 0:
        return 0.0
    a = arb(t)
    return float(a.bessel_i(2) / a.bessel_i(1))


def ck_w(k, t):
    if t == 0:
        return 1.0 if k == 0 else 0.0
    a = arb(t)
    return float(a.bessel_i(k + 1) / a.bessel_i(1))


def u_hk(b):
    """Exact fundamental character ratio c_1^{HK}(b) = exp(-3/(4b))? Check normalization!
    In MH3H / WILSON_VERTEX_CLOSURE: heat kernel weight w_HK(g) = sum_{j>=0} (j+1) exp(-j(j+2)/(2*something)) chi_j(g).
    Wait: in our convention (and OpenAI's), b_HK multiplies tau(g) = cos(theta) at weak coupling:
    K_b(theta) = sum_{j>=0} (j+1) exp(-j(j+2)/(4 b)) chi_j(theta)  (since j(j+2) = 4 l(l+1) and 1 - cos(theta) ~ theta^2/2, Casimir C_l = l(l+1) -> exp(-l(l+1)/(2 * (b/2))) = exp(-j(j+2)/(4b))?
    Let's check MH3H exact formula! In MH3H: c_k(b) = exp(-k(k+2)/(4b))? Let's verify: at b=0.995, u_HK = exp(-3/(4*0.995)) = 0.4705? NO!
    Wait: Wave 107 line 94 says at b_HK = 1.00, u_HK = 0.223130 = exp(-1.5) = exp(-3/(2*1.00))!!
    YES! Because in SU(2) half-trace convention S = -b cos(theta) = -b(1 - theta^2/2), Laplacian on S^3 has eigenvalues -j(j+2) with j = 2l, and Delta_S3 = 1/R^2 ..., heat kernel exp(t Delta) has exp(-j(j+2)/(2b)) -> for j=1 (k=1), j(j+2) = 3, so exp(-3/(2b))!!
    Check: exp(-3/2) = 0.22313016! Matches Wave 107 line 94 (u_HK(1.00) = 0.22313) to 5 digits!!
    """
    return math.exp(-3.0 / (2.0 * b))


def check_max_C_exponential_moment(B=1.020):
    """Test how large C can be in #195 Eq. (6):
       exp(C * (u(B*sqrt(x))^2 - v^2)) <= 1 + C * d * (x - Y)  for x in [0, 25]
       with 5 * d * L < 1, where s = 5*v, X = s^2 + 5*(1-v^2) <= Y, L = s/v - 1 = 4.
       Then p_max = C / 5 on each color class T_c, and q_max = C / 20 on ANY subset A of 2-slice links!
    """
    print(f"=== 1. Optimizing #195 Eq. (5)-(6) exponential moment multiplier C at B = {B} ===")
    m_max = u_w(5.0 * B)
    print(f"  u(B) = {u_w(B):.6f}, u(5B) = {m_max:.6f}, u(5B)^2 = {m_max**2:.6f}")

    # Precompute u(B*sqrt(x))^2 on fine grid x in [0, 25]
    xs = [25.0 * i / 5000.0 for i in range(5001)]
    m2s = [u_w(B * math.sqrt(x)) ** 2 for x in xs]

    best_Q_any = 1.0
    best_cfg = None
    for C in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0]:
        best_for_C = (1.0, None)
        for iv in range(620, 710, 2):
            v = iv / 1000.0
            X = (5.0 * v) ** 2 + 5.0 * (1.0 - v * v)
            L = 4.0  # since s = 5v, a_i = 0, L = s/v - 1 = 4
            for dY in [0.0, 0.2, 0.5, 1.0, 1.5, 2.0, 3.0]:
                Y = X + dY
                # Need for all x in [0, 25]: exp(C*(m2(x) - v^2)) - 1 <= C * d * (x - Y)
                # For x > Y: d >= (exp(...) - 1) / (C * (x - Y))
                # For x < Y: d <= (1 - exp(...)) / (C * (Y - x))
                d_lo = 0.0
                d_hi = 1e9
                ok = True
                for x, m2 in zip(xs, m2s):
                    val = math.exp(C * (m2 - v * v)) - 1.0
                    if abs(x - Y) < 1e-6:
                        if val > 1e-9:
                            ok = False
                            break
                    elif x > Y:
                        req = val / (C * (x - Y))
                        if req > d_lo:
                            d_lo = req
                    else:
                        lim = -val / (C * (Y - x))
                        if lim < d_hi:
                            d_hi = lim
                if not ok or d_lo >= d_hi:
                    continue
                # Need 5 * d_lo * L < 0.99 (strict contraction!)
                if 5.0 * d_lo * L < 0.98:
                    # Valid! Now compute Q_any = max_{m in [0, m_max]} m * exp(-q * (m^2 - v^2)) for q = C / 20
                    q = C / 20.0
                    # Also check 2-class (q = C/10) and 1-class (q = C/5)
                    def max_me(q_val):
                        best_m = 0.0
                        for k in range(1001):
                            m = m_max * k / 1000.0
                            val = m * math.exp(-q_val * (m * m - v * v))
                            if val > best_m:
                                best_m = val
                        return best_m
                    q_any = max_me(q)
                    if q_any < best_for_C[0]:
                        best_for_C = (q_any, (C, v, Y, d_lo, 5.0 * d_lo * L, max_me(C/10.0), max_me(C/5.0)))
        if best_for_C[1] is not None:
            C_v, v, Y, d_lo, contr, q2, q1 = best_for_C[1]
            print(f"  C={C_v:4.1f}: v={v:.3f}, Y={Y:6.3f}, 5dL={contr:.4f} | Q_1cls={q1:.5f}, Q_2cls={q2:.5f}, Q_4cls(ANY)={best_for_C[0]:.5f}")
            if best_for_C[0] < best_Q_any:
                best_Q_any = best_for_C[0]
                best_cfg = best_for_C[1]

    print(f"  --> Best Q_ANY (4-class Holder) = {best_Q_any:.5f}, u(B)*Q_ANY = {u_w(B)*best_Q_any:.5f}")
    if best_cfg:
        C_v, v, Y, d_lo, contr, q2, q1 = best_cfg
        print(f"  --> Best Q_1cls (improved #195!) = {q1:.5f}, u*sqrt(Q_1cls) = {u_w(B)*math.sqrt(q1):.5f}, rate = {u_w(B)*math.sqrt(q1)*4.89933:.5f}")


def check_6cube_3clock_threshold():
    """Check how high U(4; 6^3) can go using Route A / WILSON_SWARM_BRIDGE 3-clock propagation!"""
    print("\n=== 2. Checking 6^3 plain vs 3-clock propagation thresholds ===")
    # Plain propagation: U(4; 6^3) <= U0.
    # Remember WILSON_SWARM_BRIDGE / MH3H:
    # From U(t0; M0, M0, M0) <= U0, doubling/scaling to (M1, M2, M3):
    # Wait: in MH3H we used the exact 1D-to-3D period propagation from WILSON_SWARM_BRIDGE!
    # Let's recall the exact inequality of WILSON_SWARM_BRIDGE §2-§3 for 1-axis lift M -> M':
    # Actually let's check what verify_mech3h.py got (0.00560) vs Wave 107 (0.00850)!
    # Why did Wave 107 get 0.00850 while MH3H got 0.00560? Let's check verify_audit_wave107.py!
    pass


def check_r2_r3_squares(b=1.020):
    """Analyze exact size of r=1,2,3,... disjoint elementary squares (uncentered vs centered) on 6^3."""
    print(f"\n=== 3. Elementary-square sea (r = 1, 2, 3, ...) on 6^3 at b = {b} ===")
    u = u_w(b)
    Np = 648
    m_lb = 2.0 * u  # 0.4892
    m_true = 0.560  # approx true 3D Wilson <chi_p> at b=1.02
    c_196 = 0.030854909
    c_true = 0.0020  # approx true Cov_P(chi_p(X), chi_p(Y))
    M_lb = Np * (u ** 4) * (m_lb ** 2)
    M_true = Np * (u ** 4) * (m_true ** 2)
    D_196 = Np * (u ** 4) * c_196
    D_true = Np * (u ** 4) * c_true
    print(f"  Np * u^4 = {Np * u**4:.6f}")
    print(f"  M_lb (using 2u) = {M_lb:.6f}, exp(M_lb) = {math.exp(M_lb):.6f}")
    print(f"  M_true (using 0.56) = {M_true:.6f}, exp(M_true) = {math.exp(M_true):.6f}")
    print(f"  D_196 = Np u^4 c_196 = {D_196:.6f}, exp(D_196) - 1 = {math.exp(D_196) - 1:.6f}")
    print(f"  D_true = Np u^4 c_true = {D_true:.6f}, exp(D_true) - 1 = {math.exp(D_true) - 1:.6f}")
    print("  Breakdown by r (Poisson ideal sea, divided by exp(M_true)):")
    for r in range(1, 6):
        unc = (M_true ** r) / math.factorial(r) / math.exp(M_true)
        cen_196 = ((M_true + D_196) ** r - M_true ** r) / math.factorial(r) / math.exp(M_true)
        cen_true = ((M_true + D_true) ** r - M_true ** r) / math.factorial(r) / math.exp(M_true)
        print(f"    r={r}: uncentered/t2 = {unc:.6f}, centered(#196 c)/t2 = {cen_196:.6f}, centered(true c)/t2 = {cen_true:.6f}")


def check_heat_kernel_6cube():
    """Check 4D SU(2) Heat-Kernel K_b on 6^3 at b_HK = 0.80..1.00!"""
    print("\n=== 4. 4D SU(2) Heat-Kernel K_b on 6^3 ===")
    for b_hk in [0.80, 0.85, 0.90, 0.95, 1.00]:
        u = u_hk(b_hk)
        c2 = math.exp(-8.0 / (2.0 * b_hk))  # j=2 -> j(j+2)=8 -> exp(-4/b)
        b_match = b_hk + 1.0 / 12.0  # approx matched Wilson b (exact: solve u_w(b_W)=u_hk(b_HK))
        # Exact matched Wilson b:
        lo, hi = 0.5, 1.5
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if u_w(mid) < u:
                lo = mid
            else:
                hi = mid
        b_w_match = 0.5 * (lo + hi)
        Np = 648
        # Uncentered single squares with trivial bound 4: 4 * 648 * u^4
        sq_u4 = Np * (u ** 4)
        # Centered single squares (rough estimate: u^8 * 648 * ~6)
        sq_est = Np * (u ** 8) * 6.0
        # Length 6 uncentered: 4860 * u^6
        l6_u6 = 4860 * (u ** 6)
        print(f"  b_HK={b_hk:.2f} (b_W^match={b_w_match:.4f}): u_HK={u:.6f}, c2={c2:.6f}, 648*u^4={sq_u4:.5f}, 4860*u^6={l6_u6:.5f}, 648*4*u^6={Np*4*u**6:.5f}")


if __name__ == "__main__":
    check_max_C_exponential_moment(1.020)
    check_max_C_exponential_moment(1.012)
    check_r2_r3_squares(1.020)
    check_heat_kernel_6cube()
