"""Diagnostic for m=3,4 multi-slice open chain C_m on 6^3 & 5^3, U(2m; L^3) thresholds, and b_W / b_HK frontier."""
import math
import numpy as np
from scipy.special import iv
from flint import arb, ctx

ctx.prec = 210


def arb_h(v):
    return (arb(1) + (-v).exp()).log()


def arb_hv_prime(v):
    return -arb(1) / (arb(1) + v.exp())


def arb_inv_hv_lower(y):
    """Certified lower bound on h^{-1}(y) where h(v) = log(1 + e^{-v}), so v = -log(e^y - 1)."""
    # Exact closed form! y = log(1 + e^{-v}) => e^{-v} = e^y - 1 => v = -log(e^y - 1)!!
    return -((y.exp() - arb(1)).log())


def check_seed_propagation(t0, L0, U0_val):
    """Check plain period propagation (WILSON_SWARM_BRIDGE Eq. 2 / MH3H Thm M3H-2A) from U(t0; L0^3) <= U0.
    Wait: recall exact period propagation from WILSON_SWARM_BRIDGE / WILSON_SHARED_TRANSFER §6!
    Let's implement the exact 1D-to-3D period-doubling / growth inequality:
    Given U(t; M1, M2, M3) <= U_cur:
      - In 1 direction, for any M >= M_cur:
        Wait: from U(t; M, M2, M3) <= U, swapping time t and space M (by 4D cubic symmetry of periodic torus Z(t, M1, M2, M3)!):
        1 + U(M; t, M2, M3) = Z(M, t, M2, M3) / lam_0(t, M2, M3)^M...
        Let's recall the EXACT step from verify_mech3h.py!
    """
    pass


# Let's import the exact propagator from our own verify_mech3h.py (same directory!)
import sys
sys.path.insert(0, "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover")
import verify_mech3h as m3h


def scan_propagation_thresholds():
    print("=== 1. Exact 210-bit Plain Propagation Thresholds U(t0; L0^3) (from verify_mech3h.py) ===")
    for L0, t0 in [(4, 4), (5, 4), (5, 6), (6, 4), (6, 6), (6, 8), (8, 6), (8, 8)]:
        # Binary search max U0 that passes m3h.certify_seed_propagation(t0, L0, U0)
        lo, hi = 0.0005, 0.25
        best_gap = 0.0
        for _ in range(25):
            mid = 0.5 * (lo + hi)
            ok, gap = m3h.certify_plain_seed_propagation(t0, L0, arb(int(mid * 10**6)) / arb(10**6))
            if ok:
                lo = mid
                best_gap = gap
            else:
                hi = mid
        print(f"  L0={L0}, t0={t0} (m={t0//2}): max plain U({t0}; {L0}^3) ~ {lo:.6f} => sqrt(U) <= {math.sqrt(lo):.6f} (gap_lb={best_gap:.5f})")


def exact_M11_m3(b, A1, A2, A3, th12=0.0, th23=0.0):
    """Exact singular values of M_{11}^{(3)}(A1, A2, A3) = E[g1 otimes g3] on 3-slice column
       dnu(g1, g2, g3) propto exp(b(A1.g1 + A2.g2 + A3.g3 + g1.g2 + g2.g3)) dg1 dg2 dg3!
       NOTE: Given g2, g1 and g3 are 100% CONDITIONALLY INDEPENDENT!
         E[g1 | g2] = u(b|A1 + g2|) (A1 + g2)/|A1 + g2|,  Z1(g2) = z(b|A1 + g2|),
         E[g3 | g2] = u(b|A3 + g2|) (A3 + g2)/|A3 + g2|,  Z3(g2) = z(b|A3 + g2|)!
       So M_{11}^{(3)} is ALSO just a 2D/3D integral over g2 on S^3!!
    """
    # Place A1 = (A1, 0, 0, 0), A3 = (A3 cos th13, A3 sin th13, 0, 0), A2 = (A2 cos th12, A2 sin th12, 0, 0) (coplanar test first)
    na, np_ = 32, 32
    xa, wa = np.polynomial.legendre.leggauss(na)
    alphas = 0.5 * math.pi * (xa + 1.0)
    walphas = 0.5 * math.pi * wa * (2.0 / math.pi) * (np.sin(alphas) ** 2)

    xp, wp = np.polynomial.legendre.leggauss(np_)
    phis = 0.5 * math.pi * (xp + 1.0)
    wphis = 0.5 * math.pi * wp * 0.5 * np.sin(phis)

    ca = np.cos(alphas)[:, None]
    sa = np.sin(alphas)[:, None]
    cp = np.cos(phis)[None, :]
    sp = np.sin(phis)[None, :]
    W = walphas[:, None] * wphis[None, :]

    g0 = ca * np.ones_like(cp)
    g1 = sa * cp
    g_perp = sa * sp

    # A1 along axis 0, A2 at th12, A3 at th13 = th12 + th23 (in 0-1 plane)
    th13 = th12 + th23
    H1_0, H1_1 = A1 + g0, g1
    H1_n = np.sqrt(H1_0**2 + H1_1**2 + g_perp**2)
    H3_0, H3_1 = A3 * math.cos(th13) + g0, A3 * math.sin(th13) + g1
    H3_n = np.sqrt(H3_0**2 + H3_1**2 + g_perp**2)

    def zu(H_n):
        bH = b * H_n
        zH = np.where(bH < 1e-8, 1.0 + bH**2 / 8.0, 2.0 * iv(1, bH) / bH)
        uH = np.where(bH < 1e-8, bH / 4.0, iv(2, bH) / iv(1, bH))
        fac = np.where(H_n < 1e-12, 0.0, uH / H_n)
        return zH, fac

    z1, f1 = zu(H1_n)
    z3, f3 = zu(H3_n)
    dot2 = A2 * (math.cos(th12) * g0 + math.sin(th12) * g1)
    wt = W * np.exp(b * dot2) * z1 * z3
    Z = float(np.sum(wt))

    m1_0, m1_1 = f1 * H1_0, f1 * H1_1
    m3_0, m3_1 = f3 * H3_0, f3 * H3_1

    C = np.zeros((4, 4))
    C[0, 0] = np.sum(wt * m1_0 * m3_0) / Z
    C[0, 1] = np.sum(wt * m1_0 * m3_1) / Z
    C[1, 0] = np.sum(wt * m1_1 * m3_0) / Z
    C[1, 1] = np.sum(wt * m1_1 * m3_1) / Z
    C[2, 2] = np.sum(wt * 0.5 * (g_perp**2) * f1 * f3) / Z
    C[3, 3] = C[2, 2]

    # Also compute centered covariance Cov(g1, g3) = E[g1 otimes g3] - E[g1] otimes E[g3]!
    e1_0 = np.sum(wt * m1_0) / Z
    e1_1 = np.sum(wt * m1_1) / Z
    e3_0 = np.sum(wt * m3_0) / Z
    e3_1 = np.sum(wt * m3_1) / Z
    C_cov = C.copy()
    C_cov[0, 0] -= e1_0 * e3_0
    C_cov[0, 1] -= e1_0 * e3_1
    C_cov[1, 0] -= e1_1 * e3_0
    C_cov[1, 1] -= e1_1 * e3_1

    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    basis = [I2, 1j * sx, 1j * sy, 1j * sz]
    M = np.zeros((4, 4), dtype=complex)
    M_cov = np.zeros((4, 4), dtype=complex)
    for mu in range(4):
        for nu in range(4):
            if C[mu, nu] != 0:
                M += C[mu, nu] * np.kron(basis[mu], basis[nu])
            if C_cov[mu, nu] != 0:
                M_cov += C_cov[mu, nu] * np.kron(basis[mu], basis[nu])
    sv = np.linalg.svd(M, compute_uv=False)
    sv_cov = np.linalg.svd(M_cov, compute_uv=False)
    return float(sv[0]), sv, float(np.sum(sv**4)), float(sv_cov[0]), float(np.sum(sv_cov**4))


def check_m3_table(b=1.020):
    print(f"\n=== 2. Exact 3-Slice Column M_11^(3)(A1, A2, A3) at b = {b} ===")
    u = float(iv(2, b) / iv(1, b))
    for A1, A2, A3, th12, th23 in [
        (0, 0, 0, 0, 0),
        (2.0, 2.0, 2.0, 0, 0),
        (2.0, 2.0, 2.0, math.pi/2, math.pi/2),
        (2.5, 2.5, 2.5, 0, 0),
        (2.5, 2.5, 2.5, math.pi/2, 0),
        (2.5, 2.5, 2.5, math.pi/2, math.pi/2),
        (3.0, 3.0, 3.0, 0, 0),
        (4.0, 4.0, 4.0, 0, 0),
        (4.0, 4.0, 4.0, math.pi/2, math.pi/2),
    ]:
        s0, sv, tr4, sc0, tr4c = exact_M11_m3(b, A1, A2, A3, th12, th23)
        # 1-color (E0) effective step weight u * s0^(1/4) and rate * 4.89933
        w_eff = u * (s0 ** 0.25)
        print(f"  A=({A1:.1f},{A2:.1f},{A3:.1f}) th=({th12*180/math.pi:3.0f},{th23*180/math.pi:3.0f}): s_max={s0:.5f}, s0^0.25={s0**0.25:.4f}, rate={w_eff*4.89933:.4f}, Tr4={tr4:.5f} | cov_s={sc0:.5f}, cov_Tr4={tr4c:.6f}")


if __name__ == "__main__":
    # Inspect function name in verify_mech3h first
    funcs = [x for x in dir(m3h) if "prop" in x or "seed" in x or "cert" in x]
    print("verify_mech3h funcs:", funcs)
    check_m3_table(1.020)
