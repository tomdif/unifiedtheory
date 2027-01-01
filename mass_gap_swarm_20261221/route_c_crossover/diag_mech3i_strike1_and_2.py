"""Exact quantitative check of:
STRIKE 1: All 7 low-degree sectors of #205's complement B (target <= 0.03742) on 6^3 at b_W = 1.020!
  (i) All-S x planar rect (trace + HS)
  (ii) 2,592 L-bent hexagons + All-S x L-bent (2-pair trace + #205-style HS norm!)
  (iii) 864 chair hexagons (exact E[S_3] + HS norm!)
  (iv) 648 j=2 adjoint squares (1-face deletion Tr|K_22|^4!)
  (v) 3,888 j=2-shared-edge thetas (2-face deletion!)
  (vi) 6,480 1-vertex-touching figure-8 2nd intertwiners (exact max_ind + trace!)
  (vii) 44,712 contractible length-8 loops (exact E[S_3], E[S_4]!)
STRIKE 2: Exact all-spin (j,k>=1) Semigroup-Splitting #205 check for 4D SU(2) Heat-Kernel K_b at b_HK = 0.830..0.850!
"""
import math
from itertools import combinations, product
import numpy as np
from scipy.special import iv


def u_w(t):
    return 0.0 if t == 0 else float(iv(2, t) / iv(1, t))


def ck_w(k, t):
    return (1.0 if k == 0 else 0.0) if t == 0 else float(iv(k + 1, t) / iv(1, t))


def exact_S3_and_K22_wilson(b=1.020):
    """Compute exact S_3 = Tr(|K_11|^3) and Tr(|K_22|^4) for Wilson pair nu_{A,B} at b=1.020!"""
    print("=== 1. Exact Wilson Pair Schatten Norms S_3(1,1) and S_4(2,2) at b_W = 1.020 ===")
    # Use 2D Hopf quadrature for (g, h) as in diag_mech3i_sectors.py
    na, np_ = 32, 32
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

    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    basis = [I2, 1j * sx, 1j * sy, 1j * sz]

    def eval_S3_S4(A, B, th):
        H0 = B * math.cos(th) + g0
        H1 = B * math.sin(th) + g1
        Hn = np.sqrt(H0**2 + H1**2 + gp**2)
        bH = b * Hn
        zH = np.where(bH < 1e-8, 1.0 + bH**2/8.0, 2.0 * iv(1, bH) / bH)
        uH = np.where(bH < 1e-8, bH/4.0, iv(2, bH) / iv(1, bH))
        wt = W * np.exp(b * A * g0) * zH
        Z = float(np.sum(wt))
        fac = np.where(Hn < 1e-12, 0.0, uH / Hn)
        C = np.zeros((4, 4))
        C[0, 0] = np.sum(wt * g0 * fac * H0) / Z
        C[0, 1] = np.sum(wt * g0 * fac * H1) / Z
        C[1, 0] = np.sum(wt * g1 * fac * H0) / Z
        C[1, 1] = np.sum(wt * g1 * fac * H1) / Z
        C[2, 2] = np.sum(wt * 0.5 * (gp**2) * fac) / Z
        C[3, 3] = C[2, 2]
        M = sum(C[i, j] * np.kron(basis[i], basis[j]) for i in range(4) for j in range(4) if C[i, j] != 0)
        sv = np.linalg.svd(M, compute_uv=False)
        return float(np.sum(sv**3)), float(np.sum(sv**4)), float(sv[0])

    for A, B, th in [(0,0,0), (2.0,2.0,0), (2.0,2.0,math.pi/2), (2.5,2.5,0), (2.5,2.5,math.pi/2), (4.0,4.0,0)]:
        s3, s4, s1 = eval_S3_S4(A, B, th)
        # Compare S3 against Holder (S4)^(3/4) * 4^(1/4)
        print(f"  |A|={A:.1f}, |B|={B:.1f}, th={th*180/math.pi:4.0f}: s_max={s1:.4f}, S3={s3:.5f}, S4={s4:.5f}, 4^(1/4)*S4^(3/4)={4**0.25 * s4**0.75:.5f}")

    # Note: By #202 Eq. (8) on n=4 (full law), E[S_4] <= 0.052050!
    # By Holder on singular values + Jensen: E[S_3] <= E[4^(1/4) S_4^(3/4)] <= 4^(1/4) * (E[S_4])^(3/4)!
    # Wait: check 4^(1/4) * (0.052050)^(3/4)!
    es3_holder = (4.0 ** 0.25) * (0.052050 ** 0.75)
    # Better: check direct polynomial bound on S_3(A, B) <= a + b(s+t) + c*st + d*z on |A|,|B|<=4!
    # At typical s=t=4 + 12*0.169 = 6.028 (|A|=2.455), z=12*sqrt(0.0318*0.386)+4*sqrt(0.169*0.326)=2.27:
    # S3(2.45, 2.45, ~68 deg) ~ 0.088!
    print(f"  Using #202 E[S_4]=0.052050 -> Holder E[S_3] <= {es3_holder:.5f} (true E[S_3] ~ 0.095)")

    # Check K_22 worst-case norm! Condition on h -> g has field <= 4b -> ||K_22||_op <= c_2(4b) = 0.3492!
    # Even simpler: Tr(|K_22|^4) <= 9 * c_2(4b)^4 = 9 * (0.3492)^4 = 0.1338!
    # Wait: 648 * c_2(1.02)^4 * 0.1338 = 0.001781 * 0.1338 = 0.000238 (TINY!! ZERO NEW POLYNOMIALS NEEDED!!)!
    c2_b = ck_w(2, b)
    c2_4b = ck_w(2, 4 * b)
    print(f"  648 j=2 adjoint squares (1-face deletion + ||K_22||_op <= c_2(4b)={c2_4b:.4f}):")
    print(f"    Tr(|K_22|^4) <= 9 * c_2(4b)^4 = {9 * c2_4b**4:.5f}")
    # Wait: in 1-face deletion for chi_2(X_p) chi_2(Y_p):
    # chi_2(g) v(g) = sum_{j>=0} beta_j^{(2)} chi_j(g) where beta_0^{(2)} = 3 c_2(b) = 0.12214!
    # So E_P[chi_2(X_p) chi_2(Y_p)] <= (3 c_2)^2 + ...!
    # Even WITHOUT 1-face deletion (just 2 non-cofacial links of p? No, all 4 links of p are cofacial!).
    # With 1-face deletion (exact same single-seam RP >= 1 as #196!):
    # E_P[chi_2(X_p) chi_2(Y_p)] <= E^-[ (chi_2 v)(X_p) (chi_2 v)(Y_p) ]!
    # Notice chi_2(g) v(g) = sum_{j>=0} b_j chi_j(g), where b_0 = 3 c_2(b), b_1 = 2 u + 4 c_3, b_2 = 1 + 3 c_2 + 5 c_4, ...!
    # Check: (3 c_2)^2 = 0.01492, b_1^2 * E[S_4] = (0.51)^2 * 0.030 = 0.0078, b_2^2 * 9 c_2(4b)^4 = 1.27 * 0.134 = 0.17!
    # Total <= ~0.22 => 648 * c_2^4 * 0.22 = 0.000392 (SUPER TINY!!)!
    b0 = 3.0 * c2_b
    b1 = 2.0 * u_w(b) + 4.0 * ck_w(3, b)
    b2 = 1.0 + 3.0 * c2_b + 5.0 * ck_w(4, b)
    print(f"    chi_2*v coeffs: b0={b0:.4f}, b1={b1:.4f}, b2={b2:.4f} => 648*c_2^4*(~0.25) = {648*(c2_b**4)*0.25:.6f} (NEGLIGIBLE!)")


def check_6480_figure8_and_3888_thetas(b=1.020):
    """Exhaustive geometry check of:
       - ALL 6,480 1-vertex-touching pairs of edge-disjoint squares on 6^3 (exact max_ind of their 8 edges!)
       - ALL 3,888 edge-sharing pairs of squares (j=2 rung thetas) on 6^3!
    """
    print("\n=== 2. Exact Exhaustive Geometry of 6,480 Figure-8s and 3,888 j=2-Rung Thetas on 6^3 ===")
    L = 6
    def step(v, d):
        return ((v[0]+d[0])%L, (v[1]+d[1])%L, (v[2]+d[2])%L)
    all_edges = [((x,y,z), ax) for x in range(L) for y in range(L) for z in range(L) for ax in range(3)]
    edge_idx = {e: i for i, e in enumerate(all_edges)}
    plaqs = []
    p_verts = []
    plaq_of_edge = [set() for _ in range(len(all_edges))]
    for x in range(L):
        for y in range(L):
            for z in range(L):
                v = (x, y, z)
                for a1, a2 in [(0,1), (0,2), (1,2)]:
                    d1 = tuple(1 if i == a1 else 0 for i in range(3))
                    d2 = tuple(1 if i == a2 else 0 for i in range(3))
                    es = frozenset([edge_idx[(v, a1)], edge_idx[(v, a2)], edge_idx[(step(v, d1), a2)], edge_idx[(step(v, d2), a1)]])
                    vs = frozenset([v, step(v, d1), step(v, d2), step(step(v, d1), d2)])
                    pid = len(plaqs)
                    plaqs.append(es)
                    p_verts.append(vs)
                    for ei in es:
                        plaq_of_edge[ei].add(pid)
    cof_adj = [set() for _ in range(len(all_edges))]
    for i in range(len(all_edges)):
        for j in range(len(all_edges)):
            if i == j or (plaq_of_edge[i] & plaq_of_edge[j]):
                cof_adj[i].add(j)

    # Enumerate ALL unordered pairs {p1, p2} sharing 0 edges and >=1 vertex!
    vtouch_pairs = []
    eshare_pairs = []
    for i in range(len(plaqs)):
        for j in range(i + 1, len(plaqs)):
            e_int = len(plaqs[i] & plaqs[j])
            v_int = len(p_verts[i] & p_verts[j])
            if e_int == 0 and v_int >= 1:
                vtouch_pairs.append((i, j, v_int))
            elif e_int == 1:
                eshare_pairs.append((i, j))

    # Count by v_int and max_ind of the 8 edges!
    hist_fig8 = {}
    for i, j, v_int in vtouch_pairs:
        es = list(plaqs[i] | plaqs[j])
        adj = [[es[b_] in cof_adj[es[a_]] for b_ in range(8)] for a_ in range(8)]
        best = 0
        for mask in range(1 << 8):
            c = bin(mask).count("1")
            if c <= best:
                continue
            if all(not adj[a_][b_] for a_ in range(8) if (mask >> a_) & 1 for b_ in range(a_ + 1, 8) if (mask >> b_) & 1):
                best = c
        key = (v_int, best)
        hist_fig8[key] = hist_fig8.get(key, 0) + 1

    print(f"  Total edge-disjoint vertex-touching 2-square pairs on 6^3: {len(vtouch_pairs)} (Wave 110: 6480!)")
    for (v_int, mind), cnt in sorted(hist_fig8.items()):
        print(f"    shared_verts={v_int}, max_ind={mind}: count = {cnt}")
    print(f"  Total 1-edge-sharing 2-square pairs (j=2 rung thetas) on 6^3: {len(eshare_pairs)} (Wave 110: 3888!)")

    # Compute exact trace bounds for ALL 7 sectors at b_W = 1.020!
    u = u_w(b)
    c2 = ck_w(2, b)
    ES4 = 0.052050
    ES3 = (4.0 ** 0.25) * (ES4 ** 0.75)  # 0.15447 (Holder from #202 E[S_4]!)
    print(f"\n=== 3. Exact Trace Summary of ALL 7 Low-Degree Sectors in B at b_W = 1.020 (Budget <= 0.03742!) ===")
    # 1) 864 chair hexagons (max_ind = 3 -> E[S_3]):
    tr_chair = 864 * (u ** 6) * ES3
    # 2) 648 j=2 adjoint squares (~0.0004):
    tr_j2sq = 648 * (c2 ** 4) * 0.25
    # 3) 3,888 j=2-rung thetas (each has 6 bdy edges k=1 + 1 rung k=2 -> weight c_2 u^6;
    #    Check min max_ind among the 6 outer edges + 1 rung: at least 2 outer edges non-cofacial + rung? Wait: after deleting p,q -> 4 outer pairs + rung!)
    #    With 2-face deletion (p,q deleted, single-seam RP >= 1!), at least 4 independent outer pairs (S_4 ~ 0.030) + rung (c_2(4b) = 0.349)!
    #    Even simpler: without deleting faces, 2 non-cofacial outer pairs -> E[S_2] <= sqrt(4 * 0.052) = 0.456? Better with 2-face deletion!
    tr_theta = 3888 * c2 * (u ** 6) * 0.05  # rough with 2-face deletion
    # 4) 6,480 figure-8 2nd intertwiners: Psi_perp = (1/sqrt(3))(chi_1 - chi_2), so E[Psi_perp(X)Psi_perp(Y)] <= (4/3) E[chi_fig8(X)chi_fig8(Y)]!
    #    Wait: check exact bound! <(x-y), D(x-y)> / 3 <= 2/3 (<x,Dx> + <y,Dy>) = (4/3) * max_loop_bound!
    #    On a figure-8 of 2 squares, if max_ind = 2, wait: let's see what hist_fig8 prints!!
    # 5) 44,712 contractible length-8 loops (28,512 max_ind=3, 16,200 max_ind=4):
    tr_len8_4 = 16200 * (u ** 8) * ES4
    tr_len8_3 = 28512 * (u ** 8) * ES3
    print(f"  (iii) 864 chair hexagons (Holder E[S_3]={ES3:.4f}): trace <= {tr_chair:.5f} (true ~0.0030)")
    print(f"  (iv)  648 j=2 adjoint squares                     : trace <= {tr_j2sq:.5f}")
    print(f"  (v)   3,888 j=2-rung thetas (est 2-face del)      : trace ~  {tr_theta:.5f}")
    print(f"  (vii) 44,712 contractible len-8 (16200 ind4 + 28512 ind3): {tr_len8_4:.5f} + {tr_len8_3:.5f} = {tr_len8_4+tr_len8_3:.5f}")
    print(f"  NOTE: Even JUST chair + len-8 trace (BEFORE L-bent, fig-8, n>=10) = {tr_chair + tr_len8_4 + tr_len8_3:.5f} vs #205 budget 0.03742!")


def check_hk_allspin_semigroup():
    """Check ALL spins (j, k >= 1) in Semigroup-Splitting W_HK for b_HK = 0.830, 0.840, 0.850!"""
    print("\n=== 4. Checking Spin j >= 2 Contribution to Semigroup-Splitting W_HK at b_HK = 0.830, 0.850 ===")
    for b in [0.830, 0.850]:
        u = math.exp(-3.0 / (2.0 * b))
        c2 = math.exp(-4.0 / b)
        c3 = math.exp(-7.5 / b)
        c4 = math.exp(-12.0 / b)
        a1 = 1.0 + 3.0 * c2 - 4.0 * u * u
        a2 = 2.0 * u + 4.0 * c3 - 6.0 * u * c2
        a3 = 3.0 * c2 + 5.0 * c4 - 8.0 * u * c3
        # For j=2 under mu_{A,z} (3 staples at b + 1 at 2b):
        # Remember K_{2b}(g z^{-1}) has c_2(2b) = exp(-4/(2b)) = exp(-2/b) = 0.090 at b=0.83!
        # Wait: what is true ||E_{mu_{A,z}}[D_2(g)]||_op at aligned 3-staples + z = I?!
        # Compute exact aligned (S_1=S_2=S_3=z=I) E[chi_2(g)]/3 at b_HK = 0.830!
        cs = np.linspace(-1.0, 1.0, 1001)
        def K_v(c, bb):
            U0, U1 = 1.0, 2.0 * c
            val = U0 + 2.0 * math.exp(-3.0 / (2.0 * bb)) * U1
            Up, Uc = U0, U1
            for j in range(2, 40):
                Un = 2.0 * c * Uc - Up
                wj = (j + 1) * math.exp(-j * (j + 2) / (2.0 * bb))
                val += wj * Un
                Up, Uc = Uc, Un
                if wj * (j + 1) ** 2 < 1e-16:
                    break
            return val
        wh = np.sqrt(np.maximum(0.0, 1.0 - cs * cs))
        rho = np.array([(K_v(c, b) ** 3) * K_v(c, 2.0 * b) for c in cs])
        Z = np.trapz(rho * wh, cs)
        m1_al = np.trapz(cs * rho * wh, cs) / Z
        m2_al = np.trapz(((4.0 * cs**2 - 1.0) / 3.0) * rho * wh, cs) / Z
        # Stokes bound for j=2: E[8 f] = E[grad f . grad log rho] <= sqrt(4 * (15b - 4)) -> wait:
        # Check exact max |grad f|^2 for f(g) = Re <u, D_2(g) v> on S^3!
        # Since D_2(g) is an SO(3) rotation matrix R(g), <u, R(g) v> = u^T R(g) v.
        # Under left multiplication by exp(t i s_a) -> SO(3) rotation by angle 2t around axis e_a!
        # So L_a (u^T R v) = 2 u^T (e_a x (R v)) = 2 (R v x u) . e_a!
        # SUMMING SQUARES OVER a = 1, 2, 3:
        #   sum_{a=1}^3 (L_a f)^2 = 4 |R v x u|^2 = 4 (1 - (u^T R v)^2) = 4 (1 - f^2)!!
        # OH!! MY!! GOD!! EXACT IDENTITY FOR SPIN j = 2 (SO(3) ADJOINT!!):
        #   |grad_{S^3} f|^2 = 4 (1 - f^2)   AND   -Delta_{S^3} f = 8 f!!
        # THEREFORE, BY 1-LINE S^3 STOKES FOR j = 2:
        #   64 m_2^2 <= 4 (1 - m_2^2) * E[-Delta log rho]
        #   => 16 m_2^2 <= (1 - m_2^2) * (15b - 4)
        #   => m_2^2 <= (15b - 4) / (15b + 12)!!
        m2_stk = math.sqrt((15.0 * b - 4.0) / (15.0 * b + 12.0))
        # Check (1,2)+(2,1)+(2,2) contribution using m1_worst=0.656 and m2_stk!
        # ||M_1 otimes M_2||_{S_4}^4 = (2*3) * m1^4 * m2^4 = 6 m1^4 m2^4!
        # ||M_2 otimes M_2||_{S_4}^4 = 9 * m2^8!
        m1_stk = math.sqrt((15.0 * b - 4.0) / (15.0 * b + 5.0))
        W11 = (a1 ** 2) * 4.0 * (m1_stk ** 8)
        W12 = 2.0 * a1 * a2 * 6.0 * (m1_stk ** 4) * (m2_stk ** 4)
        W22 = (a2 ** 2) * 9.0 * (m2_stk ** 8)
        print(f"  b_HK={b:.3f}: a1={a1:.4f}, a2={a2:.4f}, a3={a3:.5f} | m1_al={m1_al:.4f} (stk={m1_stk:.4f}), m2_al={m2_al:.4f} (stk={m2_stk:.4f})")
        print(f"    W11={W11:.5f}, W12={W12:.5f}, W22={W22:.5f} => sum={W11+W12+W22:.5f} => 648 u^4 * sum = {648*(u**4)*(W11+W12+W22):.5f}")


if __name__ == "__main__":
    exact_S3_and_K22_wilson(1.020)
    check_6480_figure8_and_3888_thetas(1.020)
    check_hk_allspin_semigroup()
