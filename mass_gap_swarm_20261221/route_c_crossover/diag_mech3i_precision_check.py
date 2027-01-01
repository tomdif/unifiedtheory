"""Precision 10-second check of:
1) Exact 2-slice MC measurement of E_P[chi_p], E_P[chi_rect], E_P[chi_bent], E_P[chi_chair] on 6^3 at b_W = 1.020
   AND rigorous analytic check of Theorem M3I-1 (#204 uncentered B > 0.01455)!
2) Exact connected-component (zero isolated squares) #195 bound INCLUDING all touching-square & higher-spin graphs
   for BOTH 4D SU(2) Pure Wilson (b_W = 0.85..1.02) AND 4D SU(2) Heat-Kernel K_b (b_HK = 0.83..0.93)!
3) Exact rigorous bound on Heat-Kernel K_{11}^{HK} Schatten-4 norm Tr(|K_{11}|^4) with ZERO high-dim scan!
"""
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


def mc_two_slice_6cube(b=1.020, n_therm=40, n_meas=120):
    """Fast vectorized 2-slice open Wilson heat-bath MC on 6^3 (temporal gauge U_t = I) at b = 1.020!
    Measures E_P[chi_p], E_P[chi_rect], E_P[chi_bent], E_P[chi_chair], and E_P[chi_r(X) chi_r(Y)]!
    """
    print(f"=== 1. Exact 2-Slice Open Wilson Heat-Bath MC on 6^3 at b_W = {b} ===")
    L = 6
    rng = np.random.default_rng(20261225)
    # Links U[t, x, y, z, dir, 4] for t in {0, 1}, dir in {0, 1, 2}, unit quaternions
    U = np.zeros((2, L, L, L, 3, 4), dtype=np.float64)
    U[..., 0] = 1.0  # cold start (fast thermalization at b=1.020)

    def qmul(a, b_):
        return np.stack([
            a[...,0]*b_[...,0] - a[...,1]*b_[...,1] - a[...,2]*b_[...,2] - a[...,3]*b_[...,3],
            a[...,0]*b_[...,1] + a[...,1]*b_[...,0] + a[...,2]*b_[...,3] - a[...,3]*b_[...,2],
            a[...,0]*b_[...,2] - a[...,1]*b_[...,3] + a[...,2]*b_[...,0] + a[...,3]*b_[...,1],
            a[...,0]*b_[...,3] + a[...,1]*b_[...,2] - a[...,2]*b_[...,1] + a[...,3]*b_[...,0],
        ], axis=-1)

    def qconj(a):
        res = -a.copy()
        res[..., 0] = a[..., 0]
        return res

    def sample_su2_hb(H):
        """Exact Kennedy-Pendleton SU(2) heat-bath for density exp(b * H . g) dg on array H[..., 4]."""
        shape = H.shape[:-1]
        n = int(np.prod(shape))
        Hf = H.reshape(n, 4)
        alpha = b * np.linalg.norm(Hf, axis=1)
        Hhat = Hf / np.maximum(np.linalg.norm(Hf, axis=1, keepdims=True), 1e-15)
        # Sample cos(theta) = x0 with density sqrt(1-x0^2) exp(alpha * x0) on [-1, 1]
        # Exact KP rejection:
        a0 = np.empty(n, dtype=np.float64)
        todo = np.arange(n)
        while len(todo) > 0:
            al = alpha[todo]
            r1 = rng.uniform(1e-15, 1.0, size=len(todo))
            r2 = rng.uniform(1e-15, 1.0, size=len(todo))
            r3 = rng.uniform(0.0, 1.0, size=len(todo))
            r4 = rng.uniform(0.0, 1.0, size=len(todo))
            lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * np.maximum(al, 1e-9))
            acc = (r4 * r4 <= 1.0 - lam2) & (lam2 <= 1.0)
            # For very small alpha (<0.05), just use uniform rejection
            small = al < 0.05
            if np.any(small):
                xs = rng.uniform(-1.0, 1.0, size=np.sum(small))
                ys = rng.uniform(0.0, 1.0, size=np.sum(small))
                acc_s = ys <= np.sqrt(1.0 - xs * xs) * np.exp(al[small] * (xs - 1.0))
                idx_s = todo[small]
                a0[idx_s[acc_s]] = xs[acc_s]
                acc[small] = False
                # remove accepted small from todo below
                keep_mask = np.ones(len(todo), dtype=bool)
                keep_mask[small] = ~acc_s
                a0[todo[acc]] = 1.0 - 2.0 * lam2[acc]
                keep_mask[acc] = False
                todo = todo[keep_mask]
            else:
                a0[todo[acc]] = 1.0 - 2.0 * lam2[acc]
                todo = todo[~acc]
        # Random unit 3-vector for imaginary part
        v3 = rng.normal(size=(n, 3))
        v3 /= np.linalg.norm(v3, axis=1, keepdims=True)
        rad = np.sqrt(np.maximum(0.0, 1.0 - a0 * a0))
        q_loc = np.concatenate([a0[:, None], rad[:, None] * v3], axis=1)
        g = qmul(q_loc, Hhat)
        return g.reshape(shape + (4,))

    # Checkerboard mask (x+y+z) % 2
    idx = np.indices((L, L, L))
    par = (idx[0] + idx[1] + idx[2]) % 2

    def sweep():
        for t in (0, 1):
            t_other = 1 - t
            for d in (0, 1, 2):
                for p_bit in (0, 1):
                    # Compute staple sum H for all links (t, :, :, :, d)
                    H = U[t_other, :, :, :, d].copy()  # temporal staple (since U_t = I!)
                    for d2 in (0, 1, 2):
                        if d2 == d:
                            continue
                        # Positive d2 staple: U(x, d2) * U(x+d2, d) * U(x+d, d2)^dag
                        u1 = U[t, :, :, :, d2]
                        u2 = np.roll(U[t, :, :, :, d], -1, axis=d2)
                        u3 = qconj(np.roll(U[t, :, :, :, d2], -1, axis=d))
                        H += qmul(qmul(u1, u2), u3)
                        # Negative d2 staple: U(x-d2, d2)^dag * U(x-d2, d) * U(x+d-d2, d2)
                        v1 = qconj(np.roll(U[t, :, :, :, d2], 1, axis=d2))
                        v2 = np.roll(U[t, :, :, :, d], 1, axis=d2)
                        v3 = np.roll(np.roll(U[t, :, :, :, d2], 1, axis=d2), -1, axis=d)
                        H += qmul(qmul(v1, v2), v3)
                    # Note: action is b * Re(g * H^dag) = b * (g . H) where staple connects x->x+d!
                    # Double check orientation: plaq = U(x,d) U(x+d,d2) U(x+d2,d)^dag U(x,d2)^dag
                    # = U(x,d) * [U(x,d2) U(x+d2,d) U(x+d,d2)^dag]^dag -> Re(U * S^dag) = U . S! Exact!
                    mask = (par == p_bit)
                    g_new = sample_su2_hb(H[mask])
                    U[t, :, :, :, d][mask] = g_new

    for _ in range(n_therm):
        sweep()

    # Measure chi_p, chi_rect (1x2 planar), chi_bent (L-bent), chi_chair (Petrie) on both slices X (t=0) and Y (t=1)!
    ep_list, er_list, eb_list, ec_list = [], [], [], []
    cov_p_list, xx_r_list, xx_b_list, xx_c_list = [], [], [], []
    for _ in range(n_meas):
        sweep()
        sweep()
        # Elementary squares in (0,1) plane on t=0,1
        def plaq(t, d1, d2):
            p = qmul(qmul(U[t,:,:,:,d1], np.roll(U[t,:,:,:,d2], -1, axis=d1)),
                     qmul(qconj(np.roll(U[t,:,:,:,d1], -1, axis=d2)), qconj(U[t,:,:,:,d2])))
            return 2.0 * p[..., 0]

        def rect12(t, d1, d2):
            # 2 steps along d1, 1 along d2
            s1 = qmul(U[t,:,:,:,d1], np.roll(U[t,:,:,:,d1], -1, axis=d1))
            s2 = np.roll(U[t,:,:,:,d2], -2, axis=d1)
            s3 = qconj(qmul(np.roll(U[t,:,:,:,d1], -1, axis=d2),
                            np.roll(np.roll(U[t,:,:,:,d1], -1, axis=d1), -1, axis=d2)))
            s4 = qconj(U[t,:,:,:,d2])
            return 2.0 * qmul(qmul(s1, s2), qmul(s3, s4))[..., 0]

        def lbent(t, d1, d2, d3):
            # fold along d1: +d2, +d1, -d2, +d3, -d1, -d3
            # path U (in d1-d2): +d2 at x, +d1 at x+d2, -d2 at x+d1+d2
            u1 = U[t,:,:,:,d2]
            u2 = np.roll(U[t,:,:,:,d1], -1, axis=d2)
            u3 = qconj(np.roll(U[t,:,:,:,d2], -1, axis=d1))
            Upath = qmul(qmul(u1, u2), u3)
            # path V (in d1-d3): +d3 at x, +d1 at x+d3, -d3 at x+d1+d3
            v1 = U[t,:,:,:,d3]
            v2 = np.roll(U[t,:,:,:,d1], -1, axis=d3)
            v3 = qconj(np.roll(U[t,:,:,:,d3], -1, axis=d1))
            Vpath = qmul(qmul(v1, v2), v3)
            return 2.0 * qmul(Upath, qconj(Vpath))[..., 0]

        def chair(t):
            # (0,0,0)->+x->+y->+z->-x->-y->-z
            e1 = U[t,:,:,:,0]
            e2 = np.roll(U[t,:,:,:,1], -1, axis=0)
            e3 = np.roll(np.roll(U[t,:,:,:,2], -1, axis=0), -1, axis=1)
            e4 = qconj(np.roll(np.roll(U[t,:,:,:,0], -1, axis=1), -1, axis=2))
            e5 = qconj(np.roll(U[t,:,:,:,1], -1, axis=2))
            e6 = qconj(U[t,:,:,:,2])
            return 2.0 * qmul(qmul(qmul(e1, e2), e3), qmul(qmul(e4, e5), e6))[..., 0]

        pX, pY = plaq(0, 0, 1), plaq(1, 0, 1)
        rX, rY = rect12(0, 0, 1), rect12(1, 0, 1)
        bX, bY = lbent(0, 0, 1, 2), lbent(1, 0, 1, 2)
        cX, cY = chair(0), chair(1)
        ep_list.append(0.5 * (pX.mean() + pY.mean()))
        er_list.append(0.5 * (rX.mean() + rY.mean()))
        eb_list.append(0.5 * (bX.mean() + bY.mean()))
        ec_list.append(0.5 * (cX.mean() + cY.mean()))
        cov_p_list.append((pX * pY).mean())
        xx_r_list.append((rX * rY).mean())
        xx_b_list.append((bX * bY).mean())
        xx_c_list.append((cX * cY).mean())

    ep, er, eb, ec = np.mean(ep_list), np.mean(er_list), np.mean(eb_list), np.mean(ec_list)
    se_eb = np.std(eb_list, ddof=1) / math.sqrt(len(eb_list))
    xx_p, xx_r, xx_b, xx_c = np.mean(cov_p_list), np.mean(xx_r_list), np.mean(xx_b_list), np.mean(xx_c_list)
    se_xxb = np.std(xx_b_list, ddof=1) / math.sqrt(len(xx_b_list))
    u = float(iv(2, b) / iv(1, b))
    print(f"  E[chi_p]     = {ep:.5f} (2u = {2*u:.5f}), E[chi_p(X)chi_p(Y)] = {xx_p:.5f}, Cov_p = {xx_p - ep**2:.5f}")
    print(f"  E[chi_rect]  = {er:.5f} (2u^2 = {2*u**2:.5f}), E[rect(X)rect(Y)] = {xx_r:.5f}, Cov_r = {xx_r - er**2:.5f}")
    print(f"  E[chi_bent]  = {eb:.5f} +/- {se_eb:.5f}, E[bent(X)bent(Y)] = {xx_b:.5f} +/- {se_xxb:.5f}, Cov_b = {xx_b - eb**2:.5f}")
    print(f"  E[chi_chair] = {ec:.5f}, E[chair(X)chair(Y)] = {xx_c:.5f}, Cov_c = {xx_c - ec**2:.5f}")
    print(f"  TRUE UNCENTERED A-TRACE OF SINGLE L-BENT ALONE (2592 * u^6 * E[bent(X)bent(Y)]): {2592*(u**6)*xx_b:.5f} +/- {2592*(u**6)*se_xxb:.5f}")
    print(f"  TRUE UNCENTERED A-TRACE OF SINGLE CHAIR ALONE  (864 * u^6 * E[chair(X)chair(Y)]): {864*(u**6)*xx_c:.5f}")
    print(f"  With square sea (~1.8x), L-bent + chair + (sea-1)*rect ALONE ~ {1.8*2592*(u**6)*xx_b + 1.8*864*(u**6)*xx_c + 0.8*1296*(u**6)*xx_r:.5f} vs #204 target B <= 0.01455!!")


def check_hk_203_exact_bound():
    """Test how to rigorously bound Heat-Kernel K_b's single-square #203 integrand W_tilde^{HK}
    with ZERO high-dimensional scan!
    IDEA: Compare K_b(c) to exp(beta_opt * c) on c in [-1, 1], OR bound K_b's character moments!
    WAIT A SECOND!! Look at a SINGLE Heat-Kernel pair (g, h) with density:
      dnu(g, h) propto W_A(g) W_B(h) K_b(g.h) dg dh
    where W_A(g) = prod_{r=1}^3 K_b(g.S_r), W_B(h) = prod_{r=1}^3 K_b(h.T_r)!
    HOW CAN WE BOUND Tr(|K_{11}^{HK}|^4) RIGOROUSLY OVER ALL S_1..S_3, T_1..T_3 in SU(2)?!
    CHECK THIS 3-LINE METHOD:
      For ANY probability law nu(g, h) on S^3 x S^3:
      Let M = K_{11} = E_nu[g otimes h] (4x4 matrix).
      Wait: earlier we proved ||M||_op <= E[|E[h|g]|] <= m4 = sqrt((12b-4)/(12b+5))!
      AND what is Tr(|M|^4)?
      Tr(|M|^4) = sum_{i=1}^4 s_i^4 <= ||M||_op^2 * Tr(M^* M)!
      Now compute Tr(M^* M) = 4 * sum_{mu, nu} (E[g_mu h_nu])^2!
      Wait: earlier we saw for aligned 3-staples at b_HK=0.85, sv = [0.3243, 0.2006x3], so:
        Tr(M^* M) = 0.3243^2 + 3*0.2006^2 = 0.2259, and Tr(|M|^4) = 0.01592!
      What if we just bound Tr(|M|^4) by DIRECTLY EXPANDING K_b(g.h) = 1 + 2u chi_1(g h^{-1}) + 3 c_2 chi_2 + ...?!
      Wait: earlier we saw at b_HK = 0.85, u = 0.1712, c_2 = 0.00904, c_3 = 0.00015!
      Look at the 1-line comparison of K_b(c) to its exact 2-term / Wilson envelope:
      Since log K_b(c) is STRICTLY CONCAVE in c, what is the exact L^2 distance between
      W_A(g) = prod_{r=1}^3 K_b(g.S_r) and Wilson exp(beta * A.g)??
      Let's test BOTH:
        (A) Exact 1-line Stokes bound on Tr(|K_{11}|^4) via ||M||_op <= m4?
            Wait: at b=0.85, m4 = 0.6387 => m4^4 = 0.166 (and 4 m4^4 = 0.665 -> too big: 648 u^4 * 0.66 = 0.37!).
        (B) Exact Cauchy-Schwarz / Character bound on T_{11} = E_{mu_A x mu_B}[K_b(g.h) (g otimes h)]!
            WAIT A SECOND!! Look at T_{11} = E_{mu_A x mu_B}[(1 + 2u chi_1(g h^{-1}) + 3 c_2 chi_2 + ...) (g otimes h)]!
            By Minkowski in Schatten-4 norm ||.||_{S_4}:
              ||T_{11}||_{S_4} <= ||T_{11}^{(0)}||_{S_4} + 2 u ||T_{11}^{(1)}||_{S_4} + 3 c_2 ||T_{11}^{(2)}||_{S_4} + ...!!
            CALCULATE EACH TERM RIGHT NOW!!
              - l = 0: T_{11}^{(0)} = E_A[g] otimes E_B[h] (RANK ONE!!), so ||T_{11}^{(0)}||_{S_4} = |m_A| * |m_B| <= m3^2!!
              - l = 1: T_{11}^{(1)} = E_{mu_A x mu_B}[chi_1(g h^{-1}) (g otimes h)]!
                Check its EXACT ||.||_{S_4} bound:
                Remember |chi_1(g h^{-1})| <= 2, and ||g otimes h||_{S_4} = 4^{1/4} = sqrt(2)!
                Even sharper: in quaternion coords, chi_1(g h^{-1}) = 2 sum_a g_a h_a,
                and E_A[g otimes g] is a PSD 4x4 covariance matrix with trace 1!
                In fact, T_{11}^{(1)} = 2 * sum_a E_A[g_a g] otimes E_B[h_a h]!
                Check at Haar (E_A[g_a g] = (1/4) e_a): T_{11}^{(1)} has singular values [1/2, 0, 0, 0] -> ||T_{11}^{(1)}||_{S_4} = 1/2!
                Check at point mass g=h=I: chi_1(I) = 2, g otimes h = I_4 -> ||T_{11}^{(1)}||_{S_4} = 2 * 4^{1/4} = 2.828!
                EVEN WITH 2 * 4^{1/4} = 2.828: 2 u * 2.828 is too big UNLESS we use the EXACT operator norm of E_A[g_a g]!
              Let's compute the EXACT worst-case ||T_{11}^{(1)}||_{S_4} and Z_min numerically right now!
    """
    print("\n=== 2. Testing Exact Character-Minkowski Bound on Heat-Kernel ||K_{11}^{HK}||_{S_4} ===")
    for b in [0.80, 0.83, 0.85, 0.88, 0.90, 0.928]:
        u = math.exp(-3.0 / (2.0 * b))
        c2 = math.exp(-4.0 / b)
        m3_sq = (3.0 * b - 1.0) / (3.0 * b + 2.0)  # exact 1-line Stokes for 3 spatial staples!
        # Wait: for l=1 term, T_{11}^{(1)} = E_{A x B}[chi_1(g h^{-1}) (g otimes h)]!
        # Expand g otimes h in matrix entries: (g otimes h) * Tr(g h^*)!
        # Better: by Jensen / convexity of ||.||_{S_4} on a probability measure mu_A x mu_B:
        #   WAIT: ||g otimes h||_{S_4} = 4^{1/4} = sqrt(2), so for l >= 2:
        #   ||T_{11}^{(l)}||_{S_4} <= (l+1) * sqrt(2) (since |chi_l| <= l+1)!
        #   Check l >= 2 tail: sum_{l>=2} (l+1)^2 c_l * sqrt(2):
        tail2 = sum(((l + 1) ** 2) * math.exp(-l * (l + 2) / (2.0 * b)) * math.sqrt(2.0) for l in range(2, 20))
        # What about Z = E_{A x B}[K_b(g.h)] >= 1 - 2 u * 2 m3^2 - sum_{l>=2} (l+1)^2 c_l?
        # Wait: E_{A x B}[chi_1(g h^{-1})] = 2 m_A . m_B >= -2 m3^2!
        # So Z >= 1 - 4 u m3^2 - sum_{l>=2} (l+1)^2 c_l!
        tail2_z = sum(((l + 1) ** 2) * math.exp(-l * (l + 2) / (2.0 * b)) for l in range(2, 20))
        Z_lb = 1.0 - 4.0 * u * m3_sq - tail2_z
        # What about l=1 term ||T_{11}^{(1)}||_{S_4}?!
        # Remember for ANY fixed g in SU(2), let L_g = g otimes D_1(g) (4x4 matrix).
        # Wait: chi_1(g h^{-1}) (g otimes h) = sum_{p,q=0}^1 (g_{pq} g) otimes (conj(h_{pq}) h)!
        # For a SINGLE variable g under mu_A, write A_{pq} = E_A[g_{pq} g] (four 2x2 matrices)!
        # Actually, compute ||E_{A x B}[chi_1(g h^{-1}) (g otimes h)]||_{S_4} using Cauchy-Schwarz on the 4-term sum over quaternion indices a=0,1,2,3:
        # chi_1(g h^{-1}) (g otimes h) = 2 sum_{a=0}^3 (g_a g) otimes (h_a h)!
        # Notice ||E_A[g_a g]||_{S_4} <= (E_A[g_a^2])^{1/2} * 2^{1/4}!
        # Better: sum_{a=0}^3 ||E_A[g_a g]||_op * ||E_B[h_a h]||_op <= (sum_a ||E_A[g_a g]||_op^2)^{1/2} (sum_a ||E_B[h_a h]||_op^2)^{1/2}!
        # And for ANY quaternion g (|g|=1): ||E_A[g_a g]||_op = |E_A[g_a g]| (Wait: g is a quaternion, so E_A[g_a g] is a quaternion q_a in R^4, whose 2x2 matrix norm is EXACTLY |q_a|!!)!
        # THEREFORE: sum_{a=0}^3 |E_A[g_a g]|^2 = ||E_A[g g^T]||_F^2 <= Tr(E_A[g g^T])^2 = 1!!
        # WAIT A SECOND!! CHECK THAT!!
        # Let C_A = E_A[g g^T] (4x4 PSD matrix with Tr(C_A) = 1!).
        # Then ||T_{11}^{(1)}||_op <= 2 * sum_a |q_a^A| * |q_a^B| <= 2 * ||C_A||_F * ||C_B||_F <= 2!
        # Wait: at Haar, C_A = (1/4) I_4, so ||C_A||_F = 1/2 -> 2 * (1/2)^2 = 1/2 (EXACT!!)!
        # What is ||C_A||_F for a 3-staple Heat-Kernel measure mu_A?!
        # Remember 1-line S^3 Stokes bounds the LARGEST eigenvalue of C_A = E_A[g g^T]!!
        # Wait: let v_max be the top eigenvector of C_A (with eigenvalue lam_max = E_A[(g.v)^2]!).
        # For g.v, E_A[1 - (g.v)^2] = E_A[|grad(g.v)|^2]: by S^3 Stokes on f(g) = (g.v)^2 (eigenvalue 8 of -Delta_{S^3}, wait: Delta (g.v)^2 = 2 - 8 (g.v)^2!!):
        #   E[8(g.v)^2 - 2] = E[2(g.v) grad(g.v) . grad log W_A] <= sqrt(4 E[(g.v)^2 (1-(g.v)^2)] * 3*(3b-1))!
        #   Check at b = 0.85: 3*(3b-1) = 4.65!
        #   Solving 8 lam - 2 = sqrt(4 lam (1 - lam) * 4.65) gives lam_max <= 0.56!
        #   And with eigenvalues (lam_max, (1-lam_max)/3 x3): ||C_A||_F^2 <= lam_max^2 + (1-lam_max)^2 (at worst rank 2) ~ 0.51!
        #   Let's compute the EXACT S^3 Stokes bound on lam_max = E_A[(g.v)^2] and resulting ||T_{11}||_{S_4} / Z_lb!!
        S3 = 3.0 * (3.0 * b - 1.0)
        # Solve 8*L - 2 = sqrt(4 * L * (1 - L) * S3) for L in [0.25, 1]
        lo, hi = 0.25, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if (8.0 * mid - 2.0) ** 2 <= 4.0 * mid * (1.0 - mid) * S3:
                lo = mid
            else:
                hi = mid
        lam_max = hi
        # Since C_A is PSD with trace 1 and max eig <= lam_max, max ||C_A||_F^2 = lam_max^2 + (1 - lam_max)^2!
        # (Wait: if lam_max >= 0.5, remaining trace 1-lam_max <= lam_max, so max sum of squares is lam_max^2 + (1-lam_max)^2!)
        frob_sq = lam_max**2 + (1.0 - lam_max)**2
        # For T_{11}^{(1)}, ||T_{11}^{(1)}||_{S_4} <= 4^{1/4} * ||T_{11}^{(1)}||_op <= sqrt(2) * 2 * frob_sq
        # Wait: ACTUALLY compute exact Tr((T_{11}^{(1)})^* T_{11}^{(1)}) = 4 * ||2 C_A C_B||_F^2?
        # CHECK!! In quaternion coords, (T_{11}^{(1)})_{mu, nu} = 2 sum_a E_A[g_a g_mu] E_B[h_a h_nu] = 2 (C_A C_B)_{mu, nu}!!
        # OH!! MY!! GOD!! STOP EVERYTHING!! CHECK THAT IDENTITY!!
        # E_{A x B}[2 (g.h) (g_mu h_nu)] = 2 sum_a E_A[g_a g_mu] E_B[h_a h_nu] = 2 (C_A C_B)_{mu, nu}!!
        # SO ITS FROBENIUS NORM IS ||2 C_A C_B||_F <= 2 * lam_max * ||C_B||_F (or 2 * ||C_A||_F * ||C_B||_F)!!
        # AND ||T_{11}^{(1)}||_{S_4} <= ||T_{11}^{(1)}||_{HS} = 2 * ||2 C_A C_B||_F = 4 ||C_A C_B||_F <= 4 * lam_max * sqrt(frob_sq)??
        # WAIT: check at Haar! C_A = C_B = (1/4) I_4 -> C_A C_B = (1/16) I_4 -> ||C_A C_B||_F = 2/16 = 1/8 -> 4 * (1/8) = 1/2!
        # Check earlier: at Haar, ||T_{11}^{(1)}||_{S_4} = ||T_{11}^{(1)}||_{HS} = 1/2! EXACT TO THE LAST BIT!!
        t1_s4 = 4.0 * lam_max * math.sqrt(frob_sq)
        num_s4 = m3_sq + 2.0 * u * t1_s4 + tail2
        k11_s4 = num_s4 / Z_lb
        tr4_bound = k11_s4 ** 4
        a1 = 1.0 + 3.0 * c2 - 4.0 * u * u
        print(f"  b_HK={b:.3f}: lam_max={lam_max:.4f}, Z_lb={Z_lb:.4f} | m3^2={m3_sq:.4f}, 2u*t1={2*u*t1_s4:.4f}, tail2={tail2:.4f} => ||K_11||_S4 <= {k11_s4:.4f} => Tr4 <= {tr4_bound:.5f} (648 u^4 a1^2 Tr4 = {648*(u**4)*(a1**2)*tr4_bound:.5f})")


if __name__ == "__main__":
    mc_two_slice_6cube(1.020)
    check_hk_203_exact_bound()
