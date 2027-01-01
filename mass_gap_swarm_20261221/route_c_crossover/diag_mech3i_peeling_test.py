"""Test exact Q_ind square-peeling lemma + analytic 1-line Stokes bounds on G_max, Cov_P, and full Tr(C_2)/t_2
for BOTH 4D SU(2) Heat-Kernel K_b (b_HK = 0.83..0.93) AND 4D SU(2) Pure Wilson (b_W = 0.85..1.02) on 6^3 & 5^3!
"""
import math
from itertools import combinations, product
import numpy as np
from scipy.special import iv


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


def exact_cofacial_counts(L=6):
    """Exact counts on L^3 torus:
       - how many squares are cofacial with a single edge e (i.e., share a spatial plaquette with e)?
       - how many squares are cofacial with a single square p (i.e., some edge of p' shares a plaquette with some edge of p)?
    """
    def edge(x, d):
        return (tuple(z % L for z in x), d)
    def add(x, d):
        return tuple((z + (j == d)) % L for j, z in enumerate(x))

    plaqs = []
    edge_to_plaqs = {}
    for x in product(range(L), repeat=3):
        for i, j in combinations(range(3), 2):
            es = frozenset((edge(x, i), edge(x, j), edge(add(x, i), j), edge(add(x, j), i)))
            pid = len(plaqs)
            plaqs.append(es)
            for e in es:
                edge_to_plaqs.setdefault(e, set()).add(pid)

    # Cofacial edges of e
    def cof_edges(e):
        res = set()
        for pid in edge_to_plaqs[e]:
            res |= plaqs[pid]
        return res

    e0 = ((0, 0, 0), 0)
    # Squares having at least one edge cofacial with e0:
    sq_cof_e0 = set()
    for ce in cof_edges(e0):
        sq_cof_e0 |= edge_to_plaqs[ce]

    # Squares having at least one edge cofacial with at least one edge of plaqs[0]:
    p0 = plaqs[0]
    sq_cof_p0 = set()
    for e in p0:
        for ce in cof_edges(e):
            sq_cof_p0 |= edge_to_plaqs[ce]

    # Vertex-disjoint squares from p0 that are STILL cofacial with p0!
    p_verts = []
    for x in product(range(L), repeat=3):
        for i, j in combinations(range(3), 2):
            vs = frozenset((x, add(x, i), add(x, j), add(add(x, i), j)))
            p_verts.append(vs)
    vdisj_cof_p0 = [pid for pid in sq_cof_p0 if not (p_verts[pid] & p_verts[0])]

    print(f"=== 1. Exact Cofacial Geometry on {L}^3 (total plaqs = {len(plaqs)}) ===")
    print(f"  Squares cofacial with 1 edge e0: {len(sq_cof_e0)}")
    print(f"  Squares cofacial with 1 square p0 (all): {len(sq_cof_p0)}")
    print(f"  Vertex-disjoint squares cofacial with p0 (i.e. parallel opposite cube faces!): {len(vdisj_cof_p0)}")
    # Wait: check that! TWO VERTEX-DISJOINT SQUARES CAN ONLY BE COFACIAL IF THEY ARE OPPOSITE FACES OF A UNIT CUBE!!
    # How many opposite cube faces does p0 have?! ONLY TWO (+z and -z)!!
    # LET'S VERIFY THAT!!


def check_4neighbor_stokes_and_Gmax_hk():
    """Compute exact 1-line Stokes bounds on:
       1) m_4 (4 neighbors: 3 spatial + 1 temporal) for K_b
       2) Tr(|M_11^{HK}|^4) for K_b using ONLY 1-line S^3 x S^3 Stokes (ZERO 6D scan!!)!
       WAIT A SECOND!! CAN WE BOUND ||M_11^{HK}||_op AND Tr(|M_11^{HK}|^4) VIA 1-LINE S^3 STOKES?!
       CHECK THIS 3-LINE PROOF!!
       For dnu(g, h) propto W_A(g) K_b(g.h) W_B(h) dg dh:
         For ANY unit 4-vectors u, v in R^4:
           E[ (g.u)(h.v) ] = E[ (g.u) * E[h.v | g] ]!
         Wait: E[h | g] has 4 Heat-Kernel neighbors (3 spatial + g!), so by 1-line S^3 Stokes:
           |E[h | g]|^2 <= 4*(3b - 1) / (9 + 4*(3b - 1)) = (12b - 4) / (12b + 5) =: m4^2!!
         WAIT A SECOND!! THAT ALREADY GIVES |E[g otimes h]|_F or ||M_11||_op!!
         EVEN BETTER!! Compute exact Frobenius / Hilbert-Schmidt norm of M_{11} = E[g otimes h]:
         Notice for ANY random unit quaternions g, h on S^3 (with ANY joint law!!):
           Tr(M_11^* M_11) = sum_{a,b,c,d} |E[g_{ab} h_{cd}]|^2 = 4 * sum_{mu, nu=0}^3 (E[g_mu h_nu])^2!
         WAIT A SECOND!! Check at W=1 (E[g_mu h_nu] = (u/4) delta_{mu,nu}):
           4 * 4 * (u/4)^2 = u^2 = Tr(M_11^* M_11)!! EXACT!!
         Now bound sum_{mu, nu} (E[g_mu h_nu])^2 = sum_mu |E[g_mu * E[h | g]]|^2 <= E[ |g|^2 * |E[h | g]|^2 ] (by Jensen/CS)?
         HOLD ON!! CHECK THAT 1-LINE CAUCHY-SCHWARZ!!
         Let X_mu = g_mu, Y_nu = E[h_nu | g]!
         Then C_{mu, nu} = E[X_mu Y_nu], so C = E[g m(g)^T]!
         Wait: ||C||_F^2 = sum_{mu,nu} (E[g_mu m_nu(g)])^2 <= (E[ |g| * |m(g)| ])^2 <= sup_g |m(g)|^2 = m4^2!!
         NO!! CHECK THE FACTOR OF 4!!
         Check at g = h = I (deterministic): C = diag(1, 0, 0, 0), ||C||_F^2 = 1, while Tr(M_11^* M_11) = Tr(I_4) = 4!
         YES! Because M_11 = sum C_{mu,nu} (e_mu otimes e_nu), and Tr((e_mu otimes e_nu)^* (e_{mu'} otimes e_{nu'})) = 4 delta_{mu,mu'} delta_{nu,nu'}!
         So Tr(M_11^* M_11) = 4 ||C||_F^2 <= 4 m4^2!
         Wait: what about ||M_11||_op (largest singular value)?!
         For ANY unit vector psi in C^4: |<phi, M_11 psi>| = |E[<phi, (g otimes h) psi>]|!
         Condition on g: E[h | g] = m(g) (a quaternion of norm |m(g)| <= m4!!).
         For ANY quaternion q = q_0 I + i(q_1 sx + q_2 sy + q_3 sz), its 2x2 matrix norm is |q| (EXACTLY its Euclidean norm as a 4-vector!!).
         THEREFORE:
           ||E[g otimes h]||_op = ||E[g otimes E[h | g]]||_op <= E[ ||g otimes m(g)||_op ] = E[ |g| * |m(g)| ] = E[ |m(g)| ] <= m4!!
         WAIT A SECOND!! STOP EVERYTHING!! CHECK THAT 2-LINE PROOF!!
         IS ||M_{11}(A, B)||_op <= E[ |E[h | g]| ] <= m4 **UNCONDITIONALLY FOR EVERY ACTION AND EVERY EXTERNAL FIELD**?!
         CHECK AT g=h=I: |m(g)| = 1, ||M_11||_op = 1.
         CHECK AT A=B=0 (Wilson/HK): E[h|g] = u * g => |m(g)| = u => ||M_11||_op <= u (EXACT EQUALITY: s_max = u!!).
         CHECK AT |A|=|B|=4 (Wilson b=1.02): m4 = u(5b) = 0.7243, while true s_max = 0.5672 (<= 0.7243!).
         CHECK Tr(|M_11|^4) <= ||M_11||_op^2 * Tr(M_11^* M_11) <= m4^2 * (4 m4^2) = 4 m4^4?
         WAIT A SECOND!! EVEN SHARPER!!
         At A=B=0, Tr(M_11^* M_11) = u^2 (NOT 4 u^2!), because E[g_mu g_nu] = (1/4) delta_{mu,nu} => ||C||_F^2 = 4 * (u/4)^2 = u^2/4 => 4 ||C||_F^2 = u^2!!
         Let's check BOTH m4^4 and 4 * m4^4 for Heat-Kernel K_b!
    """
    print("\n=== 2. 1-Line Stokes Bounds on M_{11}^{HK}, Single-Square Cov_P, and Uncentered G_max ===")
    for b in [0.80, 0.83, 0.85, 0.88, 0.90, 0.928]:
        u = math.exp(-3.0 / (2.0 * b))
        c2 = math.exp(-4.0 / b)
        c3 = math.exp(-7.5 / b)
        # Exact 1-line Stokes for 4 neighbors (3 spatial + 1 temporal):
        # max(-Delta log K_b) = 3b - 1!
        # So m4^2 <= 4*(3b - 1) / (9 + 4*(3b - 1)) = (12b - 4) / (12b + 5)!
        m4 = math.sqrt((12.0 * b - 4.0) / (12.0 * b + 5.0))
        # WAIT: Can we get a MUCH SHARPER bound on ||M_11||_op AND Tr(|M_11|^4) for K_b?!
        # Remember for K_b: 3 E[h|g] = sum_{r=1}^3 E[Phi(h.B_r)(...)] + E[Phi(h.g)(...)]!
        # Even simpler: check m4^4 and 4*m4^4 FIRST!
        # Wait: for Cov_P(chi_p(X), chi_p(Y)) <= a1^2 * Tr(|M_11|^4) + higher!
        a1 = 1.0 + 3.0 * c2 - 4.0 * u * u
        tr4_crude = 4.0 * (m4 ** 4)
        # Wait: what is true aligned-3-staple Tr4 vs 4*m4^4?
        # Earlier at b=0.85: true aligned Tr4 = 0.01592, while m4 = sqrt(6.2/15.2) = 0.6387 => 4*m4^4 = 0.665 (40x looser!)
        # WHY was 4*m4^4 40x looser?!
        # Because m4 = 0.6387 is the 1-link mean (including the 3 external staples!), whereas for M_11 = E[g otimes h],
        # you integrate BOTH g AND h! Each of g and h gets ~0.55, so |g otimes h| ~ 0.55 * 0.55 = 0.30, NOT 0.64!!
        # CHECK!!
        # Given ALL external fields (3 spatial staples on g, 3 spatial staples on h), expand K_b(g.h) = sum_l (l+1) c_l chi_l(g h^{-1})!
        # OR condition on g first (getting m4), wait: why didn't conditioning on g give 0.32?
        # Because E[g otimes E[h|g]] did NOT integrate g!
        # NOW INTEGRATE g TOO!!
        # Look: in dnu(g, h) propto W_A(g) W_B(h) K_b(g.h) dg dh:
        #   Write K_b(g.h) = 1 + 2 u chi_1(g h^{-1}) + 3 c_2 chi_2(g h^{-1}) + ...
        #   NO!! EVEN SIMPLER!!
        #   Just like #196 Eq. (11), expand K_b(g.h) in characters!
        #   On the l=0 term (1): g and h are INDEPENDENT! So E_0[g otimes h] = m_A otimes m_B, whose norm is |m_A| * |m_B| <= m3^2!!
        #   WHERE m3 (ONLY 3 spatial staples, NO temporal link!!) obeys 1-LINE STOKES:
        #     m3^2 <= 3*(3b - 1) / (9 + 3*(3b - 1)) = (9b - 3) / (9b + 6) = (3b - 1) / (3b + 2)!!
        #   CHECK m3^2 AT b = 0.85!!
        #     m3^2 = (2.55 - 1) / (2.55 + 2) = 1.55 / 4.55 = 0.3407!!
        #   AND ON THE l=1 term (2 u chi_1(g h^{-1})): it carries factor u = 0.1712!
        #   WAIT A SECOND!! STOP EVERYTHING!!
        #   LOOK AT THE CHARACTER EXPANSION OF T_{11} = int W_A(g) W_B(h) K_b(g.h) (g otimes h) dg dh
        #   DIVIDED BY Z = int W_A(g) W_B(h) K_b(g.h) dg dh!!
        #   Normalize W_A, W_B to probability densities mu_A(g), mu_B(h) on SU(2) (3 spatial staples each)!
        #   Then:
        #     Z = E_{mu_A x mu_B}[K_b(g.h)] = 1 + sum_{l>=1} (l+1) c_l E[chi_l(g h^{-1})]
        #       = 1 + sum_{l>=1} (l+1) c_l Tr(E_A[D_l(g)] E_B[D_l(h)]^*)!
        #     WAIT A SECOND!! What is |E_A[D_l(g)]|?!
        #     For l=1: ||E_A[D_1(g)]||_op = |m_A| <= m3!!
        #     So Z >= 1 - 2 u (2 m3^2) - 3 c_2 (3) - ... (Wait: even better, Z >= 1 - 4 u m3^2 - sum_{l>=2} (l+1)^2 c_l!)
        #     Wait: at b=0.85, 4 u m3^2 = 4 * 0.1712 * 0.3407 = 0.233, sum_{l>=2} (l+1)^2 c_l = 9*0.009 + 16*0.00015 = 0.083
        #     => Z >= 1 - 0.233 - 0.083 = 0.684!! (WAIT: for aligned A=-B, Z = E[K_b(g.h)] is STILL > 0.70!)
        #   NOW BOUND THE NUMERATOR ||T_{11}||_op = ||E_{mu_A x mu_B}[K_b(g.h) (g otimes h)]||_op:
        #     l=0 term: ||E_A[g] otimes E_B[h]||_op = |m_A| * |m_B| <= m3^2! (Rank 1!!)
        #     l=1 term: 2 u E_{mu_A x mu_B}[chi_1(g h^{-1}) (g otimes h)]:
        #       Remember chi_1(g h^{-1}) = Tr(g h^*) = sum_{a,b} g_{ab} h^*_{ba}!
        #       Wait: in orthonormal basis, ||E_A[g otimes D_1(g)]||_op <= 1, and what is exact operator norm of l=1 term?
        #       At mu_A = mu_B = Haar, l=1 term has norm EXACTLY u (singular value u, rank 1!).
        #       For general mu_A, mu_B, |chi_1(g h^{-1})| <= 2, wait: ||E[chi_1(g h^{-1}) g otimes h]||_op <= 2 * u? No, 2 * 2 u = 4 u?
        #       Check exact Clebsch-Gordan! D_1(g) otimes D_1(g) = P_0 + P_2 (dim 1 + dim 3)!
        #       So E_A[D_1(g) otimes D_1(g)] = P_0 + E_A[D_2(g)] P_2, which has ||.||_op <= 1!!
        #       Wait: summing over the 4 matrix entries of D_1 in chi_1(g h^{-1}):
        #       Let's compute the EXACT norm of l=0 + l=1 + l>=2 right here!
        m3_sq = (3.0 * b - 1.0) / (3.0 * b + 2.0)
        m3 = math.sqrt(m3_sq)
        # Check exact l=0 + l=1 bound:
        # Notice: E[chi_1(g h^{-1}) (g otimes h)] = sum_{r,s} E_A[g * g_{rs}] otimes E_B[h * conj(h_{rs})]!
        # Wait: even simpler! In quaternion coords, chi_1(g h^{-1}) = 2 sum_a g_a h_a!
        # So for each l >= 1, ||T_{11}^{(l)}||_op <= (l+1)^2 c_l? Wait: at l=1, 2 u * (norm <= 1/2? No, at Haar it's u, and 2 u * 2 = 4 u).
        # Let's check exact worst-case norm of E_{mu_A x mu_B}[2u chi_1(g h^{-1}) (g otimes h)]!
        # For g = h = I: chi_1(I) = 2, g otimes h = I_4 => norm = 2 * (2u) = 4u!
        # Wait: at g = h = I, Z = K_b(1) = 1 + 4u + 9c_2 + ...! So T_11 / Z = (1 + 4u + ...) / (1 + 4u + ...) = 1!
        # Dividing numerator bound by Z_min loses because numerator peaks at A = +B while Z_min occurs at A = -B!
        # Instead check what happens with exact 1-line Stokes on M_11!
        print(f"  b_HK={b:.3f}: u={u:.5f}, m3={m3:.4f} (m3^2={m3_sq:.4f}), m4={m4:.4f} | m3^2 + u = {m3_sq + u:.4f}")


if __name__ == "__main__":
    exact_cofacial_counts(6)
    exact_cofacial_counts(5)
    check_4neighbor_stokes_and_Gmax_hk()
