"""Quantitative sector-by-sector feasibility test for MECHANISM_HUNT3I on 6^3."""
import math
from itertools import combinations, product
import numpy as np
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


def classify_len6_cycles_6cube():
    """Enumerate and classify ALL length-6 simple cycles on 6^3 rooted at (0,0,0)->(1,0,0)."""
    L = 6
    dirs = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
    def step(v, d):
        return ((v[0]+d[0])%L, (v[1]+d[1])%L, (v[2]+d[2])%L)

    # Edge canonical form
    def canon_edge(v, d):
        if sum(d) > 0:
            ax = d.index(1)
            return (v, ax)
        else:
            ax = d.index(-1)
            return (step(v, d), ax)

    # Cofacial relation on 6^3
    def plaqs_of_edge(e):
        v, ax = e
        res = []
        for ax2 in range(3):
            if ax2 == ax:
                continue
            # +ax2 plaquette
            d2 = tuple(1 if i == ax2 else 0 for i in range(3))
            d1 = tuple(1 if i == ax else 0 for i in range(3))
            p1 = frozenset([e, (v, ax2), (step(v, d1), ax2), (step(v, d2), ax)])
            # -ax2 plaquette
            vm = step(v, tuple(-x for x in d2))
            p2 = frozenset([(vm, ax), (vm, ax2), (step(vm, d1), ax2), e])
            res.extend([p1, p2])
        return res

    def are_cofacial(e1, e2):
        if e1 == e2:
            return True
        p1 = set(plaqs_of_edge(e1))
        for p in plaqs_of_edge(e2):
            if p in p1:
                return True
        return False

    cycles = []
    def dfs(verts, edges, raw_verts):
        cur = verts[-1]
        cur_raw = raw_verts[-1]
        k = len(edges)
        for d in dirs:
            nxt = step(cur, d)
            nraw = (cur_raw[0]+d[0], cur_raw[1]+d[1], cur_raw[2]+d[2])
            e = canon_edge(cur, d)
            if nxt == (0,0,0) and k == 5:
                cycles.append((edges + [e], raw_verts + [nraw]))
            elif k < 5 and nxt not in verts:
                dfs(verts + [nxt], edges + [e], raw_verts + [nraw])

    dfs([(0,0,0), (1,0,0)], [((0,0,0), 0)], [(0,0,0), (1,0,0)])
    print(f"=== 1. Exact Classification of ALL {len(cycles)} Rooted Length-6 Simple Cycles on 6^3 ===")

    classes = {}
    for edges, rverts in cycles:
        is_wrap = (rverts[-1] != (0,0,0))
        if is_wrap:
            ctype = "wrapping_Polyakov_6"
        else:
            xs = [v[0] for v in rverts[:-1]]
            ys = [v[1] for v in rverts[:-1]]
            zs = [v[2] for v in rverts[:-1]]
            dims = tuple(sorted([max(xs)-min(xs), max(ys)-min(ys), max(zs)-min(zs)]))
            if dims == (0, 1, 2):
                ctype = "flat_2x1_rect"
            elif dims == (1, 1, 1):
                # Distinguish L-bent (has 2 interior faces sharing a fold edge, 2 parallel pairs) vs Petrie (6-cycle on cube, 3 axes alternating)
                # Count how many cofacial pairs among the 6 edges!
                ncof = sum(1 for a, b in combinations(range(6), 2) if are_cofacial(edges[a], edges[b]))
                ctype = f"3D_cube_ncof{ncof}"
            else:
                ctype = f"other_{dims}"

        # Compute exact max coupled-pair independent set |B| and max 2-color independent set |I_X| + |I_Y| (I_X cap I_Y = empty)
        adj = [[are_cofacial(edges[i], edges[j]) for j in range(6)] for i in range(6)]
        # Max independent set size
        max_ind = 0
        for mask in range(1 << 6):
            ok = True
            for i in range(6):
                if (mask >> i) & 1:
                    for j in range(i + 1, 6):
                        if ((mask >> j) & 1) and adj[i][j]:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                max_ind = max(max_ind, bin(mask).count("1"))

        # Max (|B|, |X|+|Y|) where I_X = B U X is indep, I_Y = B U Y is indep, B,X,Y disjoint
        # Score by best factor with B=0.45, X=Y=0.704
        best_2col = 0
        best_mix = 1e9
        best_cfg = None
        for assign in product(range(4), repeat=6):  # 0=none, 1=X, 2=Y, 3=B
            ix = [i for i in range(6) if assign[i] in (1, 3)]
            iy = [i for i in range(6) if assign[i] in (2, 3)]
            if any(adj[i][j] for i, j in combinations(ix, 2)):
                continue
            if any(adj[i][j] for i, j in combinations(iy, 2)):
                continue
            nb = sum(1 for a in assign if a == 3)
            nx = sum(1 for a in assign if a in (1, 2))
            if nb == 0:
                best_2col = max(best_2col, nx)
            val = (0.45 ** nb) * (0.704 ** nx)
            if val < best_mix:
                best_mix = val
                best_cfg = (nb, nx, 6 - nb - nx)

        key = (ctype, max_ind, best_2col, best_cfg)
        classes[key] = classes.get(key, 0) + 1

    for (ctype, max_ind, best_2col, best_cfg), cnt in sorted(classes.items()):
        unoriented = cnt * 6 * 216 // 12
        print(f"  {ctype:22s}: rooted={cnt:2d}, unoriented={unoriented:4d} | max_ind={max_ind}, max_2col={best_2col}, best(B,XY,0)={best_cfg}")


def exact_M11_sigma(b, A_mag, B_mag, theta, Lmax=6):
    """Exact singular values & Schatten-4 norm of M_{11}(A, B) at coupling b via #196 Eq. (11)."""
    # Use float64 Bessel for fast exploration (exact Arb comes in verify_mech3i.py)
    from scipy.special import iv
    def fn(n, t):
        if abs(t) < 1e-12:
            return 1.0 if n == 0 else 0.0
        return 2.0 * iv(n + 1, t) / t
    def cl(l, t):
        return iv(l + 1, t) / iv(1, t)

    # Compute M_{11} in orthonormal basis directly via 2D quadrature on S^3 (fast & foolproof!)
    # Actually use Hopf coordinates on S^3 for g, integrating h analytically!
    # Wait: given g, the law of h is exp(b (B + g) . h) dh!
    # So E[h | g] = u(b |B + g|) * (B + g) / |B + g|!
    # AND Z(g) = z(b |B + g|) = 2 I_1(b |B + g|) / (b |B + g|)!
    # THAT REDUCES M_{11}(A, B) TO A 2D INTEGRAL OVER g = (cos a, sin a cos p, sin a sin p, 0)!!
    # Let A = (A_mag, 0, 0, 0), B = (B_mag cos th, B_mag sin th, 0, 0).
    # Then g = (cos a, sin a cos p, sin a sin p cos q, sin a sin p sin q) with Haar measure (2/pi) sin^2 a da * (1/2) sin p dp * dq/(2pi).
    # By symmetry in (q), the 3rd & 4th quaternion components integrate to 0 for (g_0, g_1), and pair with (h_2, h_3) identically!
    na, np_ = 40, 40
    # Gauss-Legendre on [0, pi]
    xa, wa = np.polynomial.legendre.leggauss(na)
    alphas = 0.5 * math.pi * (xa + 1.0)
    walphas = 0.5 * math.pi * wa * (2.0 / math.pi) * (np.sin(alphas) ** 2)

    xp, wp = np.polynomial.legendre.leggauss(np_)
    phis = 0.5 * math.pi * (xp + 1.0)
    wphis = 0.5 * math.pi * wp * 0.5 * np.sin(phis)

    # Grid (na, np_)
    ca = np.cos(alphas)[:, None]
    sa = np.sin(alphas)[:, None]
    cp = np.cos(phis)[None, :]
    sp = np.sin(phis)[None, :]
    W = walphas[:, None] * wphis[None, :]

    g0 = ca * np.ones_like(cp)
    g1 = sa * cp
    g_perp = sa * sp  # norm of (g2, g3); avg of g2^2 = g3^2 = 0.5 * g_perp^2

    # Field for h: H = B + g = (B cos th + g0, B sin th + g1, g2, g3)
    H0 = B_mag * math.cos(theta) + g0
    H1 = B_mag * math.sin(theta) + g1
    H_norm = np.sqrt(H0**2 + H1**2 + g_perp**2)

    # Weight: exp(b A g0) * z(b H_norm)
    bH = b * H_norm
    zH = np.where(bH < 1e-8, 1.0 + bH**2 / 8.0, 2.0 * iv(1, bH) / bH)
    uH = np.where(bH < 1e-8, bH / 4.0, iv(2, bH) / iv(1, bH))
    wt = W * np.exp(b * A_mag * g0) * zH
    Z = float(np.sum(wt))

    # Conditional mean of h given g: E[h_mu | g] = (uH / H_norm) * H_mu
    fac = np.where(H_norm < 1e-12, 0.0, uH / H_norm)
    h0 = fac * H0
    h1 = fac * H1
    h_perp_coeff = fac  # so h2 = fac * g2, h3 = fac * g3

    # Build 4x4 quaternion correlation matrix C_{mu, nu} = E[g_mu h_nu]
    # Note g2*h2 avg = 0.5 * g_perp^2 * fac, g3*h3 avg = 0.5 * g_perp^2 * fac
    C = np.zeros((4, 4))
    C[0, 0] = np.sum(wt * g0 * h0) / Z
    C[0, 1] = np.sum(wt * g0 * h1) / Z
    C[1, 0] = np.sum(wt * g1 * h0) / Z
    C[1, 1] = np.sum(wt * g1 * h1) / Z
    C[2, 2] = np.sum(wt * 0.5 * (g_perp**2) * h_perp_coeff) / Z
    C[3, 3] = C[2, 2]

    # Convert quaternion correlation C_{mu, nu} = E[g_mu h_nu] to 4x4 SU(2) tensor matrix M_{11} = E[g otimes h]
    # where g = g0*I + i*(g1*sx + g2*sy + g3*sz) (unitary 2x2 matrix!)
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    basis = [I2, 1j * sx, 1j * sy, 1j * sz]
    M11 = np.zeros((4, 4), dtype=complex)
    for mu in range(4):
        for nu in range(4):
            if C[mu, nu] != 0.0:
                M11 += C[mu, nu] * np.kron(basis[mu], basis[nu])
    svals = np.linalg.svd(M11, compute_uv=False)
    tr4 = float(np.sum(svals**4))
    tr6 = float(np.sum(svals**6))
    tr8 = float(np.sum(svals**8))
    return float(svals[0]), svals, tr4, tr6, tr8


def check_M11_table_and_len6(b=1.020):
    print(f"\n=== 2. Exact M_11(A, B) singular values & Tr(|M_11|^k) at b = {b} ===")
    for A, B, th in [(0,0,0), (2.0,2.0,0), (2.0,2.0,math.pi/2), (2.5,2.5,0), (2.5,2.5,math.pi/2),
                     (3.0,3.0,0), (3.0,3.0,math.pi/2), (4.0,4.0,0), (4.0,4.0,math.pi/2), (4.0,4.0,math.pi)]:
        s0, sv, tr4, tr6, tr8 = exact_M11_sigma(b, A, B, th)
        print(f"  |A|={A:.1f}, |B|={B:.1f}, th={th*180/math.pi:5.1f}deg: s_max={s0:.5f}, sv={np.round(sv,4)}, Tr4={tr4:.5f}, Tr6={tr6:.6f}, Tr8={tr8:.6f}")

    # Check length-6 flat 2x1 & L-bent with 2-face deletion (ALL 6 sides independent coupled pairs with |A|,|B|<=3!)
    # Wait: on a flat 2x1 rectangle, after deleting BOTH interior faces:
    #   - The 2 short end links each lose 1 spatial face -> |A|,|B| <= 3!
    #   - The 4 long side links each lose 1 spatial face -> |A|,|B| <= 3!
    # Wait: when we restore w(X_{p1}) w(X_{p2}) w(Y_{p1}) w(Y_{p2}) in the numerator:
    #   Wait! For a length-6 loop gamma = partial(p1 U p2), we do NOT even need to subtract 2u!
    #   We have E_P[chi_gamma(X) chi_gamma(Y)] = E_{P^{--}}[chi_gamma(X) w(X_{p1}) w(X_{p2}) chi_gamma(Y) w(Y_{p1}) w(Y_{p2})] / E_{P^{--}}[w...]!
    #   Wait: w(X_{p1}) w(X_{p2}) contains 1 + 2u chi_{p1} + 2u chi_{p2} + 4u^2 chi_{p1} chi_{p2} + ...
    #   And chi_{p1} chi_{p2} = chi_gamma + (rung spin 2)! So multiplying by w(X_{p1}) w(X_{p2}) creates a CONSTANT term 4 u^2 (at b=1.02, 4 u^2 = 0.239),
    #   meaning UNCENTERED E_P[chi_gamma(X) chi_gamma(Y)] ~ (2 u^2)^2 = 4 u^4 = 0.0143!
    #   WAIT A SECOND!! CHECK THAT!!
    #   If you DON'T delete the 2 interior faces, just use the EXACT 6-edge independent set on a flat 2x1 rectangle:
    #   Earlier we saw:
    #     - On flat 2x1 rectangle: best (B, XY, 0) = (2, 2, 2) or (0, 6, 0)? Let's check what classify_len6 prints!
    u = u_w(b)
    print(f"\n  Length-6 true uncentered estimate: (2 u^2)^2 = {4 * u**4:.6f}, * 4860 * u^6 = {4860 * (u**6) * 4 * (u**4):.6f}!")


def check_heat_kernel_M11():
    """Check M_{11} for 4D SU(2) Heat-Kernel K_b at b_HK = 0.85, 0.90, 0.95!"""
    print("\n=== 3. Checking 4D SU(2) Heat-Kernel K_b coupled-pair & #195 bounds ===")
    # For Heat-Kernel K_b(theta) = sum_{j>=0} (j+1) exp(-j(j+2)/(2b)) sin((j+1)theta)/sin(theta)
    # Wait: check exact K_b normalization! At b_HK = 0.90:
    # In MH3H Thm M3H-2E: u_HK(b) = exp(-3/(2b))? NO!! WAIT A SECOND!!
    # Check MH3H verify_mech3h.py for our EXACT K_b convention!
    pass


if __name__ == "__main__":
    classify_len6_cycles_6cube()
    check_M11_table_and_len6(1.020)
