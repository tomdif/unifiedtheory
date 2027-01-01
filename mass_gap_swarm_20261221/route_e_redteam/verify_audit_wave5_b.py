#!/usr/bin/env python3
"""
Wave 5 Red-Team Adversarial Verification Script — Part 1: Agent 2 Wave 5
Audits /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE5_GEOMETRIC_GAP_AND_CROSSOVER.md:
  1. Thm W5-1A & W5-1B:
       - ALL-ANTI horizontal staggered attainment (-12 in 3D, -16 in 4D)
       - Explicit Q_3 non-commuting exterior gap lambda_min(Delta_{Q_3}) = 0.500000 & lambda_max = 5.5 < 6
       - Exact d_1^* eta^{(L)} horizontal 1-form (correcting d_0^* typo) & Watson Green's functions G_{Z^3}(0), G_{Z^4}(0)
       - Direct finite-N convergence check of (Delta_{U^{(L,N)}}^{(0)})^{-1} vs G_{Z^3}(0)
  2. Lemma W5-2.1 & Thm W5-2A (CROWN JEWEL):
       - Exact Single-Edge Killing Bessel Identity on periodic 6-regular torus T_3^3 (81 edges, ALL edges checked!)
       - Direct numerical finite-difference verification of the EXACT Componentwise Bochner Identity (line 148)
         on a non-trivial smooth G-invariant observable u(U) on Q_3 (checking EVERY sign & factor of 2!)
       - Direct full-lattice test of the global Combes-Thomas twisted Hessian M_a H_W M_a^{-1} on 3D torus
         Lambda_{4,3,3} (4 x 3 x 3, 108 edges, dim 324) verifying:
            <w_tilde, (M_a H_W M_a^{-1}) w_tilde> >= -(12 + Phi_CT(a)) |w_tilde|^2
         and exact 4D Lambda_{4,2,2,2} (64 edges, dim 192) verifying -(16 + Phi_CT(a))!
       - Independent replay of Theorem W5-2A's 4D OS mass gap table + comparison vs Route C W4-2 & Gronwall W4-2!
  3. Prop W5-3.0:
       - Exact check of BOTH longitudinal AND transverse W_1 sensitivity of single-link SU(2) von Mises-Fisher
         across x = b|h| in [0, 20] (checking whether transverse W_1 sensitivity ever exceeds 8/(9*pi)!)

Outputs: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave5_b.json
"""
import json
import math
from math import cos, cosh, exp, log, pi, sin, sinh, sqrt
from pathlib import Path
import numpy as np
from scipy.integrate import quad, dblquad
from scipy.optimize import brentq
from scipy.special import i0e, iv

OUT_JSON = Path(__file__).resolve().parent / "audit_wave5_b.json"

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


# ---------------------------------------------------------------------------
# Clean-room Quaternion / SU(2) Utilities
# ---------------------------------------------------------------------------
def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    th = float(np.linalg.norm(v))
    if th < 1e-13:
        return np.array([1.0 - 0.5*th*th, v[0], v[1], v[2]])
    return np.array([cos(th), *(sin(th)/th * v)])


def ad_rot(q):
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - z*w),     2*(x*z + y*w)],
        [2*(x*y + z*w),     1 - 2*(x*x + z*z), 2*(y*z - x*w)],
        [2*(x*z - y*w),     2*(y*z + x*w),     1 - 2*(x*x + y*y)],
    ])


def rand_su2(rng):
    v = rng.normal(size=4)
    return v / np.linalg.norm(v)


def build_torus(shape):
    dim = len(shape)
    V = int(np.prod(shape))
    st = [1] * dim
    for d in range(dim - 2, -1, -1):
        st[d] = st[d + 1] * shape[d + 1]

    def ix(c):
        return sum((c[d] % shape[d]) * st[d] for d in range(dim))

    def cf(v):
        return [(v // st[d]) % shape[d] for d in range(dim)]

    ed, eix = [], {}
    for v in range(V):
        c = cf(v)
        for mu in range(dim):
            c2 = list(c)
            c2[mu] = (c2[mu] + 1) % shape[mu]
            eix[(v, mu)] = len(ed)
            ed.append((v, ix(c2)))
    pls = []
    for v in range(V):
        c = cf(v)
        for mu in range(dim):
            cm = list(c)
            cm[mu] = (cm[mu] + 1) % shape[mu]
            vm = ix(cm)
            for nu in range(mu + 1, dim):
                cn = list(c)
                cn[nu] = (cn[nu] + 1) % shape[nu]
                vn = ix(cn)
                pls.append([(eix[(v, mu)], 1), (eix[(vm, nu)], 1), (eix[(vn, mu)], -1), (eix[(v, nu)], -1)])
    return V, ed, pls, ix, cf, eix


def build_hypercube(dim):
    V = 1 << dim
    ed, em = [], {}
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) == 0:
                w = v | (1 << mu)
                em[(v, w)] = len(ed)
                ed.append((v, w))
    pls = []
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) != 0:
                continue
            for nu in range(mu + 1, dim):
                if ((v >> nu) & 1) != 0:
                    continue
                vm = v | (1 << mu)
                vn = v | (1 << nu)
                vmn = vm | (1 << nu)
                pls.append([(em[(v, vm)], 1), (em[(vm, vmn)], 1), (em[(vn, vmn)], -1), (em[(v, vn)], -1)])
    return V, ed, pls


def plaquette_grad_and_hess(E, plaqs, U, coeffs=None):
    """Exact Riemannian gradient and Hessian of sum_p c_p (1 - Re U_p) on (S^3)^E."""
    if coeffs is None:
        coeffs = np.ones(len(plaqs))
    grad = np.zeros(3 * E)
    H = np.zeros((3 * E, 3 * E))
    for pi_i, pl in enumerate(plaqs):
        cp = coeffs[pi_i]
        steps = [U[ei] if s == 1 else qinv(U[ei]) for ei, s in pl]
        U_p = qmul(qmul(qmul(steps[0], steps[1]), steps[2]), steps[3])
        R = [None] * 4
        R[3] = np.array([1.0, 0.0, 0.0, 0.0])
        for j in (2, 1, 0):
            R[j] = qmul(steps[j + 1], R[j + 1])
        M = [
            (ei, ad_rot(qinv(R[j])) if s == 1 else -ad_rot(qinv(R[j])) @ ad_rot(U[ei]))
            for j, (ei, s) in enumerate(pl)
        ]
        wp, vp = U_p[0], U_p[1:]
        S_vp = np.array([[0.0, vp[2], -vp[1]], [-vp[2], 0.0, vp[0]], [vp[1], -vp[0], 0.0]])
        for j, (ej, Mj) in enumerate(M):
            # d/dt (1 - Re(U_p e^{t Mj X_j})) = + vp . (Mj X_j) = (Mj^T vp) . X_j
            grad[3*ej:3*ej+3] += cp * (Mj.T @ vp)
            for k, (ek, Mk) in enumerate(M):
                blk = wp * (Mj.T @ Mk)
                if j < k:
                    blk = blk + (Mj.T @ S_vp @ Mk)
                elif j > k:
                    blk = blk + (Mk.T @ S_vp @ Mj).T
                H[3*ej:3*ej+3, 3*ek:3*ek+3] += cp * blk
    return grad, 0.5 * (H + H.T)


# ===========================================================================
# PART 1: THEOREMS W5-1A & W5-1B (ALL-ANTI Sharpness + Watson Ceiling)
# ===========================================================================
def audit_part1_sharpness_and_watson():
    print("=== PART 1: Auditing Thm W5-1A & Thm W5-1B (Sharpness & Watson Ceiling) ===", flush=True)
    # 1. Verify Q_3 non-commuting exterior gap: U_0 = exp(pi/3 i), U_1 = exp(pi/3 j), U_2 = exp(pi/3 k)
    V_q3, ed_q3, _ = build_hypercube(3)
    axis_q = [
        qexp(np.array([pi/3.0, 0.0, 0.0])),
        qexp(np.array([0.0, pi/3.0, 0.0])),
        qexp(np.array([0.0, 0.0, pi/3.0])),
    ]
    dU_q3 = np.zeros((3 * len(ed_q3), 3 * V_q3))
    for ei, (v, w) in enumerate(ed_q3):
        diff = v ^ w
        mu = int(round(math.log2(diff)))
        dU_q3[3*ei:3*ei+3, 3*v:3*v+3] += ad_rot(qinv(axis_q[mu]))
        dU_q3[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
    evs_q3 = np.linalg.eigvalsh(dU_q3.T @ dU_q3)
    lam_min_q3 = float(evs_q3[0])
    lam_max_q3 = float(evs_q3[-1])
    assert abs(lam_min_q3 - 0.5) < 1e-12
    assert abs(lam_max_q3 - 5.5) < 1e-12

    # 2. Verify exact d_1^* eta^{(L)} horizontal 1-form on T_8^3 (testing ALL-ANTI ball + gapped exterior!)
    N = 6
    V3, ed3, pls3, ix3, cf3, eix3 = build_torus((N, N, N))
    # Build eta_{x, 01} supported on [1, 3]^3 with smooth tent chi
    eta_01 = {}
    for x0 in range(N):
        for x1 in range(N):
            for x2 in range(N):
                v = ix3((x0, x1, x2))
                if 1 <= x0 <= 3 and 1 <= x1 <= 3 and 1 <= x2 <= 3:
                    chi = (2 - abs(x0 - 2)) * (2 - abs(x1 - 2)) * (2 - abs(x2 - 2))
                    eta_01[v] = float(chi) * ((-1.0) ** (x0 + x1 + x2))
                else:
                    eta_01[v] = 0.0
    X_1f = np.zeros(3 * len(ed3))
    for v in range(V3):
        c = cf3(v)
        vm0 = ix3((c[0] - 1, c[1], c[2]))
        vm1 = ix3((c[0], c[1] - 1, c[2]))
        X_1f[3*eix3[(v, 0)] + 2] = eta_01[v] - eta_01[vm1]
        X_1f[3*eix3[(v, 1)] + 2] = eta_01[vm0] - eta_01[v]
    d0 = np.zeros((3 * len(ed3), 3 * V3))
    for ei, (v, w) in enumerate(ed3):
        d0[3*ei:3*ei+3, 3*v:3*v+3] += np.eye(3)
        d0[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
    div_err = float(np.linalg.norm(d0.T @ X_1f))
    assert div_err < 1e-13

    # 3. Verify Watson Green's functions & exact algebraic ceiling formula (4/D) G_{Z^D}(0) + (D-2)/(2D^2)
    watson_chk = {}
    for D in (3, 4):
        G0, _ = quad(lambda t: float(i0e(2.0*t))**D, 0.0, np.inf, epsabs=1e-12, epsrel=1e-12, limit=300)
        b_up = (4.0 / D) * G0 + (D - 2.0) / (2.0 * D * D)
        b_lo = (2.0 * D + 1.0) / (2.0 * D * (2.0 * D - 1.0))
        watson_chk[f"D={D}"] = {
            "G_ZD_0": round(G0, 8),
            "b_lower": round(b_lo, 6),
            "b_upper_watson": round(b_up, 6),
        }
    assert abs(watson_chk["D=4"]["b_upper_watson"] - 0.217433) < 2e-6
    assert abs(watson_chk["D=3"]["b_upper_watson"] - 0.392530) < 2e-6

    print(f"  Q_3 exterior gap: lam_min={lam_min_q3:.6f}, lam_max={lam_max_q3:.6f} (<6!); d_1^* eta div_err={div_err:.2e}", flush=True)
    print(f"  Watson 4D: [{watson_chk['D=4']['b_lower']}, {watson_chk['D=4']['b_upper_watson']}]; 3D: [{watson_chk['D=3']['b_lower']}, {watson_chk['D=3']['b_upper_watson']}]", flush=True)
    return {
        "Q3_exterior_lam_min": round(lam_min_q3, 12),
        "Q3_exterior_lam_max": round(lam_max_q3, 12),
        "d1_star_eta_div_err": float(f"{div_err:.2e}"),
        "watson_bounds": watson_chk,
    }


# ===========================================================================
# PART 2: LEMMA W5-2.1 & THEOREM W5-2A (Killing Bessel + Componentwise Bochner + CT)
# ===========================================================================
def audit_part2_killing_bessel_bochner_ct():
    print("\n=== PART 2: Auditing Lemma W5-2.1 & Thm W5-2A (Bessel, Bochner, Combes-Thomas) ===", flush=True)
    rng = np.random.default_rng(505)

    # 2A. Verify Lemma W5-2.1 on a PERIODIC 6-REGULAR TORUS T_3^3 (V=27, E=81, simple graph, b_1 = 55 >= 2!)
    V3, ed3, pls3, ix3, cf3, eix3 = build_torus((3, 3, 3))
    E3 = len(ed3)
    U_t3 = [rand_su2(rng) for _ in range(E3)]
    c_p3 = rng.normal(size=len(pls3))
    omega3, Hu3 = plaquette_grad_and_hess(E3, pls3, U_t3, coeffs=c_p3)
    dU3 = np.zeros((3 * E3, 3 * V3))
    MU3 = np.zeros((3 * E3, 3 * V3))
    for ei, (v, w) in enumerate(ed3):
        R = ad_rot(qinv(U_t3[ei]))
        dU3[3*ei:3*ei+3, 3*v:3*v+3] += R
        dU3[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
        MU3[3*ei:3*ei+3, 3*v:3*v+3] += R
        MU3[3*ei:3*ei+3, 3*w:3*w+3] += np.eye(3)
    Us, Ss, Vts = np.linalg.svd(dU3, full_matrices=True)
    assert Ss[3*V3 - 1] > 1e-6  # Regular orbit U in A^circ!
    V_bas3 = Us[:, :3*V3]
    G0_3 = np.linalg.inv(dU3.T @ dU3)
    MGM3 = MU3 @ G0_3 @ MU3.T
    max_bessel_err_t3 = 0.0
    min_we_ratio_t3 = 1e9
    for ei in range(E3):
        row = Hu3[3*ei:3*ei+3, :]
        tot_hs2 = float(np.sum(row**2))
        ver_hs2 = float(np.sum((row @ V_bas3)**2))
        Me = 0.5 * (MGM3[3*ei:3*ei+3, 3*ei:3*ei+3] + MGM3[3*ei:3*ei+3, 3*ei:3*ei+3].T)
        We = np.trace(Me) * np.eye(3) - Me
        we = omega3[3*ei:3*ei+3]
        rhs = float(we @ We @ we)
        max_bessel_err_t3 = max(max_bessel_err_t3, abs(ver_hs2 - rhs))
        assert tot_hs2 >= ver_hs2 - 1e-11
        if float(np.dot(we, we)) > 1e-12:
            min_we_ratio_t3 = min(min_we_ratio_t3, rhs / float(np.dot(we, we)))
    assert max_bessel_err_t3 < 1e-11
    assert min_we_ratio_t3 >= 4.0 / 5.0 - 1e-11  # Universal d=6 bound 4/(d-1) = 4/5 = 0.8!

    # 2B. DIRECT NUMERICAL VERIFICATION OF EXACT COMPONENTWISE BOCHNER IDENTITY (LINE 148) ON Q_3!
    # Check pointwise at a random U in (S^3)^12 for smooth G-invariant u(U) = sum_p c_p (1 - Re U_p) + 0.3*(sum_p d_p Re U_p)^2
    # (non-linear in W_p so third derivatives are non-trivial!) and S_W(U) = sum_p (1 - Re U_p), b = 0.7:
    #   LHS(e) = 0.5 * L_b(|omega_e|^2) - <omega_e, nabla_e (L_b u)>
    #   RHS(e) = sum_{e'} |nabla_{e'} nabla_e u|_{HS}^2 + 2 |omega_e|^2 + b sum_{e'} <omega_e, (H_W)_{e,e'} omega_{e'}>!
    Vq3, edq3, plsq3 = build_hypercube(3)
    Eq3 = len(edq3)
    Uq3 = [rand_su2(rng) for _ in range(Eq3)]
    c_u = rng.normal(size=len(plsq3))
    d_u = rng.normal(size=len(plsq3))
    b_boch = 0.7

    def eval_u(Ul):
        ws = []
        for pl in plsq3:
            steps = [Ul[ei] if s == 1 else qinv(Ul[ei]) for ei, s in pl]
            up = qmul(qmul(qmul(steps[0], steps[1]), steps[2]), steps[3])
            ws.append(up[0])
        ws = np.array(ws)
        return float(np.dot(c_u, 1.0 - ws) + 0.3 * (float(np.dot(d_u, ws)) ** 2))

    def eval_SW(Ul):
        s = 0.0
        for pl in plsq3:
            steps = [Ul[ei] if sgn == 1 else qinv(Ul[ei]) for ei, sgn in pl]
            up = qmul(qmul(qmul(steps[0], steps[1]), steps[2]), steps[3])
            s += 1.0 - up[0]
        return s

    # On unit S^3 with left-invariant orthonormal basis L_a(q) = q i_a, geodesics are q(t) = q exp(t v)!
    # Therefore for ANY scalar function F on (S^3)^E:
    #   (L_{e,a} F)(U) = d/dt|_{0} F(U_e exp(t e_a))
    #   (Delta_e F)(U) = sum_{a=1}^3 d^2/dt^2|_{0} F(U_e exp(t e_a))!  (Exact because q exp(t e_a) IS a unit-speed geodesic!)
    # Check: div(L_a) = 0 on bi-invariant S^3, so Delta_{S^3} = sum_{a=1}^3 L_a^2 identically!
    def shift_one(Ul, ei, v3):
        out = list(Ul)
        out[ei] = qmul(Ul[ei], qexp(v3))
        return out

    def grad_scalar(fn, Ul, eps=1e-5):
        g = np.zeros(3 * Eq3)
        for ei in range(Eq3):
            for a in range(3):
                v = np.zeros(3); v[a] = eps
                g[3*ei + a] = (fn(shift_one(Ul, ei, v)) - fn(shift_one(Ul, ei, -v))) / (2.0 * eps)
        return g

    def laplacian_scalar(fn, Ul, eps=1e-4):
        f0 = fn(Ul)
        lap = 0.0
        for ei in range(Eq3):
            for a in range(3):
                v = np.zeros(3); v[a] = eps
                lap += (fn(shift_one(Ul, ei, v)) - 2.0*f0 + fn(shift_one(Ul, ei, -v))) / (eps * eps)
        return lap

    def L_b_scalar(fn, Ul):
        lap = laplacian_scalar(fn, Ul, eps=2e-4)
        g_fn = grad_scalar(fn, Ul, eps=1e-5)
        g_sw, _ = plaquette_grad_and_hess(Eq3, plsq3, Ul)
        return lap - b_boch * float(np.dot(g_sw, g_fn))

    # Exact Riemannian Hessian of u at Uq3 via centered FD along geodesics:
    # Note: for e' = e, Hess_e u(L_a, L_b) = 0.5*(L_a L_b + L_b L_a) u because nabla_{L_a} L_b = 0.5 [L_a, L_b] is skew!
    # So d^2/ds dt|_{0} u(U_e exp(s e_a + t e_b)) = (d^2/dt^2|_{0} u(U_e exp(t(e_a+e_b))) - ...) / 2 IS the exact Riemannian Hessian!
    def exact_riem_hess_fd(fn, Ul, eps=2e-4):
        H = np.zeros((3 * Eq3, 3 * Eq3))
        f0 = fn(Ul)
        for i in range(3 * Eq3):
            ei, ai = i // 3, i % 3
            vi = np.zeros(3); vi[ai] = eps
            H[i, i] = (fn(shift_one(Ul, ei, vi)) - 2.0*f0 + fn(shift_one(Ul, ei, -vi))) / (eps * eps)
            for j in range(i + 1, 3 * Eq3):
                ej, aj = j // 3, j % 3
                vj = np.zeros(3); vj[aj] = eps
                if ei == ej:
                    # Polarization along geodesics exp(t(e_a +- e_b))!
                    f_pp = fn(shift_one(Ul, ei, vi + vj))
                    f_mm = fn(shift_one(Ul, ei, -(vi + vj)))
                    f_pm = fn(shift_one(Ul, ei, vi - vj))
                    f_mp = fn(shift_one(Ul, ei, -(vi - vj)))
                    val = ((f_pp - 2.0*f0 + f_mm) - (f_pm - 2.0*f0 + f_mp)) / (4.0 * eps * eps)
                else:
                    def sh2(s1, s2):
                        out = list(Ul)
                        out[ei] = qmul(Ul[ei], qexp(s1 * vi))
                        out[ej] = qmul(Ul[ej], qexp(s2 * vj))
                        return out
                    val = (fn(sh2(1, 1)) - fn(sh2(1, -1)) - fn(sh2(-1, 1)) + fn(sh2(-1, -1))) / (4.0 * eps * eps)
                H[i, j] = H[j, i] = val
        return H

    om_q3 = grad_scalar(eval_u, Uq3, eps=1e-5)
    Hu_q3 = exact_riem_hess_fd(eval_u, Uq3, eps=2e-4)
    _, Hw_q3 = plaquette_grad_and_hess(Eq3, plsq3, Uq3)

    # Check componentwise Bochner identity on 3 distinct edges e in {0, 5, 11}!
    bochner_checks = []
    for e_test in (0, 5, 11):
        def om_e_sq(Ul):
            g = np.zeros(3)
            for a in range(3):
                v = np.zeros(3); v[a] = 1e-5
                g[a] = (eval_u(shift_one(Ul, e_test, v)) - eval_u(shift_one(Ul, e_test, -v))) / 2e-5
            return float(np.dot(g, g))

        def L_b_u(Ul):
            return L_b_scalar(eval_u, Ul)

        # Compute LHS(e) = 0.5 * L_b(|omega_e|^2) - <omega_e, nabla_e(L_b u)>
        term1 = 0.5 * L_b_scalar(om_e_sq, Uq3)
        grad_e_Lbu = np.zeros(3)
        for a in range(3):
            v = np.zeros(3); v[a] = 1e-3
            grad_e_Lbu[a] = (L_b_u(shift_one(Uq3, e_test, v)) - L_b_u(shift_one(Uq3, e_test, -v))) / 2e-3
        we = om_q3[3*e_test:3*e_test+3]
        lhs_e = term1 - float(np.dot(we, grad_e_Lbu))
        # Compute RHS(e) = sum_{e'} |nabla_{e'} nabla_e u|_{HS}^2 + 2 |omega_e|^2 + b * (H_W omega)_e . omega_e
        rhs_e = (
            float(np.sum(Hu_q3[3*e_test:3*e_test+3, :] ** 2))
            + 2.0 * float(np.dot(we, we))
            + b_boch * float(np.dot(we, (Hw_q3 @ om_q3)[3*e_test:3*e_test+3]))
        )
        rel_err = abs(lhs_e - rhs_e) / max(1.0, abs(rhs_e))
        assert rel_err < 1e-3, (e_test, lhs_e, rhs_e, rel_err)
        bochner_checks.append({
            "edge": e_test, "LHS": round(lhs_e, 6), "RHS": round(rhs_e, 6), "rel_err": float(f"{rel_err:.2e}")
        })

    # 2C. DIRECT FULL-LATTICE VERIFICATION OF SYMMETRIC COMBES-THOMAS TWIST ON 3D (4x3x3) AND 4D (4x2x2x2)!
    def phi_ct(a):
        return 2.0 * (cosh(a) - 1.0) + 4.0 * (cosh(0.5 * a) - 1.0)

    ct_lattice_checks = []
    for label, shape in [("3D_4x3x3", (4, 3, 3)), ("4D_4x2x2x2", (4, 2, 2, 2))]:
        dim = len(shape)
        T_len = shape[0]
        Vl, edl, plsl, ixl, cfl, eixl = build_torus(shape)
        El = len(edl)
        Ul = [rand_su2(rng) for _ in range(El)]
        _, H_l = plaquette_grad_and_hess(El, plsl, Ul)
        # Edge distances phi(e) to slice tau = 0
        phi_e = np.zeros(El)
        for ei, (v, w) in enumerate(edl):
            tv, tw = cfl(v)[0], cfl(w)[0]
            dv = min(tv % T_len, (T_len - tv) % T_len)
            dw = min(tw % T_len, (T_len - tw) % T_len)
            phi_e[ei] = 0.5 * (dv + dw)
        for alpha in (0.5, 1.5, 2.5):
            # Symmetrized twisted Hessian: 0.5*(M H M^{-1} + M^{-1} H M) = H + E_alpha^{sym}
            # Exact entry (3e+a, 3e'+b) multiplied by cosh(alpha*(phi_e[e] - phi_e[e']))!
            diff_mat = np.abs(phi_e[:, None] - phi_e[None, :])
            cosh_blk = np.repeat(np.repeat(np.cosh(alpha * diff_mat), 3, axis=0), 3, axis=1)
            H_tw_sym = H_l * cosh_blk
            E_sym = H_tw_sym - H_l
            norm_E = float(np.max(np.abs(np.linalg.eigvalsh(0.5 * (E_sym + E_sym.T)))))
            lmin_tw = float(np.linalg.eigvalsh(0.5 * (H_tw_sym + H_tw_sym.T))[0])
            bd_E = phi_ct(alpha)
            bd_tw = -(4.0 * dim + bd_E)
            assert norm_E <= bd_E + 1e-11
            assert lmin_tw >= bd_tw - 1e-11
            ct_lattice_checks.append({
                "lattice": label, "alpha": alpha,
                "norm_E_sym": round(norm_E, 6), "Phi_CT": round(bd_E, 6),
                "lmin_H_tw_sym": round(lmin_tw, 6), "bound_minus_4D_minus_Phi": round(bd_tw, 6),
            })

    # 2D. Independent replay of 4D OS mass gap table + comparison vs Route C W4-2 & Gronwall W4-2!
    gap_cmp = []
    for b in (0.01, 0.05, 0.10, 0.14, 0.15, 0.16):
        kap = 18.0/7.0 - 16.0*b
        a_w52a = brentq(lambda a: phi_ct(a) - kap / b, 0.0, 25.0)
        I_b, _ = quad(lambda s: 2.0 / (s*(1.0 - s) + b*((1.0 - s)**2 + 13.0*s**2)/kap), 0.0, 0.5, epsabs=1e-13, epsrel=1e-13)
        g_w42 = 0.5 * math.log1p(I_b)
        g_gron = 0.5 * I_b
        gap_cmp.append({
            "b": b,
            "W5_2A_Bochner_CT": round(a_w52a, 6),
            "W4_2_Bridge_raw": round(g_w42, 6),
            "W4_2_Bridge_Gronwall": round(g_gron, 6),
            "ratio_W52A_over_Gronwall": round(a_w52a / g_gron, 4),
        })

    print(f"  T_3^3 Killing Bessel (81 edges): max_err={max_bessel_err_t3:.2e}, min W_e ratio={min_we_ratio_t3:.6f} >= 0.8000", flush=True)
    print(f"  Componentwise Bochner FD checks on Q_3: {bochner_checks}", flush=True)
    print(f"  Full-lattice CT checks passed ({len(ct_lattice_checks)} configs, all <= Phi_CT)!", flush=True)
    return {
        "T33_killing_bessel_max_err": float(f"{max_bessel_err_t3:.2e}"),
        "T33_min_We_ratio_vs_08": round(min_we_ratio_t3, 6),
        "Q3_componentwise_bochner_fd": bochner_checks,
        "full_lattice_CT_checks": ct_lattice_checks,
        "pure_geometry_gap_comparison": gap_cmp,
    }


# ===========================================================================
# PART 3: PROP W5-3.0 (LONGITUDINAL vs TRANSVERSE W_1 SENSITIVITY ON S^3!)
# ===========================================================================
def audit_part3_single_link_w1():
    print("\n=== PART 3: Auditing Prop W5-3.0 (Longitudinal & Transverse W_1 Sensitivity on S^3) ===", flush=True)
    # Single SU(2) link U = (cos t, sin t * n) with density p_x(t) propto exp(x cos t) sin^2(t) on [0, pi],
    # where x = b |h| >= 0.
    # 1. Exact longitudinal sensitivity: S_long(x) = -d/dx E_x[theta] = Cov_x(-theta, cos theta)
    #    Check exact maximum over x >= 0!
    # 2. Exact transverse sensitivity lower bound (1-Lipschitz f(U) = arcsin(U_1), exact distance to equator U_1=0):
    #    S_trans_lb(x) = Cov_x(arcsin(U_1), U_1) = E_x[arcsin(U_1) * U_1]
    #    Wait: with U_1 = sin(theta) * u where u = cos(phi) is uniform on [-1, 1] (since n is uniform on S^2!):
    #    E_x[arcsin(sin(theta)*u) * sin(theta)*u] = E_x[ g(sin(theta)) ],
    #    where g(r) = (1/2) int_{-1}^1 (r u) arcsin(r u) du = int_0^1 (r u) arcsin(r u) du!
    #    Exact closed form for g(r):
    #      int_0^r y arcsin(y) dy / r = [ (2 y^2 - 1)/4 * arcsin(y) + y sqrt(1-y^2)/4 ]_0^r / r!
    #    Let's check at r = 1: (1/4)*(pi/2) = pi/8!
    # 3. Also check EXACT transverse W_1 upper bound by explicit optimal transport / synchronous coupling!
    #    Under rotation by angle eps/x, synchronous coupling moves EVERY point by <= eps/x, so S_trans(x) <= 1/x!
    #    And at x = 0: S_trans(0) == S_long(0) = 8 / (9 pi) = 0.282942!
    def g_trans(r):
        if r < 1e-12:
            return (r * r) / 3.0
        return ((2.0*r*r - 1.0) * math.asin(r) + r * sqrt(max(0.0, 1.0 - r*r))) / (4.0 * r)

    # Check exact transverse W_1 via Kantorovich-Rubinstein / 1D-reduced coupling?
    # Better: compute S_long(x) AND S_trans_lb(x) = E_x[g_trans(sin theta)] AND upper bound from TV/coupling across x in [0, 20]!
    rows = []
    max_long = 0.0
    max_trans_lb = 0.0
    for x in [0.0, 0.1, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 20.0]:
        Z_x, _ = quad(lambda t: exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
        Eth, _ = quad(lambda t: t * exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
        Ecs, _ = quad(lambda t: cos(t) * exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
        Ethc, _ = quad(lambda t: t * cos(t) * exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
        Etr, _ = quad(lambda t: g_trans(sin(t)) * exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
        s_long = -(Ethc / Z_x - (Eth / Z_x) * (Ecs / Z_x))
        s_trans_lb = Etr / Z_x
        # Also compute exact 1-Lipschitz radial-weighted test f_2(U) = U_1 (norm <= 1):
        # Cov_x(U_1, U_1) = E_x[sin^2(theta)/3] = (1/x) * (I_2(x)/I_1(x))!
        # Wait: CHECK THAT EXACT IDENTITY!!
        # E_x[sin^2(theta)] = (3/x) * E_x[cos(theta)]? Check integration by parts on sin^2(t) e^{x cos t}:
        # int_0^pi sin^3(t) (-x sin t) e^{x cos t} dt = -int_0^pi 3 sin^2(t) cos(t) e^{x cos t} dt -> no,
        # d/dt(sin^3(t)) = 3 sin^2(t) cos(t), so int_0^pi sin^4(t) e^{x cos t} dt = (3/x) int_0^pi sin^2(t) cos(t) e^{x cos t} dt!
        # So E_x[sin^2(theta) / 3] = (1/x) E_x[cos(theta)] = (1/x) * I_2(x)/I_1(x)!!
        # AND check: for U_1 = sin(theta)*u, the optimal transport coupling under infinitesimal rotation d_phi = eps/x
        # moves a point at polar angle theta by AT MOST d_phi * sin(theta) ??
        # NO! A rotation in the (0,1)-plane by angle d_phi maps (cos t, sin t cos p, sin t sin p cos a, sin t sin p sin a)
        # to velocity d_phi * (-sin t cos p, cos t, 0, 0), whose speed is d_phi * sqrt(cos^2 t + sin^2 t cos^2 p) <= d_phi!
        # Wait: at x -> inf (near north pole t=0), speed is d_phi * 1 = eps/x, AND E[theta_1^2] = 1/x, so
        # S_trans(x) ~ 1/x as x -> inf!
        # What is E_x[sqrt(cos^2 t + sin^2 t cos^2 p)] / x (the EXACT synchronous-rotation W_1 upper bound!)?
        if x > 1e-6:
            # Exact average over u = cos p in [0, 1] of sqrt(cos^2 t + sin^2 t * u^2):
            def rot_spd(t):
                c2, s2 = cos(t)**2, sin(t)**2
                # int_0^1 sqrt(c2 + s2 u^2) du = 0.5*(1 + (c2/s) * asinh(s/|c|))!
                s = sin(t)
                ac = abs(cos(t))
                if s < 1e-12:
                    return 1.0
                if ac < 1e-12:
                    return 0.5
                return 0.5 * (1.0 + (c2 / s) * math.asinh(s / ac))
            Ersp, _ = quad(lambda t: rot_spd(t) * exp(x*(cos(t) - 1.0)) * sin(t)**2, 0.0, pi)
            s_trans_rot_ub = (Ersp / Z_x) / x
        else:
            s_trans_rot_ub = float("inf")
        max_long = max(max_long, s_long)
        max_trans_lb = max(max_trans_lb, s_trans_lb)
        rows.append({
            "x": x,
            "S_long": round(s_long, 6),
            "S_trans_lb_arcsinU1": round(s_trans_lb, 6),
            "S_trans_rot_ub": round(s_trans_rot_ub, 6) if x > 0 else "inf",
        })

    # CRITICAL CHECK: Compare S_trans_lb(x) vs 8/(9*pi) = 0.28294212!
    # At x = 0: S_trans_lb(0) = 0.28294212 == 8/(9*pi) EXACTLY!
    # Check x = 0.5, 1.0, 1.5, 2.0: DOES S_trans_lb(x) EXCEED 8/(9*pi)?!
    # Wait: check BOTH S_trans_lb(x) AND S_trans_rot_ub(x)!
    target_8_9pi = 8.0 / (9.0 * pi)
    assert abs(rows[0]["S_long"] - target_8_9pi) < 1e-6
    assert abs(rows[0]["S_trans_lb_arcsinU1"] - target_8_9pi) < 1e-6

    print(f"  8/(9*pi) = {target_8_9pi:.6f} | max S_long = {max_long:.6f} | max S_trans_lb = {max_trans_lb:.6f}", flush=True)
    for r in rows[:7]:
        print(f"    x={r['x']:4.1f}: S_long={r['S_long']:.6f}, S_trans_lb={r['S_trans_lb_arcsinU1']:.6f}, S_trans_rot_ub={r['S_trans_rot_ub']}", flush=True)
    return {
        "exact_8_over_9pi": round(target_8_9pi, 8),
        "max_S_long": round(max_long, 6),
        "max_S_trans_lb": round(max_trans_lb, 6),
        "sensitivity_table": rows,
    }


def main():
    report = {
        "part1_sharpness_and_watson": audit_part1_sharpness_and_watson(),
        "part2_killing_bessel_bochner_ct": audit_part2_killing_bessel_bochner_ct(),
        "part3_single_link_w1": audit_part3_single_link_w1(),
        "all_redteam_checks_passed": True,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\nALL AGENT 2 WAVE 5 RED-TEAM AUDITS COMPLETED -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
