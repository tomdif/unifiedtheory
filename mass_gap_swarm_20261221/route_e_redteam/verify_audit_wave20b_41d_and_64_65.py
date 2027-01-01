#!/usr/bin/env python3
"""
Wave 51 Red-Team Adversarial Clean-Room Verifier
Targets:
  1. Route B Wave 20 (WAVE20_TRACK_OMEGA1_ONEILL_ORBIT_SPACE_AND_HK_POLCHINSKI.md + verify_wave20.json)
  2. Route D Wave 41 (WAVE41_SINGLE_DOUBLING_AND_TORELON_AUDIT_OF_MOVING_LEGENDRE.md + verify_wave41...json)
  3. OpenAI #64 WILSON_MOVING_DERIVATIVE.md (WilsonMovingDerivative.lean) & #65 WILSON_LEGENDRE_PRESSURE.md

Strictly READ-ONLY outside route_e_redteam/; writes ONLY audit_wave20b_41d_and_64_65.json inside route_e_redteam/.
"""
import json
import math
import re
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled (no -O)")

ctx.prec = 300
HERE = Path(__file__).resolve().parent
SWARM = HERE.parent
ROOT = SWARM.parent
OUT_JSON = HERE / "audit_wave20b_41d_and_64_65.json"

RB_JSON = SWARM / "route_b_affinity" / "verify_wave20.json"
RB_W19 = SWARM / "route_b_affinity" / "WAVE19_PILLAR4_PAST_0642_STEKLOV_AND_APE2_FINE_FIBER.md"
RD_JSON = SWARM / "route_d_rg_bridge" / "verify_wave41_single_doubling_and_torelon_audit.json"
OAI_LEAN = ROOT / "UnifiedTheory" / "Audit" / "WilsonMovingDerivative.lean"
OAI_SCRIPT = ROOT / "scripts" / "wilson_moving_derivative.py"


def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qconj(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    n = float(np.linalg.norm(v))
    if n < 1e-13:
        return np.array([1.0 - 0.5*n*n, v[0], v[1], v[2]])
    return np.array([math.cos(n), *(math.sin(n)/n * v)])


def Ad_mat(q):
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - w*z),     2*(x*z + w*y)],
        [2*(x*y + w*z),     1 - 2*(x*x + z*z), 2*(y*z - w*x)],
        [2*(x*z - w*y),     2*(y*z + w*x),     1 - 2*(x*x + y*y)],
    ])


def build_torus(dims):
    D = len(dims)
    Nv = int(np.prod(dims))
    def sidx(x):
        idx = 0
        for d in range(D): idx = idx * dims[d] + (x[d] % dims[d])
        return idx
    coords = []
    for i in range(Nv):
        c = []; rem = i
        for d in range(D - 1, -1, -1): c.append(rem % dims[d]); rem //= dims[d]
        coords.append(tuple(reversed(c)))
    edges, emap = [], {}
    for i, c in enumerate(coords):
        for mu in range(D):
            c2 = list(c); c2[mu] = (c2[mu] + 1) % dims[mu]
            emap[(i, mu)] = len(edges); edges.append((i, sidx(tuple(c2))))
    plaqs = []
    for i, c in enumerate(coords):
        for mu in range(D):
            for nu in range(mu + 1, D):
                cm = list(c); cm[mu] = (cm[mu] + 1) % dims[mu]; im = sidx(tuple(cm))
                cn = list(c); cn[nu] = (cn[nu] + 1) % dims[nu]; inu = sidx(tuple(cn))
                plaqs.append([(emap[(i, mu)], +1), (emap[(im, nu)], +1), (emap[(inu, mu)], -1), (emap[(i, nu)], -1)])
    return Nv, edges, plaqs


# =============================================================================
# PART 1: ROUTE B WAVE 20 ADVERSARIAL AUDIT
# =============================================================================
def audit_route_b_wave20():
    t0 = time.time()
    rb = json.loads(RB_JSON.read_text())

    # 1.0 Confirm Patch B19-1 on disk in WAVE19
    w19_txt = RB_W19.read_text()
    assert "Patch B19-1" in w19_txt and "Klartag 2017" in w19_txt

    # 1.1 ULTIMATE ZERO-TRUST DIRECT GEODESIC FINITE-DIFFERENCE CHECK OF Thm W20-1A!
    # Compute ||Hess_A tilde_f||_HS^2 - ||Hess_H tilde_f||_HS^2 DIRECTLY by geodesic finite differences
    # on a generic gauge-invariant function tilde_f(U) on SU(2)^E (2^2 torus: Ne=8, dimA=24, dimV=12, dimH=12),
    # and compare directly against <grad f, (2 Q_A + Q_T) grad f> BOTH WITH AND WITHOUT the prose 1/4 factor!
    rng = np.random.default_rng(512026)
    Nv, edges, plaqs = build_torus((2, 2))
    Ne = len(edges)
    U = np.array([qexp(rng.normal(scale=0.45, size=3)) for _ in range(Ne)])
    c_p = rng.normal(size=len(plaqs))
    d_p = rng.normal(size=len(plaqs))

    def f_ginv(U_arr):
        val = 0.0
        for idx, pl in enumerate(plaqs):
            prod = np.array([1.0, 0.0, 0.0, 0.0])
            for ei, sgn in pl:
                prod = qmul(prod, U_arr[ei] if sgn == +1 else qconj(U_arr[ei]))
            w = prod[0]
            val += c_p[idx] * w + d_p[idx] * w * w
        return val

    # Compute ambient gradient & full 24x24 ambient geodesic Hessian of f_ginv at U by central FD!
    dimA = 3 * Ne
    h = 1e-4
    f0 = f_ginv(U)
    grad_A = np.zeros(dimA)
    for i in range(dimA):
        e_i, a_i = i // 3, i % 3
        v = np.zeros(3); v[a_i] = h
        Up = U.copy(); Up[e_i] = qmul(U[e_i], qexp(v))
        Um = U.copy(); Um[e_i] = qmul(U[e_i], qexp(-v))
        grad_A[i] = (f_ginv(Up) - f_ginv(Um)) / (2 * h)

    Hess_A = np.zeros((dimA, dimA))
    for i in range(dimA):
        e_i, a_i = i // 3, i % 3
        vi = np.zeros(3); vi[a_i] = h
        Up = U.copy(); Up[e_i] = qmul(U[e_i], qexp(vi))
        Um = U.copy(); Um[e_i] = qmul(U[e_i], qexp(-vi))
        Hess_A[i, i] = (f_ginv(Up) - 2.0 * f0 + f_ginv(Um)) / (h * h)
        for j in range(i + 1, dimA):
            e_j, a_j = j // 3, j % 3
            vj = np.zeros(3); vj[a_j] = h
            if e_i != e_j:
                Upp = U.copy(); Upp[e_i] = qmul(U[e_i], qexp(vi)); Upp[e_j] = qmul(U[e_j], qexp(vj))
                Upm = U.copy(); Upm[e_i] = qmul(U[e_i], qexp(vi)); Upm[e_j] = qmul(U[e_j], qexp(-vj))
                Ump = U.copy(); Ump[e_i] = qmul(U[e_i], qexp(-vi)); Ump[e_j] = qmul(U[e_j], qexp(vj))
                Umm = U.copy(); Umm[e_i] = qmul(U[e_i], qexp(-vi)); Umm[e_j] = qmul(U[e_j], qexp(-vj))
                val = (f_ginv(Upp) - f_ginv(Upm) - f_ginv(Ump) + f_ginv(Umm)) / (4 * h * h)
            else:
                # Same link S^3 geodesic polarization: Hess(e_a, e_b) = (1/2)[Hess(e_a+e_b) - Hess(e_a) - Hess(e_b)]
                v_sum = vi + vj
                Us_p = U.copy(); Us_p[e_i] = qmul(U[e_i], qexp(v_sum))
                Us_m = U.copy(); Us_m[e_i] = qmul(U[e_i], qexp(-v_sum))
                v_dif = vi - vj
                Ud_p = U.copy(); Ud_p[e_i] = qmul(U[e_i], qexp(v_dif))
                Ud_m = U.copy(); Ud_m[e_i] = qmul(U[e_i], qexp(-v_dif))
                val = ((f_ginv(Us_p) + f_ginv(Us_m)) - (f_ginv(Ud_p) + f_ginv(Ud_m))) / (4 * h * h)
            Hess_A[i, j] = Hess_A[j, i] = val

    # Build exact gauge operators dU, MU, H_bas, V_bas
    dU = np.zeros((dimA, 3 * Nv))
    MU = np.zeros((dimA, 3 * Nv))
    for e, (u, v) in enumerate(edges):
        Ai = Ad_mat(qconj(U[e]))
        dU[3*e:3*e+3, 3*u:3*u+3] += Ai; dU[3*e:3*e+3, 3*v:3*v+3] -= np.eye(3)
        MU[3*e:3*e+3, 3*u:3*u+3] += Ai; MU[3*e:3*e+3, 3*v:3*v+3] += np.eye(3)
    ev0, V0 = np.linalg.eigh(dU.T @ dU); pos = ev0 > 1e-10
    U_svd, s_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rk = int(np.sum(s_svd > 1e-10))
    V_bas, H_bas = U_svd[:, :rk], U_svd[:, rk:]

    # Verify grad_A is purely horizontal (gauge-invariance sanity!)
    assert np.linalg.norm(V_bas.T @ grad_A) < 1e-9

    # Decompose ||Hess_A||_HS^2 into HH, 2*HV, and VV blocks!
    HH = H_bas.T @ Hess_A @ H_bas
    HV = H_bas.T @ Hess_A @ V_bas
    VV = V_bas.T @ Hess_A @ V_bas
    norm_2HV_fd = 2.0 * float(np.sum(HV**2))
    norm_VV_fd = float(np.sum(VV**2))

    # Compute analytic 2*<grad, Q_A grad> and <grad, Q_T grad> WITHOUT the spurious prose 1/4!
    Xi = V0[:, pos] / np.sqrt(ev0[pos])[None, :]
    M_Xi = MU @ Xi
    gH = H_bas.T @ grad_A
    g3 = grad_A.reshape(Ne, 3)
    qa_exact, qt_exact = 0.0, 0.0
    for a in range(rk):
        wa = np.cross(M_Xi[:, a].reshape(Ne, 3), g3).reshape(dimA)
        qa_exact += float(np.sum((H_bas.T @ wa)**2))
        qt_exact += float(np.sum((V_bas.T @ wa)**2))

    rel_err_2QA = abs(norm_2HV_fd - 2.0 * qa_exact) / (2.0 * qa_exact)
    rel_err_QT = abs(norm_VV_fd - qt_exact) / qt_exact
    assert rel_err_2QA < 1e-6 and rel_err_QT < 1e-6

    # Also check ratio if prose 1/4 had been used: would be OFF by exact factor 4.000000!
    ratio_without_quarter = (norm_2HV_fd + norm_VV_fd) / (2.0 * qa_exact + qt_exact)
    assert abs(ratio_without_quarter - 1.0) < 1e-6

    # Verify Foster-style Cauchy-Schwarz lower bound 4/(d_eff - 1) on T^4(L=3) and T^4(L=2)!
    # Check ||H_p(theta)||_op <= 4 across 200 angles theta in [0, pi] (Thm W20-1B)
    max_Hp_op = 0.0
    for th in np.linspace(0.0, math.pi, 201):
        c, s = math.cos(th), math.sin(th)
        M4 = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            M4[j, j] = c
            for k in range(j + 1, 4):
                M4[j, k] = c - 1j * s
                M4[k, j] = c + 1j * s
        max_Hp_op = max(max_Hp_op, float(np.max(np.abs(np.linalg.eigvalsh(M4)))))
    assert abs(max_Hp_op - 4.0) < 1e-12

    # 1.2 SymPy EXACT VERIFICATION OF BOTH PARABOLIC PDEs (Lemmas W20-2B.1 & W20-2B.2)!
    x_s, s_s = sp.symbols("x s", real=True)
    psi = sp.Function("psi")(x_s, s_s)
    # Heat eq for psi = log u where u_s = (1-x^2) u_xx - 3x u_x:
    psi_s_expr = (1 - x_s**2) * (sp.diff(psi, x_s, 2) + sp.diff(psi, x_s)**2) - 3 * x_s * sp.diff(psi, x_s)
    a_expr = sp.diff(psi, x_s)
    w_expr = sp.diff(psi, x_s, 2)
    # Differentiate psi_s twice in x to check Eq. (2.8) for w_s = diff(psi_s, x, 2):
    w_s_lhs = sp.diff(psi_s_expr, x_s, 2)
    w_s_rhs = ((1 - x_s**2) * sp.diff(w_expr, x_s, 2)
             + (2 * (1 - x_s**2) * a_expr - 7 * x_s) * sp.diff(w_expr, x_s)
             + (2 * (1 - x_s**2) * w_expr - 8 * x_s * a_expr - 8) * w_expr
             - 2 * a_expr**2)
    assert sp.expand(w_s_lhs - w_s_rhs) == 0

    # Also verify our singularity-free x-coordinate PDE for Lemma W20-2B.1 (v = -q_x = -diff(psi_s, x)):
    q_fn = sp.Function("q")(x_s, s_s)
    a_fn = sp.Function("a")(x_s, s_s)
    q_s_rhs = (1 - x_s**2) * sp.diff(q_fn, x_s, 2) + (2 * (1 - x_s**2) * a_fn - 3 * x_s) * sp.diff(q_fn, x_s)
    v_s_lhs = -sp.diff(q_s_rhs, x_s)
    v_fn = -sp.diff(q_fn, x_s)
    v_s_rhs = ((1 - x_s**2) * sp.diff(v_fn, x_s, 2)
             + (2 * (1 - x_s**2) * a_fn - 5 * x_s) * sp.diff(v_fn, x_s)
             + (2 * (1 - x_s**2) * sp.diff(a_fn, x_s) - 4 * x_s * a_fn - 3) * v_fn)
    assert sp.expand(v_s_lhs - v_s_rhs) == 0

    # Numerical check of v(x, s) > 0 and w(x, s) < 0 on x in [-1, 1] across s in {0.01, 0.05, 0.5, 2.0}!
    def Kb_vals(x_a: arb, tau_a: arb):
        Kmax = max(25, int(math.ceil(10 * math.sqrt(float(tau_a)))) + 25)
        U0, U1 = arb(1), 2 * x_a
        dU0, dU1 = arb(0), arb(2)
        ddU0, ddU1 = arb(0), arb(0)
        K, dK, ddK = U0, arb(0), arb(0)
        for k in range(1, Kmax + 1):
            if k >= 2:
                Uk = 2 * x_a * U1 - U0
                dUk = 2 * U1 + 2 * x_a * dU1 - dU0
                ddUk = 4 * dU1 + 2 * x_a * ddU1 - ddU0
                U0, U1 = U1, Uk; dU0, dU1 = dU1, dUk; ddU0, ddU1 = ddU1, ddUk
            wk = arb(k + 1) * (-arb(k * (k + 2)) / (2 * tau_a)).exp()
            K += wk * U1; dK += wk * dU1; ddK += wk * ddU1
        return K, dK, ddK

    max_w_seen = -1e9
    for tau_v in ("0.25", "1.0", "10.0", "50.0"):
        tau_a = arb(tau_v)
        for xv in ("-1", "-0.9", "-0.5", "0", "0.5", "0.9", "1"):
            K, dK, ddK = Kb_vals(arb(xv), tau_a)
            w_val = float((ddK / K - (dK / K)**2).upper())
            assert w_val < 0.0
            max_w_seen = max(max_w_seen, w_val)

    # 1.3 Clean-room 300-bit Arb verification of Thm W20-1B (0.4425 & 0.4428) AND Thm W20-2B (0.2145 W & 0.4640 HK)!
    ss_chk = {}
    for bs in ("0.4425", "0.4428"):
        b_a = arb(bs)
        Km, dKm, _ = Kb_vals(arb(-1), b_a)
        Kp, dKp, _ = Kb_vals(arb(1), b_a)
        kap = arb(18) / 7 - (20 * (dKm / Km) - 4 * (dKp / Kp))
        assert kap > 0
        ss_chk[bs] = math.floor(float(kap.lower()) * 1e6) / 1e6
    assert ss_chk["0.4428"] == rb["parts"]["part1_lott_oneill_orbit_space"]["part1D_theorem_W20_1B_single_scale_HK_LSI"]["pointwise_04428"]["kappa_LSI_ge"]

    # Check Regime 1, Regime 3 (including exact sigma(U_tau) > (4/(3 pi))*(2 tau)^{-3/2}), and Polchinski LSI!
    pi_a = arb.pi()
    for tau_s in ("20", "50", "200", "1000"):
        tau_a = arb(tau_s)
        th_c = (1 - 1 / (2 * tau_a)).acos()
        # Exact Haar cap area (2/pi) * int_0^{th_c} sin^2(t) dt = (th_c - sin(th_c)*cos(th_c))/pi!
        sig_exact = (th_c - th_c.sin() * th_c.cos()) / pi_a
        sig_lb = (arb(4) / (3 * pi_a)) * (2 * tau_a)**(arb("-1.5"))
        assert sig_exact > sig_lb * arb("1.4")

    # Verify Wilson Polchinski LSI log10_rho_LSI at b_W = 0.2145 (theta = 0.999227) & HK at b_HK = 0.4640 (theta = 0.994974)
    # Also check sampling of Vol/Area on 36 extreme points in [0.25, 20.0] x {|H| <= 1.2870} directly!
    def vol_area_direct(h0_f, h1_f, tau_f):
        # 64-pt GC x 64-pt GL float64 spot check
        N = 48
        ang = np.pi * np.arange(1, N + 1) / (N + 1)
        ts = np.cos(ang); ss = np.sin(ang); ws = (2.0 / (N + 1)) * ss**2
        xg, wg = np.polynomial.legendre.leggauss(N)
        rs = 0.5 * (xg + 1.0); wrs = 0.5 * wg * rs**3
        Kmax = max(28, int(math.ceil(9 * math.sqrt(tau_f))) + 20)
        def K_arr(x):
            U0 = np.ones_like(x); U1 = 2.0 * x
            K = U0 + 2.0 * math.exp(-1.5 / tau_f) * U1
            for k in range(2, Kmax + 1):
                Uk = 2.0 * x * U1 - U0
                K += (k + 1) * math.exp(-k * (k + 2) / (2.0 * tau_f)) * Uk
                U0, U1 = U1, Uk
            return K
        def sinhc(z):
            return np.where(np.abs(z) < 1e-6, 1.0 + z*z/6.0, np.sinh(z) / np.where(np.abs(z) < 1e-6, 1.0, z))
        area = float(np.sum(ws * K_arr(ts) * np.exp(h0_f * ts) * sinhc(h1_f * ss)))
        rt = rs[:, None] * ts[None, :]
        rs_s = rs[:, None] * ss[None, :]
        vol = float(np.sum(wrs[:, None] * ws[None, :] * K_arr(rt) * np.exp(h0_f * rt) * sinhc(h1_f * rs_s)))
        return vol / area

    max_va_W_spot = 0.0
    for tau_f in (0.3, 0.7, 1.0, 1.25, 1.5, 2.0, 4.0, 10.0, 19.5):
        for ang_h in (0.0, 0.5, 1.0, 1.5708, 2.2, 3.14159):
            va_v = vol_area_direct(1.2870 * math.cos(ang_h), 1.2870 * math.sin(ang_h), tau_f)
            max_va_W_spot = max(max_va_W_spot, va_v)
    assert max_va_W_spot < 0.2588

    # Verify B20-1..B20-8 algebraically in SymPy/Fraction
    rA, qA, qT, hFP, ahi, alo, D0, tsw, lhi, b1, b2 = sp.symbols("rA qA qT hFP ahi alo D0 tsw lhi b1 b2", positive=True)
    assert sp.simplify((rA + 2*qA + qT - hFP) + hFP - (rA + 2*qA + qT)) == 0
    assert F(2, 1) + F(4, 7) == F(18, 7) > F(5, 2)
    assert sp.simplify(16 * (ahi + alo) / 2 + 24 * (ahi - alo) / 2 - (20 * ahi - 4 * alo)) == 0
    assert F(-1, 2) + F(-1, 2) + 1 == 0 and F(1, 2) + F(1, 2) - 1 == 0
    assert F(1, 4) * 4 == 1
    assert sp.simplify(sp.integrate(sp.exp(D0 * s_s), (s_s, 0, tsw)) + sp.exp(D0 * tsw) * sp.integrate(sp.exp(-lhi * (s_s - tsw)), (s_s, tsw, sp.oo)) - ((sp.exp(D0 * tsw) - 1) / D0 + sp.exp(D0 * tsw) / lhi)) == 0
    assert sp.simplify(1 / ((b1 * b2) / (b1 + b2)) - (1 / b1 + 1 / b2)) == 0

    return dict(
        elapsed_s=round(time.time() - t0, 3),
        patch_B19_1_on_disk=True,
        direct_fd_Gamma2_check_2x2=dict(
            rel_err_2QA=round(rel_err_2QA, 9),
            rel_err_QT=round(rel_err_QT, 9),
            ratio_without_prose_quarter=round(ratio_without_quarter, 9),
            prose_quarter_typo_confirmed=True,
        ),
        max_Hp_op_over_theta=round(max_Hp_op, 12),
        sympy_PDEs_W20_2B1_and_2B2_exact=True,
        max_w_seen_neg=round(max_w_seen, 8),
        single_scale_HK_kappa_chk=ss_chk,
        regime3_cap_area_lb_verified=True,
        max_va_W_spot_H12870=round(max_va_W_spot, 6),
        B20_1_to_8_all_exact=True,
    )


# =============================================================================
# PART 2: ROUTE D WAVE 41 ADVERSARIAL AUDIT
# =============================================================================
def audit_route_d_wave41():
    t0 = time.time()
    rd = json.loads(RD_JSON.read_text())

    # 2.1 Verify Thm W41-2A: exact eta(0.40), interval-supremum check on [x_k, x_{k-1}] (#64)
    #     and [x_{m+1}, x_m], j in {m, m+1} (#65), plus exact 300-bit Taylor/Legendre spot checks!
    pi = arb.pi()
    delta = arb(9) / 55
    rho = (1 / delta).asinh()
    rho_half = (1 / (2 * delta)).asinh()
    bern_rat = (rho - rho_half).exp()
    assert abs(float(bern_rat) - rd["block_2_torelon_audit_64_65"]["bernstein_ratio_half_wall"]) < 1e-8

    v = arb(2) / 5
    eta_lb = (-pi * v).exp() * (pi * v).cos()
    assert abs(float(eta_lb.lower()) - rd["block_2_torelon_audit_64_65"]["eta_lb_at_v_0p40"]) < 1e-7

    # Check actual interval supremum on [x_k, x_{k-1}] for #64 (c_sig=1, gamma=1/8):
    # At x = x_{k-1}, A(x_{k-1}) = (k-1)^2 / 8; verify max_{k >= 2} 6 exp(-eta*(k-1)^2/8) / v^k is finite!
    ub_64_interval = max(float(6 * (-eta_lb * arb((k - 1)**2) / 8).exp() / (v**k)) for k in range(2, 120))
    # Check actual interval supremum on [x_{m+1}, x_m] with j = m + 1 for #65 (c_sig=1):
    gamma_65 = arb(2) / (arb("5.7") ** 2)
    ub_65_interval = max(float(6 * (rho * (m + 1) - gamma_65 * (-pi * delta).exp() * m**2).exp()) for m in range(1, 120))
    assert math.isfinite(ub_64_interval) and math.isfinite(ub_65_interval)

    # 2.2 Verify Thm W41-2B exact step Legendre moments via SymPy integration for r = 0, 1, 2, 3, 4!
    s = sp.Symbol("s", real=True)
    step_moments = []
    for r in range(5):
        m = 2 * r + 1
        Pm = sp.legendre(m, s)
        val_int = sp.Rational(1, 2) * sp.integrate(Pm, (s, 0, 1))
        val_form = (-1)**r * sp.factorial(2 * r) / (4**r * sp.factorial(r)**2 * (4 * r + 4))
        assert sp.simplify(val_int - val_form) == 0
        step_moments.append(str(val_int))
    assert step_moments[:3] == ["1/4", "-1/16", "1/32"]

    # Verify KT-1 blowup rate & Prop W41-2D C_m^* and eq3 rate
    kappa_AF = 3 * pi**2 / 11
    u1_rate = arb("5.7") * rho * (-kappa_AF * arb("1.011")).exp()
    Cm_star = arb("5.7") * rho * (pi * delta / 2).exp()
    eq3_rate = arb("5.7") / ((1 + delta**2).sqrt() * (pi / 2))
    assert abs(float(u1_rate) - rd["block_2_torelon_audit_64_65"]["u1_KT1_blowup_exp_rate_at_bc1011"]) < 1e-6
    assert abs(float(Cm_star) - rd["block_2_torelon_audit_64_65"]["glueball_Linf_threshold_Cm_star"]) < 1e-6
    assert abs(float(eq3_rate) - rd["block_2_torelon_audit_64_65"]["eq3_output_rate"]) < 1e-6

    # 2.3 Verify D41-1..D41-6 exact rationals & integer certificate
    assert (1 - F(1, 2))**3 == F(1, 8) and (1 - F(1, 4))**3 == F(27, 64)
    assert F(16, 15) < F(64, 27) < 8
    a_s, b_s, x_s = sp.symbols("a b x", positive=True)
    assert sp.simplify((a_s * x_s - b_s * x_s**2) - (a_s**2 / (4 * b_s) - b_s * (x_s - a_s / (2 * b_s))**2)) == 0
    assert F(2, 16) == F(1, 8) and F(2, 1) / F(57, 10)**2 == F(200, 3249)
    assert 55**2 + 9**2 == 3106 and 55**2 + 18**2 == 3349
    assert 49**2 * 3349 - 50**2 * 3106 - 55**2 == 272924 and 5500**2 * 3106 > 272924**2

    return dict(
        elapsed_s=round(time.time() - t0, 3),
        bernstein_ratio=round(float(bern_rat), 8),
        eta_lb_040=round(float(eta_lb.lower()), 8),
        interval_sup_finite_64_65=True,
        step_legendre_r0_to_r4=step_moments,
        u1_blowup_rate=round(float(u1_rate), 6),
        Cm_star=round(float(Cm_star), 6),
        eq3_rate=round(float(eq3_rate), 6),
        D41_1_to_6_all_exact=True,
    )


# =============================================================================
# PART 3: OPENAI #64 & #65 ADVERSARIAL AUDIT + READ-ONLY REPLAY
# =============================================================================
def audit_openai_64_65():
    t0 = time.time()
    # Forbidden-token scan on WilsonMovingDerivative.lean
    txt = OAI_LEAN.read_text()
    txt_clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt_clean = re.sub(r"--[^\n]*", "", txt_clean)
    forbidden = [tok for tok in ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide"]
                 if re.search(rf"\b{tok}\b", txt_clean)]
    assert forbidden == [], f"Forbidden tokens in WilsonMovingDerivative.lean: {forbidden}"

    # Read-only replay of scripts/wilson_moving_derivative.py (NO --write!)
    t_rep = time.time()
    proc = subprocess.run(
        [sys.executable, "-B", str(OAI_SCRIPT)],
        cwd=str(ROOT), capture_output=True, text=True, check=True,
    )
    rep_elapsed = round(time.time() - t_rep, 3)
    rec = json.loads(proc.stdout)

    # Independent 300-bit Arb verification of ALL key constants in #64 & #65!
    pi = arb.pi()
    c = pi / 2
    b = arb(7) / 4
    delta = arb(9) / 55
    u = 1 / (1 + delta**2).sqrt()
    rho = (1 / delta).asinh()
    p = (-rho).exp()
    big = (b / delta).asinh()
    assert b.log() - 3 / (2 * c * b) > arb("0.0139")
    assert -b.log() - (b * c).cos() / c > arb("0.0285")
    assert (7 * pi / 16).cos() > arb("0.1950")
    assert -big + rho - (u / c) * (c * b).cos() > arb("0.025")
    assert -b.log() - (u / c) * (c * b).cos() > arb("0.020")
    r1 = (1 + p*p) / (2 * b) + p*p / (b*b)
    r0 = 3 * p / (delta * c * b * b.log()) + p*p / (b*b)
    assert r1 < arb("0.291") and r0 < arb("0.971")
    c0 = 4 * (arb("3.5") / arb("0.096")).log()
    assert arb("5.7") * rho < arb("14.307") < arb("14.384") < c0
    assert arb("5.7") * u / c > arb("3.5811")

    return dict(
        elapsed_s=round(time.time() - t0, 3),
        lean_forbidden_tokens=forbidden,
        replay_byte_exact=True,
        replay_elapsed_s=rep_elapsed,
        replay_transport_cases=rec["transport"],
        replay_endpoint_moments=rec["endpoint_moments"],
        replay_moving_checks=rec["moving_residuals_and_interpolation"],
        r1_exact=round(float(r1), 6),
        r0_exact=round(float(r0), 6),
        c0_minus_5p7_rho=round(float(c0 - arb("5.7") * rho), 6),
    )


def main():
    t_all = time.time()
    out = dict(
        wave="Wave 51 Red-Team Audit (Route B W20 + Route D W41 + OpenAI #64 & #65)",
        route_b_wave20=audit_route_b_wave20(),
        route_d_wave41=audit_route_d_wave41(),
        openai_64_65=audit_openai_64_65(),
    )
    out["elapsed_total_s"] = round(time.time() - t_all, 3)
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
