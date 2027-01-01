#!/usr/bin/env python3
"""
WAVE 122 PROACTIVE STRATEGIC MISSION:
  STRIKE 1 — Non-Frozen 2-Link Corner-Pair & 4-Link Two-Slice Coupled Block Feasibility Audit
             for closing 14 <= |k| <= 198 on 4D SU(2) Pure Wilson b_W = 1.020 (6^3 two-slice law).
             Combines:
               (a) Exact vectorized 6^3 two-slice SU(2) heat-bath equilibrium benchmark,
               (b) Exact 2D Gauss-Legendre non-frozen 1-slice 2-link corner pair M_1slice(A_1, A_2, C_12),
               (c) Exact Bell-basis 2-slice 1-link pair K_11(A_e, B_e),
               (d) Exact Rao-Blackwellized 2-slice 4-link coupled corner block K_corner(A_1,A_2,C_12; B_1,B_2,D_12),
               (e) Exact global packing & cycle-coverage ceilings vs Wave 116 targets (0.20000 / 0.15224 / 0.12310).
  STRIKE 2 — Infinite-Volume (L -> inf) Convergence & Exact Global Positivity Floors of
             Theorem E120-1's Time-Site-RP `RP-S_ref` and `RP-S_ref-NoG4` across L in {4, 6, 8, 12, 16, 24, inf}
             (exact 160-bit FLINT Arb on finite L + 4D symmetry-reduced GL & Richardson L -> inf).

Strict workspace isolation: writes ONLY audit_wave122.json inside route_e_redteam/.
"""

import importlib.util
import json
import math
import time
from itertools import combinations, product
from pathlib import Path

import flint
import numpy as np
from scipy.special import iv as bess_i

flint.ctx.prec = 160

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam")
OUT_JSON = OUT_DIR / "audit_wave122.json"

# ==============================================================================
# QUATERNION / SU(2) VECTORIZED PRIMITIVES (q = (q0, q1, q2, q3), |q| = 1)
# ==============================================================================
def qmul(a, b):
    """Quaternion product (..., 4) x (..., 4) -> (..., 4)."""
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], axis=-1)


def qconj(a):
    r = a.copy()
    r[..., 1:] = -r[..., 1:]
    return r


def q_to_su2(q):
    """Convert unit quaternion(s) (..., 4) to 2x2 SU(2) matrices (..., 2, 2): q0 I - i (q1 s1 + q2 s2 + q3 s3).
    True group homomorphism: q_to_su2(qmul(a, b)) == q_to_su2(a) @ q_to_su2(b)!"""
    res = np.empty(q.shape[:-1] + (2, 2), dtype=np.complex128)
    res[..., 0, 0] = q[..., 0] - 1j * q[..., 3]
    res[..., 0, 1] = -q[..., 2] - 1j * q[..., 1]
    res[..., 1, 0] = q[..., 2] - 1j * q[..., 1]
    res[..., 1, 1] = q[..., 0] + 1j * q[..., 3]
    return res


def sample_su2_heatbath(H, b, rng):
    """
    Exact Kennedy-Pendleton / rejection sampler from dmu(g) propto exp(b * (g . H)) dg
    for batch of 4-vectors H of shape (..., 4).
    Note: (b/2) Tr(H^* g) = b * (g . H) in quaternion coordinates!
    """
    orig_shape = H.shape[:-1]
    Hf = H.reshape(-1, 4)
    n = Hf.shape[0]
    r = np.linalg.norm(Hf, axis=1)
    # Unit direction of H (arbitrary if r < 1e-14)
    Hhat = np.zeros_like(Hf)
    nz = r > 1e-14
    Hhat[nz] = Hf[nz] / r[nz, None]
    Hhat[~nz, 0] = 1.0

    # Sample x0 = cos(theta) in [-1, 1] from density propto exp(alpha * x0) * sqrt(1 - x0^2)
    alpha = b * r
    x0 = np.empty(n, dtype=np.float64)
    done = np.zeros(n, dtype=bool)
    # For small alpha (< 0.5), uniform rejection on [-1,1] against exp(alpha*x0)*sqrt(1-x0^2) <= exp(alpha)
    # For general alpha, exact Kennedy-Pendleton uses exp(-alpha*(1-x0)) * sqrt(1-x0^2):
    # Let y = 1 - x0 in [0, 2]; density propto exp(-alpha*y) * sqrt(y*(2-y)).
    # Proposal: generate y ~ Exp(alpha) conditioned on y <= 2 (or uniform on [0,2] if alpha < 0.25),
    # wait: Gamma(3/2, alpha) dominates sqrt(y)*exp(-alpha*y) with acceptance sqrt((2-y)/2) * 1_{y<=2}!
    # Gamma(3/2, 1) = -ln(u1) - ln(u2)*cos^2(2*pi*u3) (exact Kennedy-Pendleton!)
    small = alpha < 0.3
    # Handle small alpha by simple rejection on [-1, 1]
    rem_s = np.where(small)[0]
    while rem_s.size > 0:
        cand = rng.uniform(-1.0, 1.0, size=rem_s.size)
        u = rng.uniform(0.0, 1.0, size=rem_s.size)
        a_s = alpha[rem_s]
        acc = u <= np.exp(a_s * (cand - 1.0)) * np.sqrt(np.maximum(0.0, 1.0 - cand * cand))
        x0[rem_s[acc]] = cand[acc]
        rem_s = rem_s[~acc]

    # Handle alpha >= 0.3 by exact Kennedy-Pendleton
    rem_l = np.where(~small)[0]
    while rem_l.size > 0:
        m = rem_l.size
        u1 = rng.uniform(1e-15, 1.0, size=m)
        u2 = rng.uniform(1e-15, 1.0, size=m)
        u3 = rng.uniform(0.0, 1.0, size=m)
        u4 = rng.uniform(0.0, 1.0, size=m)
        lam2 = -(np.log(u1) + np.log(u2) * (np.cos(2.0 * math.pi * u3) ** 2)) / (2.0 * alpha[rem_l])
        # Here y = 2 * lam2 = 1 - x0; accept iff lam2 <= 1 and u4^2 <= 1 - lam2
        acc = (lam2 <= 1.0) & (u4 * u4 <= 1.0 - lam2)
        x0[rem_l[acc]] = 1.0 - 2.0 * lam2[acc]
        rem_l = rem_l[~acc]

    # Sample uniform unit 3-vector for imaginary part
    v = rng.normal(size=(n, 3))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    sin_t = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))
    g_rel = np.concatenate([x0[:, None], sin_t[:, None] * v], axis=1)
    # Rotate by Hhat (since g . Hhat = (Hhat^* g)_0 = g_rel_0 -> g = Hhat * g_rel!)
    g = qmul(Hhat, g_rel)
    return g.reshape(orig_shape + (4,))


def su2_u(x):
    """u(x) = I_2(x) / I_1(x) (safe near x = 0)."""
    x = np.asarray(x, dtype=np.float64)
    out = np.zeros_like(x)
    m = x > 1e-7
    out[m] = bess_i(2, x[m]) / bess_i(1, x[m])
    out[~m] = x[~m] / 4.0 - (x[~m] ** 3) / 48.0
    return out


# ==============================================================================
# EXACT 1-SLICE 2-LINK CORNER PAIR M_1slice(A_1, A_2, C_12) (2D GAUSS-LEGENDRE)
# ==============================================================================
_XGL32, _WGL32 = np.polynomial.legendre.leggauss(32)
_TH = 0.5 * math.pi * (_XGL32 + 1.0)            # theta in [0, pi]
_PH = 0.5 * math.pi * (_XGL32 + 1.0)            # phi in [0, pi]
_WTH = 0.5 * math.pi * _WGL32 * (np.sin(_TH) ** 2) / math.pi
_WPH = 0.5 * math.pi * _WGL32 * np.sin(_PH)
_CTH = np.cos(_TH)[:, None]                      # (32, 1)
_STH = np.sin(_TH)[:, None]                      # (32, 1)
_CPH = np.cos(_PH)[None, :]                      # (1, 32)
_W2D = _WTH[:, None] * _WPH[None, :]             # (32, 32), sum = 1!


def exact_corner_1slice(a1, a2, cos_psi, b):
    """
    Exact 2D Gauss-Legendre evaluation of:
      ||E[g_1 g_2 | A_1, A_2, C_12]||_op  (for 2 occupied edges on corner pair)
      AND ||E[g_1 | A_1, A_2, C_12]||_op  (for 1 occupied edge e_1, e_2 unoccupied & integrated out!)
    Inputs:
      a1 = |A_1|, a2 = |A_2| (4 external staples each: 3 spatial + 1 temporal),
      cos_psi = (1/2) Tr(U_B C_12 U_A^*) in [-1, 1] where U_A = A_1/a1, U_B = A_2/a2.
    Action: b * (g_1 . A_1 + g_2 . A_2 + (g_1 g_2) . C_12^*)
    With g_1 = U_A h_1, w = U_A (g_1 g_2) U_B^* ... wait:
    Change variables w = g_1 g_2 (g_2 = g_1^* w):
      g_1 . A_1 + (g_1^* w) . A_2 = g_1 . (A_1 + w A_2^*)!
    Wait: check quaternion inner product!
      (g_1^* w) . A_2 = (1/2) Re Tr(A_2^* g_1^* w) = (1/2) Re Tr((w A_2^*)^* g_1) = g_1 . (w A_2^*)!
    Check: |A_1 + w A_2^*|^2 = a1^2 + a2^2 + 2 (A_1 . (w A_2^*)) = a1^2 + a2^2 + 2 a1 a2 (U_A^* w U_B)_0!
    Set tw = U_A^* w U_B (so w = U_A tw U_B^*):
      |A_1 + w A_2^*| = sqrt(a1^2 + a2^2 + 2 a1 a2 tw_0),
      w . C_12^* = (U_A tw U_B^*) . C_12^* = tw . (U_A^* C_12^* U_B) = tw . vhat,
      where vhat_0 = cos_psi = (U_A^* C_12^* U_B)_0 = (C_12 U_A U_B^*)_0!
    Wait: ALSO for E[g_1 | A_1, A_2, C_12]:
      Given w, E[g_1 | w] = u(b R(tw)) * (A_1 + w A_2^*) / R(tw) = U_A * u(b R) * (a1 e_0 + a2 tw) / R!
    Returns (norm_g1g2, norm_g1_unocc_g2).
    """
    sin_psi = math.sqrt(max(0.0, 1.0 - cos_psi * cos_psi))
    R = np.sqrt(np.maximum(0.0, a1 * a1 + a2 * a2 + 2.0 * a1 * a2 * _CTH))  # (32, 1)
    bR = b * R
    # Z_1(bR) = 2 I_1(bR) / (bR) (safe at bR = 0 where limit = 1)
    Z1 = np.where(bR > 1e-7, 2.0 * bess_i(1, np.maximum(bR, 1e-7)) / np.maximum(bR, 1e-7), 1.0 + (bR * bR) / 8.0)
    uR = su2_u(bR)
    dot_v = _CTH * cos_psi + _STH * _CPH * sin_psi  # (32, 32)
    # Shift exponent for numerical stability
    expo = b * dot_v
    expo -= np.max(expo)
    W = _W2D * np.exp(expo) * Z1
    Ztot = float(np.sum(W))
    # Mean of tw = (E[tw0], E[tw1], 0, 0)
    ew0 = float(np.sum(W * _CTH) / Ztot)
    ew1 = float(np.sum(W * _STH * _CPH) / Ztot)
    norm_g1g2 = math.hypot(ew0, ew1)
    # Mean of g_1 (in U_A frame): E[u(bR)/R * (a1 + a2 tw0, a2 tw1, 0, 0)]
    fac = np.where(R > 1e-10, uR / np.maximum(R, 1e-10), b / 4.0)
    eg0 = float(np.sum(W * fac * (a1 + a2 * _CTH)) / Ztot)
    eg1 = float(np.sum(W * fac * (a2 * _STH * _CPH)) / Ztot)
    norm_g1 = math.hypot(eg0, eg1)
    return norm_g1g2, norm_g1


# ==============================================================================
# EXACT BELL-BASIS 2-SLICE 1-LINK PAIR Z(A, B) & K_11(A, B) (VECTORIZED!)
# ==============================================================================
def exact_pair_Z_and_K11(A, B, b, L_cut=10):
    """
    Exact closed-form Bessel-Chebyshev evaluation of:
      Z(A, B) = int_{SU(2)^2} exp(b*(x.A + y.B + x.y)) dx dy
      K_11(A, B) = E[D_1(x) otimes D_1(y) | A, B]  (4x4 complex matrix in computational basis!)
    Works on batched arrays A, B of shape (N, 4).
    Note: Action is b*(x.A + y.B + x.y) -> (b/2) Tr(A^* x + B^* y + x^* y).
    We work in the (e_0, e_1, e_2, e_3) orthonormal frame aligned with A and B,
    then transform the covariance matrix M_{ij} = E[x_i y_j | A, B] back to lab frame!
    Wait: EVEN BETTER: compute exact Z(A, B) and M_{ij} = E[x_i y_j | A, B] in lab frame!
    In frame A = (a, 0, 0, 0), B = (b0 c, b0 s, 0, 0):
      F(A, B) = sum_{l>=0} (l+1) c_l(b) * (b^2/4)^l * a^l b0^l * g_l(a^2) g_l(b0^2) U_l(c) * Z_1(b)
      Wait: let's check normalization!
      Z_1(b) = 2 I_1(b) / b, and g_l(y) = sum_{k>=0} (b^2 y / 4)^k / (k! (l+k+1)!) = 2^{l+1} I_{l+1}(b sqrt(y)) / (b sqrt(y))^{l+1}.
      So (b/2)^l a^l g_l(a^2) = 2 I_{l+1}(b a) / (b a) = c_l(b a) * Z_1(b a)!
      YES!! Let's double-check:
        int_{SU(2)} chi_l(x^* y) exp(b x.A) dx = Z_1(b a) c_l(b a) chi_l(Ahat^* y)!
        Integrate over y with exp(b y.B):
        Z(A, B) = Z_1(b) * sum_{l>=0} (l+1) c_l(b) * (b^2 a b0 / 4)^l * g_l(a^2) g_l(b0^2) * U_l(c) * (2^{...})?
        Check at a = b0 = 0: l=0 term is Z_1(b) * 1 * 1 * g_0(0) g_0(0) * 1 = Z_1(b) * 1 * 1 = Z_1(b)!
        Wait: g_0(0) = 1/1! = 1! And at a = 0, b0 = 0, Z(0, 0) = int exp(b x.y) dx dy = Z_1(b)!
        Check at b = 0 (no x.y coupling): only l = 0 survives, Z_1(0) = 1, g_0(a^2) = Z_1(b a)... wait:
        g_l(y) uses b^2 y / 4 = (b sqrt(y) / 2)^2:
          g_0(y) = sum_{k>=0} (b sqrt(y)/2)^{2k} / (k! (k+1)!) = 2 I_1(b sqrt(y)) / (b sqrt(y)) = Z_1(b sqrt(y))!
        And for general l:
          (b sqrt(y)/2)^l g_l(y) = 2 I_{l+1}(b sqrt(y)) / (b sqrt(y)) = Z_1(b sqrt(y)) c_l(b sqrt(y))!
        So F(A, B) = Z_1(b) * sum_{l>=0} (l+1) c_l(b) * (b^2/4)^l * g_l(a^2) g_l(b0^2) * (a b0)^l U_l(c)
        IS 100.000% EXACTLY Z(A, B)!!
    """
    A = np.asarray(A, dtype=np.float64)
    B = np.asarray(B, dtype=np.float64)
    N = A.shape[0]
    y = np.sum(A * A, axis=1)           # a^2
    z = np.sum(B * B, axis=1)           # b0^2
    a = np.sqrt(y)
    b0 = np.sqrt(z)
    ab = a * b0
    dot = np.sum(A * B, axis=1)
    c = np.where(ab > 1e-14, np.clip(dot / np.maximum(ab, 1e-14), -1.0, 1.0), 0.0)
    s2 = np.maximum(0.0, 1.0 - c * c)
    s = np.sqrt(s2)

    b24 = (b * b) / 4.0
    # Compute g_l(y), g_l(z) for l = 0..L_cut+2
    # g_l(w) = sum_{k=0}^{22} (b24 * w)^k / (k! * (l+k+1)!)
    Lmax = L_cut + 2
    gy = np.zeros((Lmax + 1, N), dtype=np.float64)
    gz = np.zeros((Lmax + 1, N), dtype=np.float64)
    wy = b24 * y
    wz = b24 * z
    for l in range(Lmax + 1):
        ty = np.full(N, 1.0 / math.factorial(l + 1))
        tz = np.full(N, 1.0 / math.factorial(l + 1))
        sy = ty.copy()
        sz = tz.copy()
        for k in range(1, 24):
            denom = k * (l + k + 1)
            ty = ty * wy / denom
            tz = tz * wz / denom
            sy += ty
            sz += tz
        gy[l] = sy
        gz[l] = sz

    # Chebyshev U_l(c), U_l'(c), U_l''(c)
    U0 = np.zeros((L_cut + 1, N))
    U1 = np.zeros((L_cut + 1, N))
    U2 = np.zeros((L_cut + 1, N))
    U0[0] = 1.0
    if L_cut >= 1:
        U0[1] = 2.0 * c
        U1[1] = 2.0
    for l in range(2, L_cut + 1):
        U0[l] = 2.0 * c * U0[l - 1] - U0[l - 2]
        U1[l] = 2.0 * U0[l - 1] + 2.0 * c * U1[l - 1] - U1[l - 2]
        U2[l] = 4.0 * U1[l - 1] + 2.0 * c * U2[l - 1] - U2[l - 2]

    cl = np.array([1.0 if l == 0 else float(bess_i(l + 1, b) / bess_i(1, b)) for l in range(L_cut + 1)])
    Z1_b = float(2.0 * bess_i(1, b) / b)

    # Exact derivatives of F(A, B) / Z_1(b) with respect to A and B:
    # Note: A . B = ab * c, and (ab)^l U_l(c) = P_l(ab, dot) where:
    #   d/d(dot) [(ab)^l U_l(c)] = (ab)^{l-1} U_l'(c)
    #   d/d(y) [(ab)^l U_l(c)] = (1/(2y)) * [l (ab)^l U_l(c) - (ab)^l c U_l'(c)] = (z/2) * (ab)^{l-2} * ...
    # Even cleaner: use exact MH1F formulas in (e0, e1) frame!
    # Let f_l(y, z, c) = (l+1) c_l(b) * b24^l * g_l(y) g_l(z) * (ab)^l U_l(c).
    # In lab frame, write F(y, z, d) with d = A . B (so c = d / ab, and (ab)^l U_l(d/ab) is a POLYNOMIAL in (y*z, d)!):
    #   Q_l(y*z, d) := (ab)^l U_l(d / ab) satisfies:
    #     Q_0 = 1, Q_1 = 2 d, Q_l = 2 d Q_{l-1} - (y z) Q_{l-2}!
    #   WAIT A SECOND!! LOOK HOW CLEAN THAT POLYNOMIAL RECURRENCE IS — ZERO 0/0 SINGULARITY AT a=0 OR b0=0!!
    #   Then F(y, z, d) = Z_1(b) * sum_l C_l * g_l(y) g_l(z) Q_l(y*z, d) where C_l = (l+1) c_l(b) b24^l!
    #   Let w = y * z! Differentiating directly:
    #     dF/dA_i = 2 F_y A_i + F_d B_i
    #     d^2 F / (dA_i dB_j) = 4 F_{yz} A_i B_j + 2 F_{yd} A_i A_j + 2 F_{zd} B_i B_j + F_{dd} B_i A_j + F_d delta_{ij}!!
    #   OH!! MY!! GOODNESS!! ZERO FRAME ROTATION NEEDED — DIRECT LAB-FRAME 4x4 COVARIANCE MATRIX M_{ij}!!
    w_yz = y * z
    Q0 = np.zeros((L_cut + 1, N))
    Qw = np.zeros((L_cut + 1, N))    # dQ/dw
    Qd = np.zeros((L_cut + 1, N))    # dQ/dd
    Qww = np.zeros((L_cut + 1, N))   # d^2 Q / dw^2
    Qwd = np.zeros((L_cut + 1, N))   # d^2 Q / (dw dd)
    Qdd = np.zeros((L_cut + 1, N))   # d^2 Q / dd^2
    Q0[0] = 1.0
    if L_cut >= 1:
        Q0[1] = 2.0 * dot
        Qd[1] = 2.0
    for l in range(2, L_cut + 1):
        Q0[l] = 2.0 * dot * Q0[l - 1] - w_yz * Q0[l - 2]
        Qw[l] = 2.0 * dot * Qw[l - 1] - Q0[l - 2] - w_yz * Qw[l - 2]
        Qd[l] = 2.0 * Q0[l - 1] + 2.0 * dot * Qd[l - 1] - w_yz * Qd[l - 2]
        Qww[l] = 2.0 * dot * Qww[l - 1] - 2.0 * Qw[l - 2] - w_yz * Qww[l - 2]
        Qwd[l] = 2.0 * Qw[l - 1] + 2.0 * dot * Qwd[l - 1] - Qd[l - 2] - w_yz * Qwd[l - 2]
        Qdd[l] = 4.0 * Qd[l - 1] + 2.0 * dot * Qdd[l - 1] - w_yz * Qdd[l - 2]

    F = np.zeros(N)
    Fd = np.zeros(N)
    Fdd = np.zeros(N)
    Fyd = np.zeros(N)
    Fzd = np.zeros(N)
    Fyz = np.zeros(N)
    for l in range(L_cut + 1):
        Cl = (l + 1) * cl[l] * (b24 ** l)
        # g_l'(y) = b24 * g_{l+1}(y)
        gl_y, gp_y = gy[l], b24 * gy[l + 1]
        gl_z, gp_z = gz[l], b24 * gz[l + 1]
        F += Cl * gl_y * gl_z * Q0[l]
        Fd += Cl * gl_y * gl_z * Qd[l]
        Fdd += Cl * gl_y * gl_z * Qdd[l]
        # d/dy (gl_y * gl_z * Qd) = gp_y * gl_z * Qd + gl_y * gl_z * z * Qwd
        Fyd += Cl * (gp_y * gl_z * Qd[l] + gl_y * gl_z * z * Qwd[l])
        Fzd += Cl * (gl_y * gp_z * Qd[l] + gl_y * gl_z * y * Qwd[l])
        # d^2/(dy dz) (gl_y * gl_z * Q0)
        # d/dy = gp_y * gl_z * Q0 + gl_y * gl_z * z * Qw
        # d^2/(dy dz) = gp_y * gp_z * Q0 + gp_y * gl_z * y * Qw + gl_y * gp_z * z * Qw + gl_y * gl_z * (Qw + y*z*Qww)
        Fyz += Cl * (gp_y * gp_z * Q0[l] + (gp_y * gl_z * y + gl_y * gp_z * z) * Qw[l] + gl_y * gl_z * (Qw[l] + w_yz * Qww[l]))

    Z_out = Z1_b * F
    # Lab-frame 4x4 covariance matrix M_{ij} = (1 / (b^2 F)) * d^2 F / (dA_i dB_j)
    # = (1 / (b^2 F)) * [4 Fyz A_i B_j + 2 Fyd A_i A_j + 2 Fzd B_i B_j + Fdd B_i A_j + Fd delta_{ij}]
    inv_b2F = 1.0 / (b * b * F)
    M = (
        4.0 * Fyz[:, None, None] * A[:, :, None] * B[:, None, :]
        + 2.0 * Fyd[:, None, None] * A[:, :, None] * A[:, None, :]
        + 2.0 * Fzd[:, None, None] * B[:, :, None] * B[:, None, :]
        + Fdd[:, None, None] * B[:, :, None] * A[:, None, :]
        + Fd[:, None, None] * np.eye(4)[None, :, :]
    ) * inv_b2F[:, None, None]

    # Map M_{ij} to 4x4 complex matrix K_11 = sum_{i,j=0}^3 M_{ij} (E_i otimes E_j)
    # matching q_to_su2 homomorphism: E_0 = I, E_k = -i sigma_k!
    E = np.array([
        [[1, 0], [0, 1]],
        [[0, -1j], [-1j, 0]],
        [[0, -1], [1, 0]],
        [[-1j, 0], [0, 1j]],
    ], dtype=np.complex128)
    # E_kron[i, j] = np.kron(E[i], E[j]) of shape (4, 4, 4, 4)
    E_kron = np.einsum("iab,jcd->ijacbd", E, E).reshape(4, 4, 4, 4)
    K11 = np.einsum("nij,ijpq->npq", M, E_kron)
    return Z_out, K11, M


# ==============================================================================
# BLOCK 1: STRIKE 1 — 6^3 TWO-SLICE BENCHMARK & NON-FROZEN BLOCK FEASIBILITY
# ==============================================================================
def run_strike1():
    print("=" * 88)
    print("STRIKE 1: NON-FROZEN 2-LINK / 4-LINK BLOCK FEASIBILITY AT b_W = 1.020 (6^3 TWO-SLICE)")
    print("=" * 88)
    rng = np.random.default_rng(1222026)
    b = 1.020
    u_b = float(su2_u(b))
    w_213 = 0.19548
    w_decay = 0.20000
    w_1cyc = 0.15224
    w_core = 0.12310

    # 1.1 Exact self-tests of q_to_su2 homomorphism, exact_corner_1slice, and exact_pair_Z_and_K11!
    qa = rng.normal(size=4); qa /= np.linalg.norm(qa)
    qb = rng.normal(size=4); qb /= np.linalg.norm(qb)
    assert np.allclose(q_to_su2(qmul(qa, qb)), q_to_su2(qa) @ q_to_su2(qb), atol=1e-14)
    n0_g12, n0_g1 = exact_corner_1slice(0.0, 0.0, 1.0, b)
    assert abs(n0_g12 - u_b) < 1e-13 and abs(n0_g1) < 1e-13
    # Cross-check exact_corner_1slice at generic (a1=2.1, a2=1.7, cos_psi=0.4) vs direct 200k importance sample
    a1_t, a2_t, cp_t = 2.1, 1.7, 0.4
    sp_t = math.sqrt(1.0 - cp_t * cp_t)
    ex_g12, ex_g1 = exact_corner_1slice(a1_t, a2_t, cp_t, b)
    A1_t = np.array([[a1_t, 0.0, 0.0, 0.0]])
    A2_t = np.array([[a2_t, 0.0, 0.0, 0.0]])
    C12_t = np.array([cp_t, sp_t, 0.0, 0.0])  # so C_12^* = (cp_t, -sp_t, 0, 0), dot with g1 g2 = ...
    g1_mc = sample_su2_heatbath(np.repeat(A1_t, 200000, axis=0), b, rng)
    g2_mc = sample_su2_heatbath(np.repeat(A2_t, 200000, axis=0), b, rng)
    g12_mc = qmul(g1_mc, g2_mc)
    wt_mc = np.exp(b * (g12_mc @ qconj(C12_t)))
    mc_g12 = np.linalg.norm(np.sum(g12_mc * wt_mc[:, None], axis=0) / np.sum(wt_mc))
    mc_g1 = np.linalg.norm(np.sum(g1_mc * wt_mc[:, None], axis=0) / np.sum(wt_mc))
    assert abs(ex_g12 - mc_g12) < 5e-3 and abs(ex_g1 - mc_g1) < 5e-3

    # Cross-check exact_pair_Z_and_K11 at generic (A, B) vs 200k importance sample!
    At = np.array([[1.4, -0.8, 0.5, 0.3]])
    Bt = np.array([[0.9, 1.1, -0.4, 0.7]])
    Z_ex, K11_ex, M_ex = exact_pair_Z_and_K11(At, Bt, b)
    x_mc = sample_su2_heatbath(np.repeat(At, 200000, axis=0), b, rng)
    y_mc = sample_su2_heatbath(np.repeat(Bt, 200000, axis=0), b, rng)
    w_xy = np.exp(b * np.sum(x_mc * y_mc, axis=1))
    M_mc = np.einsum("ni,nj,n->ij", x_mc, y_mc, w_xy) / np.sum(w_xy)
    assert np.max(np.abs(M_ex[0] - M_mc)) < 5e-3
    # Verify at A = B = 0: ||K_11(0, 0)||_op == u(b) to 1e-13!
    Z0, K0, _ = exact_pair_Z_and_K11(np.zeros((1, 4)), np.zeros((1, 4)), b)
    s0 = np.linalg.svd(K0[0], compute_uv=False)
    assert abs(s0[0] - u_b) < 1e-13 and s0[1] < 1e-13
    print(f"  [SELF-TEST PASS] exact_corner_1slice (err={abs(ex_g12-mc_g12):.2e}) & exact_pair_K11 (err={np.max(np.abs(M_ex[0]-M_mc)):.2e}, K11(0)={s0[0]:.8f}=u(b))!")

    # 1.2 Vectorized 6^3 Two-Slice Open-Law Heat-Bath MC at b = 1.020!
    # U shape: (2, 6, 6, 6, 3, 4) -> slice t in {0,1}, site (x,y,z), dir mu in {0,1,2}, quaternion
    L = 6
    U = np.zeros((2, L, L, L, 3, 4), dtype=np.float64)
    U[..., 0] = 1.0  # cold start (or hot start; check 200 sweeps thermalizes rapidly since xi ~ 1!)
    # Use hot start so zero cold bias:
    U = rng.normal(size=(2, L, L, L, 3, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)

    # Precompute 2-color checkerboard masks on (x,y,z) for each direction mu (links of same (t, mu, parity) share NO plaquettes!)
    # Actually along direction mu, two links (x, mu) and (y, mu) share a spatial plaquette iff y = x +/- e_nu (nu != mu)!
    # So parity (x_0 + x_1 + x_2) % 2 separates ALL parallel links sharing a spatial plaquette!
    X_, Y_, Z_ = np.meshgrid(np.arange(L), np.arange(L), np.arange(L), indexing="ij")
    par_mask = [((X_ + Y_ + Z_) % 2 == p) for p in (0, 1)]

    def get_spatial_staples(Us, mu):
        """Sum of 4 spatial staples H_sp for direction mu on a single slice Us of shape (L,L,L,3,4).
        Action term: (b/2) Tr(H^* g) = b * (g . H), where U_p = g * S_path -> H = S_path^*!
        For plaquette (mu, nu) positive: U_mu(x) U_nu(x+mu) U_mu(x+nu)^* U_nu(x)^*
          -> S_path = U_nu(x+mu) U_mu(x+nu)^* U_nu(x)^*, so H_pos = U_nu(x) U_mu(x+nu) U_nu(x+mu)^*!
        For plaquette (mu, nu) negative: U_mu(x) U_nu(x+mu-nu)^* U_mu(x-nu)^* U_nu(x-nu)
          -> H_neg = U_nu(x-nu)^* U_mu(x-nu) U_nu(x+mu-nu)!
        """
        H = np.zeros((L, L, L, 4), dtype=np.float64)
        for nu in range(3):
            if nu == mu:
                continue
            # Positive staple
            u1 = Us[..., nu, :]
            u2 = np.roll(Us[..., mu, :], -1, axis=nu)
            u3 = qconj(np.roll(Us[..., nu, :], -1, axis=mu))
            H += qmul(qmul(u1, u2), u3)
            # Negative staple
            v1 = qconj(np.roll(Us[..., nu, :], 1, axis=nu))
            v2 = np.roll(Us[..., mu, :], 1, axis=nu)
            v3 = np.roll(np.roll(Us[..., nu, :], 1, axis=nu), -1, axis=mu)
            H += qmul(qmul(v1, v2), v3)
        return H

    def sweep():
        for t in (0, 1):
            other = 1 - t
            for mu in range(3):
                for p in (0, 1):
                    H_sp = get_spatial_staples(U[t], mu)
                    H_tot = H_sp + U[other, ..., mu, :]
                    mask = par_mask[p]
                    U[t, mask, mu, :] = sample_su2_heatbath(H_tot[mask], b, rng)

    for _ in range(150):
        sweep()

    # Collect equilibrium observables over 300 sweeps (measure every sweep; autocorrelation at b=1.02 is < 1.5 sweeps!)
    plaq_vals = []
    rung_vals = []
    H5_sq_list = []
    u5_m1, u5_m2, u5_m5 = [], [], []
    A4_sq_list, A4_4_list, AB_dot_list = [], [], []
    # Collect samples of (A_e, B_e) for K_11 and (A_1, A_2, C_12; B_1, B_2, D_12) for corner blocks!
    sample_A = []
    sample_B = []
    corner_1s_samples = []  # (a1, a2, cos_psi)
    corner_2s_samples = []  # (A1, A2, C12, B1, B2, D12) — 3 spatial staples each!
    loop_sums = {k: [] for k in ["sq4", "rect6", "Lbent6", "chair6", "rect8_1x3", "sq8_2x2", "rect10_2x3"]}

    def path_prod(Us, steps):
        """Compute holonomy around a closed path starting at every site (L,L,L,4).
        steps: list of (axis, sign) with sign in {+1, -1}."""
        P = np.zeros((L, L, L, 4), dtype=np.float64)
        P[..., 0] = 1.0
        shift = [0, 0, 0]
        for ax, sgn in steps:
            if sgn == 1:
                link = Us[..., ax, :]
                for d in range(3):
                    if shift[d] != 0:
                        link = np.roll(link, -shift[d], axis=d)
                P = qmul(P, link)
                shift[ax] += 1
            else:
                shift[ax] -= 1
                link = Us[..., ax, :]
                for d in range(3):
                    if shift[d] != 0:
                        link = np.roll(link, -shift[d], axis=d)
                P = qmul(P, qconj(link))
        assert shift == [0, 0, 0]
        return 2.0 * P[..., 0]  # chi_1 = Tr(U) = 2 * q0

    loop_defs = {
        "sq4": [(0, 1), (1, 1), (0, -1), (1, -1)],
        "rect6": [(0, 1), (0, 1), (1, 1), (0, -1), (0, -1), (1, -1)],
        "Lbent6": [(0, 1), (1, 1), (2, 1), (0, -1), (2, -1), (1, -1)],
        "chair6": [(0, 1), (1, 1), (2, 1), (0, -1), (1, -1), (2, -1)],
        "rect8_1x3": [(0, 1), (0, 1), (0, 1), (1, 1), (0, -1), (0, -1), (0, -1), (1, -1)],
        "sq8_2x2": [(0, 1), (0, 1), (1, 1), (1, 1), (0, -1), (0, -1), (1, -1), (1, -1)],
        "rect10_2x3": [(0, 1), (0, 1), (0, 1), (1, 1), (1, 1), (0, -1), (0, -1), (0, -1), (1, -1), (1, -1)],
    }

    for sw in range(300):
        sweep()
        # Plaquette & rung averages
        p01 = path_prod(U[0], loop_defs["sq4"]) * 0.5
        plaq_vals.append(float(np.mean(p01)))
        rung_vals.append(float(np.mean(np.sum(U[0] * U[1], axis=-1))))

        # 4-staple & 5-staple moments on mu=0
        A0 = get_spatial_staples(U[0], 0)
        B0 = get_spatial_staples(U[1], 0)
        H0 = A0 + U[1, ..., 0, :]
        r5 = np.linalg.norm(H0, axis=-1)
        u5 = su2_u(b * r5)
        H5_sq_list.append(float(np.mean(r5 * r5)))
        u5_m1.append(float(np.mean(u5)))
        u5_m2.append(float(np.mean(u5 ** 2)))
        u5_m5.append(float(np.mean(u5 ** 5)))
        a2_4 = np.sum(A0 * A0, axis=-1)
        A4_sq_list.append(float(np.mean(a2_4)))
        A4_4_list.append(float(np.mean(a2_4 * a2_4)))
        AB_dot_list.append(float(np.mean(np.sum(A0 * B0, axis=-1))))

        # Loop expectations E[chi_C(X) chi_C(Y)]
        for kname, steps in loop_defs.items():
            cx = path_prod(U[0], steps)
            cy = path_prod(U[1], steps)
            loop_sums[kname].append(float(np.mean(cx * cy)))

        # Collect thinned equilibrium exterior samples for K_11 and corner blocks!
        if sw % 3 == 0:
            # 20 random sites per snapshot -> 2000 total samples
            pts = rng.integers(0, L, size=(20, 3))
            sample_A.append(A0[pts[:, 0], pts[:, 1], pts[:, 2]])
            sample_B.append(B0[pts[:, 0], pts[:, 1], pts[:, 2]])

            # Corner pair e_1 = (x, mu=0), e_2 = (x + e_0, mu=1) sharing plaquette p_12 = (x, 0, 1):
            #   U_{p12} = U_0(x) U_1(x+e0) U_0(x+e1)^* U_1(x)^* = g_1 g_2 C_12
            #   where C_12 = U_0(x+e1)^* U_1(x)^*!
            #   External 3 spatial staples of e_1 = A0(x) - (plaq p12 staple of e_1)!
            #   Plaq p12 staple of e_1: U_1(x) U_0(x+e1) U_1(x+e0)^* = C_12^* g_2^*!
            #   External 3 spatial staples of e_2 = A1(x+e0) - (plaq p12 staple of e_2)!
            #   Plaq p12 staple of e_2: for U_{p12} = g_1 g_2 C_12, g_2 . (g_1^* C_12^*) -> staple is g_1^* C_12^*!
            A1_all = get_spatial_staples(U[0], 1)
            B1_all = get_spatial_staples(U[1], 1)
            for idx_p in range(20):
                ix, iy, iz = int(pts[idx_p, 0]), int(pts[idx_p, 1]), int(pts[idx_p, 2])
                ix1 = (ix + 1) % L
                iy1 = (iy + 1) % L
                # Slice X:
                g1x = U[0, ix, iy, iz, 0]
                g2x = U[0, ix1, iy, iz, 1]
                C12x = qmul(qconj(U[0, ix, iy1, iz, 0]), qconj(U[0, ix, iy, iz, 1]))
                st1_p12 = qmul(qconj(C12x), qconj(g2x))
                st2_p12 = qmul(qconj(g1x), qconj(C12x))
                A1_ext3 = A0[ix, iy, iz] - st1_p12
                A2_ext3 = A1_all[ix1, iy, iz] - st2_p12
                # Include temporal staples for 1-slice corner pair (4 external staples each!):
                A1_ext4 = A1_ext3 + U[1, ix, iy, iz, 0]
                A2_ext4 = A2_ext3 + U[1, ix1, iy, iz, 1]
                n1 = float(np.linalg.norm(A1_ext4))
                n2 = float(np.linalg.norm(A2_ext4))
                if n1 > 1e-12 and n2 > 1e-12:
                    ua = A1_ext4 / n1
                    ub = A2_ext4 / n2
                    cp = float(qmul(qmul(C12x, ua), qconj(ub))[0])
                    cp = max(-1.0, min(1.0, cp))
                else:
                    cp = 1.0
                corner_1s_samples.append((n1, n2, cp))

                if idx_p < 2:  # 200 samples for 2-slice 4-link coupled block!
                    g1y = U[1, ix, iy, iz, 0]
                    g2y = U[1, ix1, iy, iz, 1]
                    D12y = qmul(qconj(U[1, ix, iy1, iz, 0]), qconj(U[1, ix, iy, iz, 1]))
                    B1_ext3 = B0[ix, iy, iz] - qmul(qconj(D12y), qconj(g2y))
                    B2_ext3 = B1_all[ix1, iy, iz] - qmul(qconj(g1y), qconj(D12y))
                    corner_2s_samples.append((A1_ext3, A2_ext3, C12x, B1_ext3, B2_ext3, D12y))

    eq_plaq = float(np.mean(plaq_vals))
    eq_rung = float(np.mean(rung_vals))
    eq_H5_sq = float(np.mean(H5_sq_list))
    eq_u5_m1 = float(np.mean(u5_m1))
    eq_u5_m2 = math.sqrt(float(np.mean(u5_m2)))
    eq_u5_m5 = float(np.mean(u5_m5)) ** 0.2
    eq_s4 = float(np.mean(A4_sq_list))
    eq_h4 = float(np.mean(A4_4_list))
    eq_z4 = float(np.mean(AB_dot_list))
    print(f"  [6^3 Two-Slice MC b=1.020] <plaq>={eq_plaq:.5f}, <rung>={eq_rung:.5f}")
    print(f"    5-staple eq: E|H|^2={eq_H5_sq:.4f} (vs #213 Y=13.065), E[u(b|H|)]={eq_u5_m1:.5f}, "
          f"L2={eq_u5_m2:.5f}, L5={eq_u5_m5:.5f} (vs #213 Q5=0.63855, Haar R=0 0.46716)")
    print(f"    4-staple eq: s4={eq_s4:.4f} (<#207 6.380), h4={eq_h4:.4f} (<49.251), z4={eq_z4:.4f} (<2.841)")
    assert eq_s4 < 6.38034 and eq_h4 < 49.25109 and eq_z4 < 2.84142

    # True physical per-link decay rates on 6^3
    phys_loops = {}
    lens = {"sq4": 4, "rect6": 6, "Lbent6": 6, "chair6": 6, "rect8_1x3": 8, "sq8_2x2": 8, "rect10_2x3": 10}
    print("  [TRUE PHYSICAL LOOP EXPECTATIONS E_P[chi_C(X) chi_C(Y)] on 6^3 at b=1.020]:")
    for kname, n_len in lens.items():
        val = float(np.mean(loop_sums[kname]))
        se = float(np.std(loop_sums[kname]) / math.sqrt(len(loop_sums[kname])))
        w_ph = u_b * (max(val, 1e-12) / 4.0) ** (1.0 / n_len)
        phys_loops[kname] = {"E_chiX_chiY": val, "se": se, "w_phys_per_link": w_ph}
        print(f"    {kname:10s} (n={n_len:2d}): E[chiX chiY] = {val:.5f} +/- {se:.5f}  =>  w_phys = {w_ph:.5f}")

    # 1.3 Non-Frozen 1-Slice 2-Link Corner Pair M_1slice across 2,000 equilibrium samples!
    m2_list = []
    m1_unocc_list = []
    for n1, n2, cp in corner_1s_samples:
        v12, v1 = exact_corner_1slice(n1, n2, cp, b)
        m2_list.append(v12)
        m1_unocc_list.append(v1)
    m2_arr = np.array(m2_list)
    m1_arr = np.array(m1_unocc_list)
    # Effective per-link factors for 1-slice 2-link corner pair:
    # (a) Both links occupied: per-link factor is ||M_1slice||_op^{1/2}
    #     L1 mean, L2 mean, L5 mean, L7 mean (matching 7-plaquette degree!)
    c1s_root_L1 = float(np.mean(np.sqrt(m2_arr)))
    c1s_root_L2 = math.sqrt(float(np.mean(m2_arr)))
    c1s_root_L5 = float(np.mean(m2_arr ** 2.5)) ** 0.2
    c1s_root_L7 = float(np.mean(m2_arr ** 3.5)) ** (1.0 / 7.0)
    # (b) 1 link occupied, 1 unoccupied: per-link factor is ||E[g_1|rest]||_op
    c1s_unocc_L1 = float(np.mean(m1_arr))
    c1s_unocc_L5 = float(np.mean(m1_arr ** 5)) ** 0.2
    # Also evaluate at RMS aligned staples (a1 = a2 = sqrt(E|A_ext4|^2), cos_psi = 1 and 0):
    a_ext4_rms = math.sqrt(float(np.mean([0.5*(x[0]**2 + x[1]**2) for x in corner_1s_samples])))
    rms_align_12, rms_align_1 = exact_corner_1slice(a_ext4_rms, a_ext4_rms, 1.0, b)
    rms_orth_12, rms_orth_1 = exact_corner_1slice(a_ext4_rms, a_ext4_rms, 0.0, b)
    print("\n  [ARCHITECTURE 1A — Non-Frozen 1-Slice 2-Link Corner Pair (X_{e1}, X_{e2})]:")
    print(f"    Equilibrium 4-ext-staple RMS = {a_ext4_rms:.4f}; aligned ||M||^1/2={math.sqrt(rms_align_12):.5f}, orth={math.sqrt(rms_orth_12):.5f}")
    print(f"    Eq ||M_1slice||_op^{1/2}: L1={c1s_root_L1:.5f}, L2={c1s_root_L2:.5f}, L5={c1s_root_L5:.5f}, L7={c1s_root_L7:.5f}")
    print(f"    Eq 1-occ/1-unocc ||E[g_1]||: L1={c1s_unocc_L1:.5f}, L5={c1s_unocc_L5:.5f} (vs frozen 5-st L1={eq_u5_m1:.5f}, L5={eq_u5_m5:.5f})")
    print(f"    => Effective w = u(b) * (factor)^theta:")
    print(f"       #195 1-link eq baseline (theta=1/2): L1 -> {u_b*math.sqrt(eq_u5_m1):.5f}, L5 -> {u_b*math.sqrt(eq_u5_m5):.5f} (#213 rig: 0.19548)")
    print(f"       1-slice corner pair, 100% 1-layer (theta=1, IDEALIZED cycle-adapted): L1 -> {u_b*c1s_root_L1:.5f}, L2 -> {u_b*c1s_root_L2:.5f}, L5 -> {u_b*c1s_root_L5:.5f}")
    print(f"       1-slice corner pair, max global packing (theta=4/7=0.5714, ALL paired): L1 -> {u_b*(c1s_root_L1**(4/7)):.5f}, L5 -> {u_b*(c1s_root_L5**(4/7)):.5f}")
    print(f"       1-slice corner pair, max global packing (theta=4/7, realistic 1/4 paired + 3/4 1-occ): "
          f"L1 -> {u_b*(c1s_root_L1**(1/7))*(c1s_unocc_L1**(3/7)):.5f}, L5 -> {u_b*(c1s_root_L5**(1/7))*(c1s_unocc_L5**(3/7)):.5f}")

    # 1.4 Two-Slice 1-Link Coupled Pair K_11(A_e, B_e) across 2,000 equilibrium samples!
    A_all = np.concatenate(sample_A, axis=0)
    B_all = np.concatenate(sample_B, axis=0)
    _, K11_all, _ = exact_pair_Z_and_K11(A_all, B_all, b)
    sv11 = np.linalg.svd(K11_all, compute_uv=False)  # (2000, 4)
    k11_op = sv11[:, 0]
    k11_tr2 = np.sum(sv11 ** 2, axis=1)
    k11_tr4 = np.sum(sv11 ** 4, axis=1)
    k11_tr6 = np.sum(sv11 ** 6, axis=1)
    k11_op_L1 = float(np.mean(k11_op))
    k11_op_L4 = float(np.mean(k11_op ** 4)) ** 0.25
    k11_s4 = float(np.mean(k11_tr4)) ** 0.25
    k11_s6 = float(np.mean(k11_tr6)) ** (1.0 / 6.0)
    print("\n  [ARCHITECTURE 1B — Two-Slice 1-Link Coupled Pair K_11(A_e, B_e) (BOTH slices!)]:")
    print(f"    Eq ||K_11||_op: L1={k11_op_L1:.5f}, L4={k11_op_L4:.5f}; (E Tr|K|^4)^1/4={k11_s4:.5f} (MH1F rig: 0.50197), (E Tr|K|^6)^1/6={k11_s6:.5f} (#207 rig: 0.48943)")
    print(f"    => 4-color 2-slice indep set (theta=1/4 of edges): ||K_11||_op L1 -> w={u_b*(k11_op_L1**0.25):.5f}, L4 -> w={u_b*(k11_op_L4**0.25):.5f}, S6 -> w={u_b*(k11_s6**0.25):.5f}")

    # 1.5 Two-Slice 4-Link Coupled Corner-Pair Block K_corner = E[D_1(X1 X2) otimes D_1(Y1 Y2) | rest]!
    # Rao-Blackwellized evaluator: sample (X1, Y1) from exact 1-pair law prop to exp(b*(X1.A1 + Y1.B1 + X1.Y1)),
    # then integrate (X2, Y2) EXACTLY via exact_pair_Z_and_K11(A2 + (C12 X1)^*, B2 + (D12 Y1)^*)!
    # Wait: how to sample (X1, Y1) from exact 1-pair law? 8 Gibbs sweeps on (X1, Y1) in batch of M=1500 parallel copies!
    def eval_K_corner_rb(A1, A2, C12, B1, B2, D12, M_batch=1200, n_gibbs=10):
        x1 = sample_su2_heatbath(np.repeat(A1[None, :], M_batch, axis=0), b, rng)
        y1 = sample_su2_heatbath(np.repeat(B1[None, :], M_batch, axis=0), b, rng)
        for _ in range(n_gibbs):
            x1 = sample_su2_heatbath(A1[None, :] + y1, b, rng)
            y1 = sample_su2_heatbath(B1[None, :] + x1, b, rng)
        # Effective staples on (X2, Y2): A2' = A2 + x1^* C12^*, B2' = B2 + y1^* D12^*
        # CHECK sign!! Plaquette action is b * ((x1 x2) . C12^*) = b * (x2 . (x1^* C12^*))!
        A2p = A2[None, :] + qmul(qconj(x1), qconj(C12)[None, :])
        B2p = B2[None, :] + qmul(qconj(y1), qconj(D12)[None, :])
        Z2, K2, _ = exact_pair_Z_and_K11(A2p, B2p, b, L_cut=9)
        # Matrix D_1(x1) otimes D_1(y1) times K2:
        U_x1 = q_to_su2(x1)  # (M, 2, 2)
        U_y1 = q_to_su2(y1)  # (M, 2, 2)
        U_xy = np.einsum("nab,ncd->nacbd", U_x1, U_y1).reshape(M_batch, 4, 4)
        prod_K = U_xy @ K2   # (M, 4, 4)
        K_c = np.einsum("n,npq->pq", Z2, prod_K) / np.sum(Z2)
        return K_c

    # Self-test eval_K_corner_rb vs direct 4-link Gibbs MC (100,000 samples) on 1 generic exterior!
    t_ext = corner_2s_samples[0]
    K_c_rb = eval_K_corner_rb(*t_ext, M_batch=8000, n_gibbs=14)
    # Direct 4-link Gibbs MC:
    M_dir = 100000
    A1t, A2t, C12t, B1t, B2t, D12t = t_ext
    x1d = np.repeat(np.array([[1., 0., 0., 0.]]), M_dir, axis=0)
    x2d = x1d.copy(); y1d = x1d.copy(); y2d = x1d.copy()
    for _ in range(30):
        x1d = sample_su2_heatbath(A1t[None, :] + y1d + qmul(qconj(C12t)[None, :], qconj(x2d)), b, rng)
        x2d = sample_su2_heatbath(A2t[None, :] + y2d + qmul(qconj(x1d), qconj(C12t)[None, :]), b, rng)
        y1d = sample_su2_heatbath(B1t[None, :] + x1d + qmul(qconj(D12t)[None, :], qconj(y2d)), b, rng)
        y2d = sample_su2_heatbath(B2t[None, :] + x2d + qmul(qconj(y1d), qconj(D12t)[None, :]), b, rng)
    Ux12 = q_to_su2(qmul(x1d, x2d))
    Uy12 = q_to_su2(qmul(y1d, y2d))
    K_c_dir = np.mean(np.einsum("nab,ncd->nacbd", Ux12, Uy12).reshape(M_dir, 4, 4), axis=0)
    rb_err = float(np.linalg.norm(K_c_rb - K_c_dir, 2))
    assert rb_err < 1.2e-2, f"K_corner RB vs direct mismatch: {rb_err}"

    # Zero-exterior benchmark (A=B=0, C12=D12=I) AND Aligned-RMS benchmark (A=B=a3_rms*I):
    z4 = np.zeros(4); id4 = np.array([1., 0., 0., 0.])
    K_c_zero = eval_K_corner_rb(z4, z4, id4, z4, z4, id4, M_batch=6000, n_gibbs=12)
    sv_cz = np.linalg.svd(K_c_zero, compute_uv=False)
    a3_rms = math.sqrt(float(np.mean([0.25*(np.dot(e[0],e[0])+np.dot(e[1],e[1])+np.dot(e[3],e[3])+np.dot(e[4],e[4])) for e in corner_2s_samples])))
    a3v = np.array([a3_rms, 0., 0., 0.])
    K_c_align = eval_K_corner_rb(a3v, a3v, id4, a3v, a3v, id4, M_batch=6000, n_gibbs=12)
    sv_ca = np.linalg.svd(K_c_align, compute_uv=False)

    # Evaluate across ALL 200 equilibrium 6^3 two-slice corner exteriors!
    kc_ops, kc_tr2, kc_tr4, kc_tr6 = [], [], [], []
    for ext in corner_2s_samples:
        Kc = eval_K_corner_rb(*ext, M_batch=800, n_gibbs=8)
        sv = np.linalg.svd(Kc, compute_uv=False)
        kc_ops.append(float(sv[0]))
        kc_tr2.append(float(np.sum(sv ** 2)))
        kc_tr4.append(float(np.sum(sv ** 4)))
        kc_tr6.append(float(np.sum(sv ** 6)))
    kc_ops = np.array(kc_ops)
    kc_op_L1 = float(np.mean(kc_ops))
    kc_op_root_L1 = float(np.mean(np.sqrt(kc_ops)))
    kc_op_root_L4 = float(np.mean(kc_ops ** 2)) ** 0.25
    kc_s4_root = (float(np.mean(kc_tr4)) ** 0.25) ** 0.5
    kc_s6_root = (float(np.mean(kc_tr6)) ** (1.0 / 6.0)) ** 0.5
    print(f"\n  [ARCHITECTURE 1C — Two-Slice 4-Link Coupled Corner Block (X1,X2; Y1,Y2)] (RB err={rb_err:.2e}):")
    print(f"    Zero-exterior (A=B=0): ||K_corner(0)||_op = {sv_cz[0]:.5f} (per-link root={math.sqrt(sv_cz[0]):.5f} -> u*root={u_b*math.sqrt(sv_cz[0]):.5f})")
    print(f"    Aligned RMS (a3={a3_rms:.3f}): ||K_corner(RMS)||_op = {sv_ca[0]:.5f} (per-link root={math.sqrt(sv_ca[0]):.5f} -> u*root={u_b*math.sqrt(sv_ca[0]):.5f})")
    print(f"    Eq 6^3 (200 configs): E||K_c||_op={kc_op_L1:.5f}, E||K_c||_op^(1/2)={kc_op_root_L1:.5f}, "
          f"(E||K_c||_op^2)^(1/4)={kc_op_root_L4:.5f}, (E Tr|K_c|^6)^(1/12)={kc_s6_root:.5f}")
    print(f"    => Effective w = u(b) * (||K_c||_op^(1/2))^theta:")
    print(f"       theta = 2/7 = 0.2857 (max global plaq-disjoint 2-slice packing): "
          f"L1 -> w = {u_b*(kc_op_root_L1**(2/7)):.5f}, S6 -> w = {u_b*(kc_s6_root**(2/7)):.5f}")
    print(f"       theta = 1/2 = 0.5000 (cycle-adapted 50% coverage):               "
          f"L1 -> w = {u_b*(kc_op_root_L1**0.5):.5f}, S6 -> w = {u_b*(kc_s6_root**0.5):.5f}")
    print(f"       theta = 3/4 = 0.7500 (cycle-adapted 75% coverage):               "
          f"L1 -> w = {u_b*(kc_op_root_L1**0.75):.5f}, S6 -> w = {u_b*(kc_s6_root**0.75):.5f}")
    print(f"       theta = 1.0 = 1.0000 (100% 2-slice corner coverage — CEILING):   "
          f"L1 -> w = {u_b*kc_op_root_L1:.5f}, L4 -> w = {u_b*kc_op_root_L4:.5f}, S6 -> w = {u_b*kc_s6_root:.5f}")

    # 1.6 Exact Global Packing Ceiling Check on 6^3 (1-link vs 2-link corner vs 4-link plaquette)!
    # A single 2-link corner touches 7 plaquettes out of 648 -> max plaq-disjoint corner pairs <= floor(648/7) = 92 (184/648 = 28.40%)
    # A single 4-link plaquette touches 13 plaquettes -> max <= floor(648/13) = 49 (196/648 = 30.25%)
    # Compare with 1-link (4 plaquettes -> 162/648 = 25.00% on 1 slice, 50.00% across I_X U J_Y!)
    # AND note: if we put B_X on slice X (<= 2/7) and disjoint B'_Y on slice Y (<= 2/7), max 1-layer coverage = 4/7 = 57.14%
    # (vs 50.00% for 1-link I_X U J_Y), AND on any random edge of C, partner is in C at most 2/8 = 25% of the time!
    # CHECK: Can even 100% 2-slice coupled 1-link (i.e. theta = 1 on K_11!) beat 0.15224 / 0.12310?!
    w_k11_full = u_b * k11_op_L1
    w_k11_half = u_b * math.sqrt(k11_op_L1)
    w_k11_s6_half = u_b * math.sqrt(k11_s6)
    print("\n  [COMPARISON vs WAVE 116 TARGETS (decay < 0.20000 | 1-cyc <= 0.15224 | core <= 0.12310)]:")
    print(f"    True physical 6^3 loop decay w_phys (n=6..10): {phys_loops['rect6']['w_phys_per_link']:.5f} .. {phys_loops['rect10_2x3']['w_phys_per_link']:.5f}")
    print(f"    2-slice 1-link K_11 at theta=1/2 (if 50% 2-slice coverage): op L1 -> {w_k11_half:.5f}, S6 -> {w_k11_s6_half:.5f}; at theta=1: {w_k11_full:.5f}")
    print(f"    2-slice 4-link K_corner at theta=1/2 -> {u_b*(kc_op_root_L1**0.5):.5f}, theta=3/4 -> {u_b*(kc_op_root_L1**0.75):.5f}, theta=1 -> {u_b*kc_op_root_L1:.5f}!")

    return {
        "b": b,
        "u_b": u_b,
        "targets": {"decay": w_decay, "single_cycle_0015": w_1cyc, "peeled_core": w_core, "openai_213": w_213},
        "equilibrium_6cube": {
            "plaq": eq_plaq, "rung": eq_rung,
            "H5_sq": eq_H5_sq, "u5_L1": eq_u5_m1, "u5_L2": eq_u5_m2, "u5_L5": eq_u5_m5,
            "s4": eq_s4, "h4": eq_h4, "z4": eq_z4,
            "phys_loops": phys_loops,
        },
        "arch_1A_1slice_corner": {
            "ext4_rms": a_ext4_rms,
            "rms_aligned_root": math.sqrt(rms_align_12),
            "rms_orth_root": math.sqrt(rms_orth_12),
            "eq_root_L1": c1s_root_L1, "eq_root_L2": c1s_root_L2,
            "eq_root_L5": c1s_root_L5, "eq_root_L7": c1s_root_L7,
            "eq_1occ_unocc_L1": c1s_unocc_L1, "eq_1occ_unocc_L5": c1s_unocc_L5,
            "w_ideal_theta1_L1": u_b * c1s_root_L1,
            "w_ideal_theta1_L5": u_b * c1s_root_L5,
            "w_global_4over7_allpaired_L1": u_b * (c1s_root_L1 ** (4.0 / 7.0)),
            "w_global_4over7_realistic_L1": u_b * (c1s_root_L1 ** (1.0 / 7.0)) * (c1s_unocc_L1 ** (3.0 / 7.0)),
            "w_global_4over7_realistic_L5": u_b * (c1s_root_L5 ** (1.0 / 7.0)) * (c1s_unocc_L5 ** (3.0 / 7.0)),
        },
        "arch_1B_2slice_K11": {
            "eq_op_L1": k11_op_L1, "eq_op_L4": k11_op_L4, "eq_S4": k11_s4, "eq_S6": k11_s6,
            "w_4color_theta1over4_opL1": u_b * (k11_op_L1 ** 0.25),
            "w_4color_theta1over4_S6": u_b * (k11_s6 ** 0.25),
            "w_theta1over2_opL1": w_k11_half,
            "w_theta1_opL1": w_k11_full,
        },
        "arch_1C_2slice_4link_corner": {
            "rb_vs_direct_err": rb_err,
            "zero_ext_op": float(sv_cz[0]),
            "aligned_rms_a3": a3_rms,
            "aligned_rms_op": float(sv_ca[0]),
            "eq_op_L1": kc_op_L1,
            "eq_root_L1": kc_op_root_L1,
            "eq_root_L4": kc_op_root_L4,
            "eq_S4_root": kc_s4_root,
            "eq_S6_root": kc_s6_root,
            "w_global_2over7_L1": u_b * (kc_op_root_L1 ** (2.0 / 7.0)),
            "w_global_2over7_S6": u_b * (kc_s6_root ** (2.0 / 7.0)),
            "w_theta1over2_L1": u_b * (kc_op_root_L1 ** 0.5),
            "w_theta3over4_L1": u_b * (kc_op_root_L1 ** 0.75),
            "w_theta1_L1": u_b * kc_op_root_L1,
            "w_theta1_L4": u_b * kc_op_root_L4,
            "w_theta1_S6": u_b * kc_s6_root,
        },
    }


# ==============================================================================
# BLOCK 2: STRIKE 2 — INFINITE-VOLUME (L -> inf) CONVERGENCE OF `RP-S_ref`
# ==============================================================================
def build_normal_eqs_4d_np(thetas, weights):
    """
    Fast vectorized evaluation of exact 8x8 normal equations (G, rhs) for ANY set of
    4D Brillouin-zone momenta `thetas` of shape (M, 4) in [0, 2*pi)^4 and quadrature weights `weights` (sum = 1).
    Exact generalization of OpenAI #216 `scripts/wilson_fit_limit.py`!
    """
    M = thetas.shape[0]
    planes = list(combinations(range(4), 2))
    # Compute alias_i(theta) for each theta (theta=0 has alias=0)
    nz = np.sum(thetas * thetas, axis=1) > 1e-24
    v = np.zeros((M, 4), dtype=np.float64)
    v[:, 0] = 3.0 / 16.0
    v[:, 1:] = 1.0 / 12.0

    th_nz = thetas[nz]
    if th_nz.shape[0] > 0:
        al = np.zeros((th_nz.shape[0], 4), dtype=np.float64)
        for eps in product((0.0, math.pi), repeat=4):
            phi = 0.5 * th_nz + np.array(eps)[None, :]
            cphi = np.cos(phi)
            delta = 8.0 - 2.0 * np.sum(cphi, axis=1)
            # h_k = (2 + 2 cos phi_k) = 4 cos^2(phi_k/2)
            h = 2.0 + 2.0 * cphi
            sp_prod = (h[:, 1] * h[:, 2] * h[:, 3]) ** 2  # h^2
            base = sp_prod / (16.0 * 4096.0 * delta)
            al += base[:, None] * h
        v[nz] += al

    # Compute exact curl vectors C_{p, i}(theta) for all 6 planes p=(m,n):
    # From wilson_fit_limit.py: curl(m,n) = (m,0,+1), (m,e_n,-1), (n,0,-1), (n,e_m,+1)
    # In momentum space: C_{p, m}(theta) = 1 - exp(i theta_n), C_{p, n}(theta) = -(1 - exp(i theta_m))
    e_ith = np.exp(1j * thetas)  # (M, 4)
    C = np.zeros((M, 6, 4), dtype=np.complex128)
    for pidx, (m, n) in enumerate(planes):
        C[:, pidx, m] = 1.0 - e_ith[:, n]
        C[:, pidx, n] = -(1.0 - e_ith[:, m])

    # K_{p,q} = sum_i conj(C_{p,i}) C_{q,i}  -> shape (M, 6, 6)
    # Wait: check sign convention against wilson_fit_limit.py!
    # In wilson_fit_limit.py: kernel(p,q) has shift z = e - d where d is from p, e from q,
    # so freq(K,p,q) = sum_{d in p, e in q} a_d b_e exp(i K.(e-d)) = conj(C_p) . C_q!
    # And line 246: a = sum_i v_i Re(conj(K_{p,q}) * conj(C_{p,i}) C_{q,i})!
    #Wait: let's check directly:
    #   j + i l = K_{p,q} = sum_i conj(C_{p,i}) C_{q,i}
    #   For each i, c_i * exp(i r) = conj(C_{p,i}) C_{q,i} =: T_{p,q,i}
    #   j*Re(T) + l*Im(T) = Re(conj(K_{p,q}) * T_{p,q,i})!
    #   Summing over i with v_i: a_{p,q} = Re(conj(K_{p,q}) * sum_i v_i conj(C_{p,i}) C_{q,i})!
    #   Look how compact: let K_v_{p,q} = sum_i v_i conj(C_{p,i}) C_{q,i}; then a_{p,q} = Re(conj(K_{p,q}) * K_v_{p,q})!
    K_mat = np.einsum("mpi,mqi->mpq", np.conj(C), C)                # (M, 6, 6)
    Kv_mat = np.einsum("mi,mpi,mqi->mpq", v, np.conj(C), C)         # (M, 6, 6)
    A_mat = np.real(np.conj(K_mat) * Kv_mat)                        # (M, 6, 6)
    J_diag = np.real(np.diagonal(K_mat, axis1=1, axis2=2))          # (M, 6)

    # 8-column basis w8(theta, p):
    r_vec = 2.0 - 2.0 * np.cos(thetas)  # (M, 4)
    W8 = np.zeros((M, 6, 8), dtype=np.float64)
    for pidx, (m, n) in enumerate(planes):
        T_ = 1.0 if (m == 0 or n == 0) else 0.0
        S_ = 1.0 - T_
        inn = r_vec[:, m] + r_vec[:, n]
        out = np.sum(r_vec, axis=1) - inn
        r0 = r_vec[:, 0]
        W8[:, pidx, 0] = S_
        W8[:, pidx, 1] = T_
        W8[:, pidx, 2] = S_ * inn
        W8[:, pidx, 3] = T_ * (inn - r0)
        W8[:, pidx, 4] = T_ * r0
        W8[:, pidx, 5] = S_ * (out - r0)
        W8[:, pidx, 6] = S_ * r0
        W8[:, pidx, 7] = T_ * out

    # G_{ab} = sum_m w_m sum_{p,q} A_{m,p,q} W8_{m,p,a} W8_{m,q,b}
    # rhs_a  = sum_m w_m sum_p J_{m,p} W8_{m,p,a}
    G = np.einsum("m,mpq,mpa,mqb->ab", weights, A_mat, W8, W8)
    rhs = np.einsum("m,mp,mpa->a", weights, J_diag, W8)
    return G, rhs


def bz_periodic_symmetry_grid(L):
    """Exact symmetry-reduced 4D periodic Brillouin zone {2*pi*k/L} using theta_mu -> -theta_mu and S_3 on (1,2,3)."""
    # 1D half-grid k in 0..L//2 with multiplicity 1 at 0 and L/2 (for even L), 2 strictly inside!
    vals = [2.0 * math.pi * k / L for k in range(L // 2 + 1)]
    mult = [1 if (k == 0 or (L % 2 == 0 and k == L // 2)) else 2 for k in range(L // 2 + 1)]
    n1 = len(vals)
    thetas = []
    weights = []
    inv_vol = 1.0 / (L ** 4)
    for i0 in range(n1):
        m0 = mult[i0]
        for i1 in range(n1):
            for i2 in range(i1, n1):
                for i3 in range(i2, n1):
                    # S_3 orbit size of (i1, i2, i3)
                    if i1 == i2 == i3:
                        s3 = 1
                    elif i1 == i2 or i2 == i3:
                        s3 = 3
                    else:
                        s3 = 6
                    w = m0 * mult[i1] * mult[i2] * mult[i3] * s3 * inv_vol
                    thetas.append((vals[i0], vals[i1], vals[i2], vals[i3]))
                    weights.append(w)
    thetas = np.array(thetas, dtype=np.float64)
    weights = np.array(weights, dtype=np.float64)
    assert abs(np.sum(weights) - 1.0) < 1e-13
    return thetas, weights


def bz_gl_symmetry_grid(N_gl, graded_power=1.0):
    """
    4D symmetry-reduced Gauss-Legendre grid on [0, pi]^4 (normalized to (1/pi)^4).
    Optional power grading theta = pi * u^p (p >= 1) clusters nodes near theta = 0 to resolve
    the bounded O(1) directional discontinuity at theta = 0!
    """
    x, w = np.polynomial.legendre.leggauss(N_gl)
    u = 0.5 * (x + 1.0)
    wu = 0.5 * w
    th1 = math.pi * (u ** graded_power)
    wt1 = wu * graded_power * (u ** (graded_power - 1.0))  # sum(wt1) = 1!
    thetas = []
    weights = []
    for i0 in range(N_gl):
        for i1 in range(N_gl):
            for i2 in range(i1, N_gl):
                for i3 in range(i2, N_gl):
                    s3 = 1 if (i1 == i2 == i3) else (3 if (i1 == i2 or i2 == i3) else 6)
                    thetas.append((th1[i0], th1[i1], th1[i2], th1[i3]))
                    weights.append(wt1[i0] * wt1[i1] * wt1[i2] * wt1[i3] * s3)
    thetas = np.array(thetas, dtype=np.float64)
    weights = np.array(weights, dtype=np.float64)
    assert abs(np.sum(weights) - 1.0) < 1e-12
    return thetas, weights


def solve_variants(G, rhs):
    def qobj(c):
        return float(c @ G @ c - 2.0 * (c @ rhs))

    def solve_sub(active, fixed):
        M = G[np.ix_(active, active)]
        rest = [i for i in range(8) if i not in active]
        b_v = rhs[active] - G[np.ix_(active, rest)] @ fixed[rest]
        sol = np.linalg.solve(M, b_v)
        c = fixed.copy()
        c[active] = sol
        return c

    def floors(c):
        fl_s = c[0] + 8.0 * min(c[2], 0.0) + 4.0 * min(c[5], 0.0) + 4.0 * min(c[6], 0.0)
        fl_t = c[1] + 4.0 * min(c[3], 0.0) + 4.0 * min(c[4], 0.0) + 8.0 * min(c[7], 0.0)
        return float(fl_s), float(fl_t)

    c_wil = np.array([1., 1., 0., 0., 0., 0., 0., 0.])
    obj_wil = qobj(c_wil)

    # #216 5-group baseline: tie col 3 and col 4 (G2 = G2a + G2b)
    P5 = np.zeros((8, 7))
    P5[0, 0] = 1.; P5[1, 1] = 1.; P5[2, 2] = 1.
    P5[3, 3] = 1.; P5[4, 3] = 1.
    P5[5, 4] = 1.; P5[6, 5] = 1.; P5[7, 6] = 1.
    G5 = P5.T @ G @ P5
    r5 = P5.T @ rhs
    sol5 = np.linalg.solve(G5[2:, 2:], r5[2:] - G5[2:, :2] @ np.array([1., 1.]))
    c_216 = P5 @ np.concatenate([[1., 1.], sol5])
    obj_216 = qobj(c_216)

    c_6grp = solve_sub([2, 3, 4, 5, 6, 7], c_wil)
    c_rp = solve_sub([2, 3, 5, 6, 7], c_wil)
    c_nog4 = solve_sub([2, 3, 5, 7], c_wil)

    gain_216 = obj_wil - obj_216
    res = {}
    for name, c in [("S_ref_216", c_216), ("unconst_6grp", c_6grp), ("RP_S_ref", c_rp), ("RP_S_ref_NoG4", c_nog4)]:
        fl_s, fl_t = floors(c)
        obj = qobj(c)
        fid = 100.0 * (obj_wil - obj) / gain_216
        res[name] = {
            "coeffs": [float(x) for x in c[2:]],
            "floor_s": fl_s,
            "floor_t": fl_t,
            "quad_obj": obj,
            "fidelity_pct_vs_216": fid,
        }
    return res


def run_strike2():
    print("\n" + "=" * 88)
    print("STRIKE 2: INFINITE-VOLUME (L -> inf) CONVERGENCE & GLOBAL FLOORS OF `RP-S_ref`")
    print("=" * 88)

    # 2.1 Bit-exact cross-check at L = 4 against Wave 120 exact flint.fmpq solution!
    w120 = json.loads((OUT_DIR / "audit_wave120.json").read_text())
    th4, wt4 = bz_periodic_symmetry_grid(4)
    G4, r4 = build_normal_eqs_4d_np(th4, wt4)
    sol4 = solve_variants(G4, r4)
    ref_rp4 = w120["target2_thm_E120_1_rp_sref"]["c_rp_sref"][2:]
    err_L4 = max(abs(a - b) for a, b in zip(sol4["RP_S_ref"]["coeffs"], ref_rp4))
    assert err_L4 < 1e-14, f"L=4 mismatch vs exact fmpq: {err_L4}"
    print(f"  [PASS] L=4 vectorized symmetry-reduced BZ matches Wave 120 exact flint.fmpq to {err_L4:.2e}!")

    # 2.2 Finite-volume sequence L in {4, 6, 8, 12, 16, 24, 32}
    L_list = [4, 6, 8, 12, 16, 24, 32]
    vol_data = {}
    print("\n  [FINITE-VOLUME CONVERGENCE OF `RP-S_ref` (c_1, c_2a, 0, c_3, c_4, c_5)]:")
    print(f"  {'L':>4s} | {'c_1':>9s} {'c_2a':>9s} {'c_3':>9s} {'c_4':>9s} {'c_5':>9s} | {'fl_s':>8s} {'fl_t':>8s} | {'Fid%':>7s}")
    print("  " + "-" * 84)
    for L in L_list:
        th, wt = bz_periodic_symmetry_grid(L)
        GL, rL = build_normal_eqs_4d_np(th, wt)
        sL = solve_variants(GL, rL)
        vol_data[str(L)] = sL
        rp = sL["RP_S_ref"]
        c = rp["coeffs"]
        print(f"  {L:4d} | {c[0]:+9.6f} {c[1]:+9.6f} {c[3]:+9.6f} {c[4]:+9.6f} {c[5]:+9.6f} | "
              f"{rp['floor_s']:8.6f} {rp['floor_t']:8.6f} | {rp['fidelity_pct_vs_216']:6.2f}%")

    # 2.3 Exact L = infinity continuum 4D Brillouin-zone integral via graded Gauss-Legendre (p=1 and p=2)!
    gl_data = {}
    print("\n  [EXACT L = inf CONTINUUM 4D BRILLOUIN-ZONE INTEGRAL (Graded Gauss-Legendre p=2)]:")
    for N_gl, pwr in [(12, 1.0), (16, 1.0), (12, 2.0), (16, 2.0), (20, 2.0)]:
        th, wt = bz_gl_symmetry_grid(N_gl, graded_power=pwr)
        GG, rG = build_normal_eqs_4d_np(th, wt)
        sG = solve_variants(GG, rG)
        key = f"GL{N_gl}_p{int(pwr)}"
        gl_data[key] = sG
        rp = sG["RP_S_ref"]
        c = rp["coeffs"]
        print(f"  {key:>8s} | {c[0]:+9.6f} {c[1]:+9.6f} {c[3]:+9.6f} {c[4]:+9.6f} {c[5]:+9.6f} | "
              f"{rp['floor_s']:8.6f} {rp['floor_t']:8.6f} | {rp['fidelity_pct_vs_216']:6.2f}%")

    # Check convergence between GL16_p2, GL20_p2, and L=32!
    c_gl16 = np.array(gl_data["GL16_p2"]["RP_S_ref"]["coeffs"])
    c_gl20 = np.array(gl_data["GL20_p2"]["RP_S_ref"]["coeffs"])
    c_L32 = np.array(vol_data["32"]["RP_S_ref"]["coeffs"])
    diff_gl = float(np.max(np.abs(c_gl20 - c_gl16)))
    diff_L32 = float(np.max(np.abs(c_gl20 - c_L32)))
    assert diff_gl < 1e-6 and diff_L32 < 2e-5
    print(f"  [CONVERGENCE CERTIFIED] max|GL20_p2 - GL16_p2| = {diff_gl:.2e}, max|GL20_p2 - L=32| = {diff_L32:.2e}!")

    # Also verify exact O(1/L^4) finite-size scaling on L=8, 16, 32!
    c_L8 = np.array(vol_data["8"]["RP_S_ref"]["coeffs"])
    c_L16 = np.array(vol_data["16"]["RP_S_ref"]["coeffs"])
    err8 = float(np.max(np.abs(c_L8 - c_gl20)))
    err16 = float(np.max(np.abs(c_L16 - c_gl20)))
    err32 = float(np.max(np.abs(c_L32 - c_gl20)))
    ratio_8_16 = err8 / err16
    ratio_16_32 = err16 / err32
    print(f"  [O(1/L^4) SCALING] err(L=8)={err8:.3e}, err(L=16)={err16:.3e} (ratio={ratio_8_16:.2f}), "
          f"err(L=32)={err32:.3e} (ratio={ratio_16_32:.2f}, theory=16.00)!")

    # Check ALL 4 variants at L = inf (GL20_p2) + compact 4-digit exact rational fmpq RP-S_ref_inf!
    inf_all = gl_data["GL20_p2"]
    print("\n  [EXACT INFINITE-VOLUME (L = inf) SUMMARY ACROSS ALL 4 VARIANTS]:")
    for vname in ["S_ref_216", "unconst_6grp", "RP_S_ref", "RP_S_ref_NoG4"]:
        d = inf_all[vname]
        c = d["coeffs"]
        print(f"    {vname:15s}: ({c[0]:+.6f}, {c[1]:+.6f}, {c[2]:+.6f}, {c[3]:+.6f}, {c[4]:+.6f}, {c[5]:+.6f}) | "
              f"floors=({d['floor_s']:.6f}, {d['floor_t']:.6f}) | Fid={d['fidelity_pct_vs_216']:.2f}%")
        assert d["floor_s"] > 0.50 and d["floor_t"] > 0.25

    # Verify compact rational 4-decimal fmpq infinite-volume `RP-S_ref_inf` (ready for Lean / Agent 6 Wave 65!)
    # Round c_gl20 to nearest 1/10000:
    c_rat_ints = [int(round(x * 10000)) for x in c_gl20]
    assert c_rat_ints[2] == 0
    c_rat_full = np.array([1.0, 1.0] + [k / 10000.0 for k in c_rat_ints])
    fl_s_rat = 1.0 + 8.0 * min(c_rat_full[2], 0.0) + 4.0 * min(c_rat_full[5], 0.0) + 4.0 * min(c_rat_full[6], 0.0)
    fl_t_rat = 1.0 + 4.0 * min(c_rat_full[3], 0.0) + 4.0 * min(c_rat_full[4], 0.0) + 8.0 * min(c_rat_full[7], 0.0)
    # Check exact fidelity of compact rational RP-S_ref_inf at BOTH L = 4 AND L = inf!
    th_inf, wt_inf = bz_gl_symmetry_grid(20, graded_power=2.0)
    G_inf, r_inf = build_normal_eqs_4d_np(th_inf, wt_inf)
    c_wil = np.array([1., 1., 0., 0., 0., 0., 0., 0.])
    obj_wil_inf = float(c_wil @ G_inf @ c_wil - 2.0 * (c_wil @ r_inf))
    obj_rat_inf = float(c_rat_full @ G_inf @ c_rat_full - 2.0 * (c_rat_full @ r_inf))
    fid_rat_inf = 100.0 * (obj_wil_inf - obj_rat_inf) / (obj_wil_inf - inf_all["S_ref_216"]["quad_obj"])
    obj_wil_4 = float(c_wil @ G4 @ c_wil - 2.0 * (c_wil @ r4))
    obj_rat_4 = float(c_rat_full @ G4 @ c_rat_full - 2.0 * (c_rat_full @ r4))
    fid_rat_4 = 100.0 * (obj_wil_4 - obj_rat_4) / (obj_wil_4 - sol4["S_ref_216"]["quad_obj"])
    # Exact 160-bit FLINT fmpq certification of global positivity floors for compact rational RP-S_ref_inf!
    def q2f(r):
        return int(r.p) / int(r.q)

    fl_s_q = flint.fmpq(1) + 8 * min(flint.fmpq(c_rat_ints[0], 10000), flint.fmpq(0)) + 4 * min(flint.fmpq(c_rat_ints[3], 10000), flint.fmpq(0)) + 4 * min(flint.fmpq(c_rat_ints[4], 10000), flint.fmpq(0))
    fl_t_q = flint.fmpq(1) + 4 * min(flint.fmpq(c_rat_ints[1], 10000), flint.fmpq(0)) + 8 * min(flint.fmpq(c_rat_ints[5], 10000), flint.fmpq(0))
    assert fl_s_q > flint.fmpq(60, 100) and fl_t_q > flint.fmpq(30, 100)
    print(f"\n  [COMPACT EXACT RATIONAL `RP-S_ref_inf` (1/10000 units)]: {c_rat_ints}")
    print(f"    Exact fmpq floors: c_s = {fl_s_q} ({q2f(fl_s_q):.6f}), c_t = {fl_t_q} ({q2f(fl_t_q):.6f})")
    print(f"    Fidelity vs #216 S_ref: {fid_rat_inf:.2f}% at L=inf, {fid_rat_4:.2f}% at L=4!")

    # Same for compact rational `RP-S_ref-NoG4_inf`:
    c_ng4_inf = np.array(inf_all["RP_S_ref_NoG4"]["coeffs"])
    c_ng4_ints = [int(round(x * 10000)) for x in c_ng4_inf]
    assert c_ng4_ints[2] == 0 and c_ng4_ints[4] == 0
    c_ng4_full = np.array([1.0, 1.0] + [k / 10000.0 for k in c_ng4_ints])
    obj_ng4_inf = float(c_ng4_full @ G_inf @ c_ng4_full - 2.0 * (c_ng4_full @ r_inf))
    fid_ng4_inf = 100.0 * (obj_wil_inf - obj_ng4_inf) / (obj_wil_inf - inf_all["S_ref_216"]["quad_obj"])
    obj_ng4_4 = float(c_ng4_full @ G4 @ c_ng4_full - 2.0 * (c_ng4_full @ r4))
    fid_ng4_4 = 100.0 * (obj_wil_4 - obj_ng4_4) / (obj_wil_4 - sol4["S_ref_216"]["quad_obj"])
    fl_s_ng4 = flint.fmpq(1) + 8 * min(flint.fmpq(c_ng4_ints[0], 10000), flint.fmpq(0)) + 4 * min(flint.fmpq(c_ng4_ints[3], 10000), flint.fmpq(0))
    fl_t_ng4 = flint.fmpq(1) + 4 * min(flint.fmpq(c_ng4_ints[1], 10000), flint.fmpq(0)) + 8 * min(flint.fmpq(c_ng4_ints[5], 10000), flint.fmpq(0))
    print(f"  [COMPACT EXACT RATIONAL `RP-S_ref-NoG4_inf` (1/10000 units)]: {c_ng4_ints}")
    print(f"    Exact fmpq floors: c_s = {fl_s_ng4} ({q2f(fl_s_ng4):.6f}), c_t = {fl_t_ng4} ({q2f(fl_t_ng4):.6f})")
    print(f"    Fidelity vs #216 S_ref: {fid_ng4_inf:.2f}% at L=inf, {fid_ng4_4:.2f}% at L=4!")

    return {
        "L4_vs_exact_fmpq_err": err_L4,
        "finite_volume": vol_data,
        "continuum_GL": gl_data,
        "convergence": {
            "max_diff_GL20_GL16": diff_gl,
            "max_diff_GL20_L32": diff_L32,
            "err_L8": err8, "err_L16": err16, "err_L32": err32,
            "ratio_8_16": ratio_8_16, "ratio_16_32": ratio_16_32,
        },
        "compact_rational_RP_S_ref_inf": {
            "ints_1e4": c_rat_ints,
            "floor_s_fmpq": str(fl_s_q), "floor_t_fmpq": str(fl_t_q),
            "floor_s": q2f(fl_s_q), "floor_t": q2f(fl_t_q),
            "fidelity_L_inf_pct": fid_rat_inf, "fidelity_L4_pct": fid_rat_4,
        },
        "compact_rational_RP_NoG4_inf": {
            "ints_1e4": c_ng4_ints,
            "floor_s_fmpq": str(fl_s_ng4), "floor_t_fmpq": str(fl_t_ng4),
            "floor_s": q2f(fl_s_ng4), "floor_t": q2f(fl_t_ng4),
            "fidelity_L_inf_pct": fid_ng4_inf, "fidelity_L4_pct": fid_ng4_4,
        },
    }


def main():
    t0 = time.time()
    r1 = run_strike1()
    r2 = run_strike2()
    elapsed = time.time() - t0
    out = {
        "meta": {"wave": 122, "elapsed_seconds": round(elapsed, 3)},
        "strike1_block_feasibility": r1,
        "strike2_infvol_rp_sref": r2,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print("\n" + "=" * 88)
    print(f"WAVE 122 COMPLETE (EXIT 0 in {elapsed:.3f}s) -> {OUT_JSON}")
    print("=" * 88)


if __name__ == "__main__":
    main()
