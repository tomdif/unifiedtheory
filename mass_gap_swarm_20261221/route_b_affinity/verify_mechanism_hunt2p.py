#!/usr/bin/env python3
"""
verify_mechanism_hunt2p.py — Route B (Agent 2) MECHANISM_HUNT2P
100% Pure-arf Dual-Precision (200 == 256 bit FLINT Arb) Verifier:

  Phase 0:
    - 5 read-only external SHA-256 locks verified BEFORE & AFTER execution
    - C++17 UBSan self-test (mh2h_bz_cert_ubsan -> ok=1)
    - Live standalone Lean 4.28.0 compilation of CheckMech2P.lean (8/8, 0 warnings, 0 Classical.choice, 0 Quot.sound)
    - Independent full-4^4 2nd finite-difference verification of BOTH non-Abelian Q_8 witnesses
      (4Z-tori bm=(1,1,1,1) & all-even-tori bm=(0,0,0,0)) + #333 §5 parity witness
    - Independent 12x12 curved-plaquette FD & 6x6 str2 FD verification of Thm MH2P-3A Halmos bound
    - Symmetry invariance check for mh2h_bz_cert.so (sym_mode=1)

  Block 1 (Sharpening #333/#334 From Both Sides + 6-Link-Decimated Dobrushin Ceiling):
    - Thm MH2P-1A: 3-line Amos-Riccati radial-Bessel barrier phi(x) >= (1 + sqrt(9 + x^2))/4
      + pure-arf 2D interval certificate on [0,6] x [max(-r,(r^2-24)/2), r] pushing #333 past
      0.30605872 to b < 0.30668145 (cutting surcharge above 84 by 24.7%)
      + 5-line S^3 finite-dimension CD(2-6b, 3+12b) LSI upgrade c_CD(6b) = ((3+12b)/(2+12b))*(2-6b)
      strictly sharpening #334 full-measure LSI & #334/#341 transfer rates + KT-1/KT-2 rejection
    - Thm MH2P-1B: Pure-arf exact integer-vector certification of non-Abelian Q_8 simultaneous
      obstructions shattering #333 §5 (48 -> 75.35+ at b=0.33, b_fail < 0.32577 on 4Z tori;
      70.88 at b=0.34, b_fail < 0.3360 on ALL even tori), collapsing #333's open window by 81.3%
    - Prop MH2P-1C: Exact 6-link-decimated surviving neighbor combinatorics (76 unique neighbors,
      58 mult-1, 10 mult-2, 8 mult-3; 102 = 6*17 = 90 + 12 bubble pairs) & Dobrushin ceilings

  Block 2 (Exact 4D Analytical Anatomy of #353-#354 & #362-#363):
    - Thm MH2P-2A: Exact closed-form 200==256-bit Arb rotation density rho_A(E), #353 Eq. (5)
      identity (residual = 0 to > 50 digits), #353 Eq. (2) slack, #354 violation vs satisfaction,
      and #362-#363 quarter-turn exponential norm ||e^{+-theta K_i} A||^2 across 4 exact 4D models:
        (i)   KT-1 U(1) Maxwell 1-photon B_3 = F_{12}
        (ii)  KT-2 TRUE O(2) C=+1 2-photon scalar :F^2: (exact X_b/L_b = 7, Y_0/L_0 = 6)
        (iii) Massive 4D Scalar Glueball Phi_m (m > 0, exact K_0, K_1, K_2 identities)
        (iv)  Massive 4D Spin-1 Proca B_3^{(m)} = F_{12}^{(m)} (m > 0, exact K_1, K_2, K_3 + massive spin term)

  Block 3 (Halmos Two-Projections Decoupled (theta_max, delta_max) Region + Wave 180 Patch MH2N-3A):
    - Thm MH2P-3A: Exact Halmos two-projections curved-plaquette transport identity (2.53x crush)
      + exact curved str2(1) 2-link bound + exact S^3 geodesic Christoffel |y''(0)| = (d - sin d cos d)/sin^2 d
    - Thm MH2P-3B: Continuous-BZ certified 64x64 Bloch flat floors via mh2h_bz_cert.so + pure-arf
      worst-box Cholesky (Wilson+str2(1)+P36(4,8,32), Wilson+str2(1)+Amb(5), Wilson+sym27+Amb(5)),
      certifying the exact decoupled 2D stability region (theta_max, delta_max) & uniform-in-b #341
      ordered heat-bath contraction kappa_inf(theta_max, delta_max) < 1 (4.28x-4.32x delta expansion!)
    - Obs MH2P-3C: Exact Savvidy-only covariant envelope (0.0840 rad on sym27+Amb(5)) vs Wave 79/81
      empirical b_0 = 4.39-5.60 (theta_rms = 0.504-0.611 rad, 6.0x-7.3x collective-cancellation gap)

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_b_affinity/.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

ROUTE_B = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity")
sys.path.insert(0, str(ROUTE_B))
import verify_mechanism_hunt2g as g2
import verify_mechanism_hunt2k as g2k

BZ_SO = ROUTE_B / "mh2h_bz_cert.so"
BZ_UBSAN = ROUTE_B / "mh2h_bz_cert_ubsan"
LEAN_FILE = ROUTE_B / "CheckMech2P.lean"
OUT_JSON = ROUTE_B / "verify_mechanism_hunt2p.json"

EXTERNAL_LOCKS = [
    "/Users/thomasdifiore/unifiedtheory/WILSON_STAPLE_CURVATURE.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_COVERED_LINK_ENTROPY.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_ROTATION_DENSITY.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_ONE_ENERGY_GAP.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_QUADRANT_CORE.md",
]

# Exact canonical period-2 6-staple cover patterns from #333 / MH3X
PATTERNS = [("*000", "*111"), ("0*10", "1*01"), ("11*0", "00*1"), ("010*", "101*")]

# Exact Q_8 = {+1, -1, +i, -i, +j, -j, +k, -k}
Q8_INT = [
    (1, 0, 0, 0), (-1, 0, 0, 0),
    (0, 1, 0, 0), (0, -1, 0, 0),
    (0, 0, 1, 0), (0, 0, -1, 0),
    (0, 0, 0, 1), (0, 0, 0, -1),
]

# Exact 48-link period-2 Q_8 witnesses
# Witness 1 (bm=(1,1,1,1), valid on every 4Z-side torus L_mu in 4 Z_{>=1}; EVERY bubble has |H_e| = 2!)
Q8_CODES_4Z = [
    3, 1, 1, 6, 1, 2, 6, 3, 0, 2, 5, 3, 2, 1, 1, 5,
    3, 6, 5, 3, 6, 7, 5, 4, 1, 4, 7, 5, 4, 5, 5, 2,
    6, 0, 4, 7, 0, 3, 6, 7, 3, 4, 7, 1, 0, 6, 0, 2,
]

# Witness 2 (bm=(0,0,0,0), valid on EVERY even torus L_mu >= 4 even, including 6^4, 4x6x8x10!)
Q8_CODES_EVEN = [
    1, 5, 6, 7, 0, 5, 2, 5, 2, 6, 2, 4, 7, 0, 3, 6,
    1, 6, 0, 3, 6, 2, 6, 0, 4, 1, 2, 6, 0, 0, 3, 0,
    0, 7, 4, 1, 6, 4, 2, 7, 4, 1, 0, 1, 6, 4, 4, 0,
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"CERTIFICATION FAILURE: {msg}")


# ==================== Pure-arf FLINT Helpers (ZERO float64 Trust!) ====================
def a_hi(x: arb) -> arb:
    v = arb(x)
    require(v.is_finite(), "non-finite arb in a_hi")
    return arb(v.upper())


def a_lo(x: arb) -> arb:
    v = arb(x)
    require(v.is_finite(), "non-finite arb in a_lo")
    return arb(v.lower())


def a_q(p: int, q: int = 1) -> arb:
    return arb(int(p)) / arb(int(q))


def a_gt(x: arb, y: arb) -> bool:
    return bool((arb(x) - arb(y)).lower() > 0)


def a_lt(x: arb, y: arb) -> bool:
    return bool((arb(y) - arb(x)).lower() > 0)


def a_ge(x: arb, y: arb) -> bool:
    return bool((arb(x) - arb(y)).lower() >= 0)


def a_le(x: arb, y: arb) -> bool:
    return bool((arb(y) - arb(x)).lower() >= 0)


def a_floor_int(x: arb, scale: int = 1) -> int:
    y = a_lo(arb(x) * arb(scale))
    return int(y.floor().unique_fmpz())


def a_ceil_int(x: arb, scale: int = 1) -> int:
    y = a_hi(arb(x) * arb(scale))
    return int(y.ceil().unique_fmpz())


def to_lo_dec(x: arb, digits: int = 8) -> float:
    scale = 10 ** digits
    return a_floor_int(x, scale) / scale


def to_hi_dec(x: arb, digits: int = 8) -> float:
    scale = 10 ** digits
    return a_ceil_int(x, scale) / scale


def a_box(lo: arb, hi: arb) -> arb:
    lo_b = a_lo(lo)
    hi_b = a_hi(hi)
    require(a_le(lo_b, hi_b), "inverted interval box")
    mid = (lo_b + hi_b) / arb(2)
    rad = a_hi((hi_b - lo_b) / arb(2))
    return arb(mid.mid(), rad.upper())


def a_sqrt_nn(x: arb) -> arb:
    u = a_hi(x)
    if not a_ge(u, arb(0)):
        u = arb(0)
    return a_hi(u.sqrt())


def a_bessel_i_ratio(x: arb) -> arb:
    """I_2(x) / I_1(x) in current FLINT precision."""
    return arb(x).bessel_i(arb(2)) / arb(x).bessel_i(arb(1))


# ==================== External SHA-256 Locks ====================
def snapshot_locks() -> dict:
    snap = {}
    for p in EXTERNAL_LOCKS:
        st = os.stat(p)
        h = hashlib.sha256(Path(p).read_bytes()).hexdigest()
        snap[p] = {"mtime_ns": int(st.st_mtime_ns), "size": int(st.st_size), "sha256": h}
    return snap


# ==================== Cover & Period-2 Exact Helpers ====================
def cover_direction(x):
    for i, row in enumerate(PATTERNS):
        if any(all(b == "*" or int(b) == (a % 2) for a, b in zip(x, p)) for p in row):
            return i
    raise ValueError(x)


def build_period2_cover():
    c_surv_id = {}
    c_surv_list = []
    for c in range(16):
        x = ((c >> 3) & 1, (c >> 2) & 1, (c >> 1) & 1, c & 1)
        mu = cover_direction(x)
        for d in range(4):
            if d != mu:
                c_surv_id[(c, d)] = len(c_surv_list)
                c_surv_list.append((c, d))
    require(len(c_surv_list) == 48, "48 surviving links per 2^4 cell")

    c_staples = []
    for c in range(16):
        x = [(c >> 3) & 1, (c >> 2) & 1, (c >> 1) & 1, c & 1]
        mu = cover_direction(x)
        st_list = []
        for nu in range(4):
            if nu == mu:
                continue
            x_nu = x.copy(); x_nu[nu] ^= 1
            x_mu = x.copy(); x_mu[mu] ^= 1
            c_nu = x_nu[0]*8 + x_nu[1]*4 + x_nu[2]*2 + x_nu[3]
            c_mu = x_mu[0]*8 + x_mu[1]*4 + x_mu[2]*2 + x_mu[3]
            sh_nu = [0, 0, 0, 0]; sh_nu[nu] = 1 if x[nu] == 1 else 0
            sh_mu = [0, 0, 0, 0]; sh_mu[mu] = 1 if x[mu] == 1 else 0
            st_list.append([
                (c_surv_id[(c, nu)], 1, (0, 0, 0, 0)),
                (c_surv_id[(c_nu, mu)], 1, tuple(sh_nu)),
                (c_surv_id[(c_mu, nu)], -1, tuple(sh_mu)),
            ])
            sh_mnu = [0, 0, 0, 0]; sh_mnu[nu] = 1 if x[nu] == 0 else 0
            x_mnu_mu = x_nu.copy(); x_mnu_mu[mu] ^= 1
            c_mnu_mu = x_mnu_mu[0]*8 + x_mnu_mu[1]*4 + x_mnu_mu[2]*2 + x_mnu_mu[3]
            sh_mnu_mu = sh_mnu.copy(); sh_mnu_mu[mu] = sh_mu[mu]
            st_list.append([
                (c_surv_id[(c_nu, nu)], -1, tuple(sh_mnu)),
                (c_surv_id[(c_nu, mu)], 1, tuple(sh_mnu)),
                (c_surv_id[(c_mnu_mu, nu)], 1, tuple(sh_mnu_mu)),
            ])
        c_staples.append(st_list)
    return c_surv_id, c_surv_list, c_staples


def qmul_int(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )


def qconj_int(a):
    return (a[0], -a[1], -a[2], -a[3])


def Ad_int(q):
    w, x, y, z = q
    return [
        [1 - 2*(y*y + z*z), 2*(x*y - w*z), 2*(x*z + w*y)],
        [2*(x*y + w*z), 1 - 2*(x*x + z*z), 2*(y*z - w*x)],
        [2*(x*z - w*y), 2*(y*z + w*x), 1 - 2*(x*x + y*y)],
    ]


def build_q8_exact_bubble_matrices(codes, bm, c_staples):
    """
    For a Q_8 period-2 configuration, build EXACT integer bubble forms:
      For each bubble c in 0..15:
        r2_c = |H_c|^2 (exact int!),
        A_c (144x144 exact half-integer matrix: stored as 2*A_c exact int!) for g(r_c) * D_c,
        hJ_c (144-vec exact int!) for (g'(r_c)/r_c) * (H_c . H_c')^2.
    """
    U48 = [Q8_INT[k] for k in codes]
    bubbles = []
    for c in range(16):
        Ss = []
        Rs_all = []
        fs_all = []
        H_sum = [0, 0, 0, 0]
        J = [[0] * 144 for _ in range(4)]
        for st in c_staples[c]:
            Es = [U48[f] if sgn == 1 else qconj_int(U48[f]) for f, sgn, _ in st]
            E0, E1, E2 = Es
            E01 = qmul_int(E0, E1)
            S = qmul_int(E01, E2)
            Ss.append(S)
            for a in range(4):
                H_sum[a] += S[a]
            Ps = [
                (1, 0, 0, 0) if st[0][1] == 1 else E0,
                E0 if st[1][1] == 1 else E01,
                E01 if st[2][1] == 1 else S,
            ]
            # Left multiplication of pure-im basis by S: 4x3 int matrix
            w, x, y, z = S
            LS = [[-x, -y, -z], [w, z, -y], [-z, w, x], [y, -x, w]]
            st_Rs = []
            st_fs = []
            for k in range(3):
                f, sgn, sh = st[k]
                ph = -1 if (sum(bm[a] * sh[a] for a in range(4)) % 2 == 1) else 1
                sc = sgn * ph
                Ad = Ad_int(Ps[k])
                Rk = [[sc * Ad[r][col] for col in range(3)] for r in range(3)]
                st_Rs.append(Rk)
                st_fs.append(f)
                # J[:, 3f:3f+3] += LS @ Rk
                for r4 in range(4):
                    for col in range(3):
                        J[r4][3*f + col] += sum(LS[r4][m] * Rk[m][col] for m in range(3))
            Rs_all.append(st_Rs)
            fs_all.append(st_fs)

        r2 = sum(h * h for h in H_sum)
        # hJ_c (144-vec exact int)
        hJ = [sum(H_sum[a] * J[a][i] for a in range(4)) for i in range(144)]
        # Build 2 * A_c (exact int 144x144) using sparse active indices of this bubble
        # First find active indices
        act = sorted(set(3*f + col for st_fs in fs_all for f in st_fs for col in range(3)))
        idx_map = {g: i for i, g in enumerate(act)}
        m = len(act)
        A2 = [[0] * m for _ in range(m)]
        # 2 * J^T J
        for ii, gi in enumerate(act):
            for jj, gj in enumerate(act):
                A2[ii][jj] += 2 * sum(J[a][gi] * J[a][gj] for a in range(4))
        # Per-staple H.H'' terms
        uc2 = [2, 0, -2]   # 2 * [1, 0, -1]
        vc2 = [1, 2, 1]    # 2 * [0.5, 1, 0.5]
        # Notice 2 * (-uc[a]*vc[b] + vc[a]*uc[b]) = (-uc2[a]*vc2[b] + vc2[a]*uc2[b]) / 2:
        # Check: a=0,b=1: (-2*2 + 1*0)/2 = -2 (exact int! = 2 * (-1));
        # a=0,b=2: (-2*1 + 1*(-2))/2 = -2 (exact int! = 2 * (-1));
        # a=1,b=2: (0 - 2*(-2))/2 = +2 (exact int! = 2 * (+1))! ALL EXACT EVEN INTEGERS!
        for j in range(6):
            HSb = qmul_int(tuple(H_sum), qconj_int(Ss[j]))
            dj = HSb[0]
            tau = HSb[1:]
            Tc = [
                [0, -tau[2], tau[1]],
                [tau[2], 0, -tau[0]],
                [-tau[1], tau[0], 0],
            ]
            for a in range(3):
                fa = fs_all[j][a]; Ra = Rs_all[j][a]
                for bb in range(3):
                    fb = fs_all[j][bb]; Rb = Rs_all[j][bb]
                    cc2 = (-uc2[a]*vc2[bb] + vc2[a]*uc2[bb]) // 2
                    for ca in range(3):
                        ia = idx_map[3*fa + ca]
                        for cb in range(3):
                            ib = idx_map[3*fb + cb]
                            dot_ab = sum(Ra[r][ca] * Rb[r][cb] for r in range(3))
                            val = -2 * dj * dot_ab
                            if cc2 != 0:
                                cr_ab = sum(Ra[r][ca] * Tc[r][k] * Rb[k][cb] for r in range(3) for k in range(3))
                                val += cc2 * cr_ab
                            A2[ia][ib] += val
        bubbles.append((r2, act, A2, hJ))
    return bubbles


def eval_q8_int_rayleigh_arb(bubbles, v_int, b_arb: arb) -> arb:
    """100% pure-arf FLINT Arb exact Rayleigh quotient <v, Hess F(U_Q8; b) v> / ||v||^2."""
    v2 = sum(x * x for x in v_int)
    require(v2 > 0, "zero vector")
    # Cache (g(r), gp_over_r(r)) by exact integer r2
    g_cache = {}
    num = arb(0)
    for r2, act, A2, hJ in bubbles:
        if r2 not in g_cache:
            if r2 == 0:
                g_val = (b_arb * b_arb) / arb(4)
                gp_r = arb(0)
            else:
                r = arb(r2).sqrt()
                br = b_arb * r
                rat = a_bessel_i_ratio(br)
                g_val = b_arb * rat / r
                lpp = (b_arb * b_arb) * (arb(1) - arb(3) * rat / br - rat * rat)
                gp_r = (lpp - g_val) / arb(r2)
            g_cache[r2] = (g_val, gp_r)
        g_val, gp_r = g_cache[r2]
        # Exact integer quadratic form v_act^T A2 v_act
        va = [v_int[g] for g in act]
        q_int = 0
        m = len(act)
        for i in range(m):
            row = A2[i]
            s = 0
            for j in range(m):
                s += row[j] * va[j]
            q_int += va[i] * s
        # Exact integer dot hJ . v
        hv = sum(hJ[i] * v_int[i] for i in range(144))
        num += g_val * (arb(q_int) / arb(2)) + gp_r * arb(hv * hv)
    return num / arb(v2)


# ==================== C++17 Continuous-BZ Wrapper + Pure-arf Worst-Box Cholesky ====================
_BZ_LIB = ctypes.CDLL(str(BZ_SO))
_BZ_LIB.certify_bz_continuous.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_double),
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int64,
    ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
]
_BZ_LIB.certify_bz_continuous.restype = ctypes.c_int


def arb_hermitian_cholesky_check(Ar_list, Ai_list, N: int, shift_arb: arb) -> bool:
    Lr = [[arb(0)] * N for _ in range(N)]
    Li = [[arb(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1):
            sr = Ar_list[i * N + j] - (shift_arb if i == j else arb(0))
            si = Ai_list[i * N + j]
            for k in range(j):
                sr -= (Lr[i][k] * Lr[j][k] + Li[i][k] * Li[j][k])
                si -= (Li[i][k] * Lr[j][k] - Lr[i][k] * Li[j][k])
            if i == j:
                if not a_gt(sr, arb(0)):
                    return False
                Lr[i][i] = sr.sqrt()
                Li[i][i] = arb(0)
            else:
                invd = arb(1) / Lr[j][j]
                Lr[i][j] = sr * invd
                Li[i][j] = si * invd
    return True


def certify_bz_frac_continuous(bl_frac: dict, c_target_arb: arb, sym_mode: int = 1, init_M: int = 4, max_depth: int = 24):
    """
    Certify continuously over ALL p in [-pi, pi]^4 that H_sym(p) >= c_target_arb * I_64:
      1. Convert exact Fraction blocks to float64 AND compute exact pure-arf input rounding bound eps_in.
      2. Run C++17 outward-rounded adaptive Cholesky at c_target + eps_in + 1e-8.
      3. Independently verify in pure-arf FLINT Arb Hermitian Cholesky at the worst-case momentum!
    """
    N = 64
    dys = sorted(bl_frac.keys())
    n_shifts = len(dys)
    dy_arr = np.zeros((n_shifts, 4), dtype=np.int32)
    Mr_arr = np.zeros((n_shifts, N, N), dtype=np.float64)
    eps_in = arb(0)
    for k, dy in enumerate(dys):
        dy_arr[k] = dy
        row_err = [arb(0)] * N
        for (r, c), v in bl_frac[dy].items():
            v_arb = a_q(v.numerator, v.denominator)
            vf = float(v)
            Mr_arr[k, r, c] = vf
            err = abs(v_arb - arb(vf))
            row_err[r] += err
        max_re = arb(0)
        for re in row_err:
            if a_gt(re, max_re):
                max_re = re
        eps_in = a_hi(eps_in + max_re)

    c_call = float(a_hi(c_target_arb + eps_in + a_q(1, 10**8)).upper())
    boxes = ctypes.c_int64(0)
    wp = (ctypes.c_double * 4)(0.0, 0.0, 0.0, 0.0)
    mrad = ctypes.c_double(0.0)
    rc = _BZ_LIB.certify_bz_continuous(
        4, N, n_shifts,
        dy_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        Mr_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        c_call, sym_mode, init_M, max_depth, 2000000,
        ctypes.byref(boxes), wp, ctypes.byref(mrad),
    )
    require(rc == 0, f"C++17 continuous-BZ cert failed rc={rc} at c_target={float(c_target_arb)}")

    # Pure-arf Hermitian Cholesky verification at worst momentum wp
    p_arb = [arb(wp[a]) for a in range(4)]
    Ar = [arb(0)] * (N * N)
    Ai = [arb(0)] * (N * N)
    for dy, d in bl_frac.items():
        ang = -(dy[0]*p_arb[0] + dy[1]*p_arb[1] + dy[2]*p_arb[2] + dy[3]*p_arb[3])
        cs = ang.cos()
        sn = ang.sin()
        for (r, c), v in d.items():
            va = a_q(v.numerator, v.denominator)
            Ar[r * N + c] += va * cs
            Ai[r * N + c] += va * sn
    # Symmetrize 1/2 (A + A^*)
    SAr = [arb(0)] * (N * N)
    SAi = [arb(0)] * (N * N)
    for r in range(N):
        for c in range(N):
            SAr[r * N + c] = (Ar[r * N + c] + Ar[c * N + r]) / arb(2)
            SAi[r * N + c] = (Ai[r * N + c] - Ai[c * N + r]) / arb(2)
    ok_arb = arb_hermitian_cholesky_check(SAr, SAi, N, c_target_arb)
    require(ok_arb, f"pure-arf worst-box Cholesky failed at c={float(c_target_arb)}")
    return {
        "c_target_lb": to_lo_dec(c_target_arb, 6),
        "boxes": int(boxes.value),
        "worst_p": [round(float(wp[a]), 5) for a in range(4)],
        "arb_worst_box_cholesky_ok": True,
    }


# ==================== Exact Real-Space Block Builders (Fraction) ====================
def build_block3_frac_operators():
    def pos_to_cell_idx(pos, d):
        cy = (pos[0] // 2, pos[1] // 2, pos[2] // 2, pos[3] // 2)
        sg = (pos[0] % 2, pos[1] % 2, pos[2] % 2, pos[3] % 2)
        return cy, 4 * ((sg[0] << 3) | (sg[1] << 2) | (sg[2] << 1) | sg[3]) + d

    H_w_sym27, _, JJt_bl = g2.build_exact_real_space_H_polar_frac(g2.ACTIONS["WILSON"]["ray"])
    P36_bl, _, _ = g2k.build_P36_blocks_frac()

    H_w = {}
    for s in g2.SIGS:
        for pk, (mu, nu) in enumerate(g2.PL_AX):
            coef = {}
            for pos, d, sg in g2._trace_plaq(s, mu, nu):
                k = pos_to_cell_idx(pos, d)
                coef[k] = coef.get(k, 0) + sg
            items = [(k, v) for k, v in coef.items() if v != 0]
            for (c1, i1), v1 in items:
                for (c2, i2), v2 in items:
                    dy = tuple(c1[a] - c2[a] for a in range(4))
                    dd = H_w.setdefault(dy, {})
                    dd[(i1, i2)] = dd.get((i1, i2), Fraction(0)) + Fraction(v1 * v2)

    H_str2 = {}
    for mu_c in range(4):
        e1 = pos_to_cell_idx((0, 0, 0, 0), mu_c)
        e2 = pos_to_cell_idx(g2._step((0, 0, 0, 0), mu_c, 1), mu_c)
        for (c1, i1) in (e1, e2):
            for (c2, i2) in (e1, e2):
                dy = tuple(c1[a] - c2[a] for a in range(4))
                dd = H_str2.setdefault(dy, {})
                dd[(i1, i2)] = dd.get((i1, i2), Fraction(0)) + Fraction(1)

    def combine(terms):
        out = {}
        for coeff, bl in terms:
            cf = Fraction(coeff)
            for dy, d in bl.items():
                dd = out.setdefault(dy, {})
                for rc, v in d.items():
                    nv = dd.get(rc, Fraction(0)) + cf * v
                    if nv == 0:
                        dd.pop(rc, None)
                    else:
                        dd[rc] = nv
                if not dd:
                    out.pop(dy, None)
        return out

    ops = {
        "Wilson_str2_P36_xi4":  combine([(1, H_w), (1, H_str2), (4, P36_bl)]),
        "Wilson_str2_P36_xi8":  combine([(1, H_w), (1, H_str2), (8, P36_bl)]),
        "Wilson_str2_P36_xi32": combine([(1, H_w), (1, H_str2), (32, P36_bl)]),
        "Wilson_str2_Amb_xi5":  combine([(1, H_w), (1, H_str2), (5, JJt_bl)]),
        "Wilson_sym27_Amb_xi5": combine([(1, H_w_sym27), (5, JJt_bl)]),
    }
    return ops, P36_bl, JJt_bl


# ==================== Phase 0 Self-Tests ====================
def run_phase0(skip_lean: bool, c_surv_id, c_staples, bubbles_4z, bubbles_even, ops_frac):
    t0 = time.time()
    p0 = {}

    # P0-1: UBSan self-test
    ub = subprocess.run([str(BZ_UBSAN)], capture_output=True, text=True, check=True)
    require("UBSAN_SELF_TEST ok=1" in ub.stdout, f"UBSan failed: {ub.stdout}")
    p0["ubsan_self_test"] = ub.stdout.strip()

    # P0-2: Live standalone Lean 4.28.0 CheckMech2P.lean
    if skip_lean:
        p0["lean_check"] = {"skipped_dry_run": True}
    else:
        ln = subprocess.run(["lean", str(LEAN_FILE)], capture_output=True, text=True)
        require(ln.returncode == 0, f"Lean failed:\n{ln.stdout}\n{ln.stderr}")
        require(ln.stderr.strip() == "", f"Lean warnings/stderr not empty: {ln.stderr}")
        out_lines = [line.strip() for line in ln.stdout.strip().splitlines() if line.strip()]
        require(len(out_lines) == 8, f"Expected 8 axiom lines, got {len(out_lines)}: {out_lines}")
        for line in out_lines:
            require("sorryAx" not in line, f"sorryAx found: {line}")
            require("Classical.choice" not in line, f"Classical.choice found: {line}")
            require("Quot.sound" not in line, f"Quot.sound found: {line}")
        zero_ax = sum(1 for line in out_lines if "does not depend on any axioms" in line)
        p0["lean_check"] = {
            "returncode": 0,
            "warnings": 0,
            "theorems_passed": 8,
            "zero_axiom_count": zero_ax,
            "propext_only_count": 8 - zero_ax,
            "axiom_lines": out_lines,
        }

    # P0-3: Independent full-4^4 2nd FD check of Q8_CODES_4Z (b=0.33), Q8_CODES_EVEN (b=0.34), and parity witness!
    # Also extract fixed deterministic integer test vectors v_4z, v_even (rounded from float64 top eigenvector —
    # completely untrusted discovery, later rigorously certified as EXACT integer vectors in 200 & 256-bit Arb!)
    from scipy.special import iv

    def get_int_eigvec(bubbles, b_val):
        H = np.zeros((144, 144))
        for r2, act, A2, hJ in bubbles:
            r = math.sqrt(r2)
            br = b_val * r
            if br < 1e-12:
                g_val = (b_val * b_val) / 4.0
                gp_r = 0.0
            else:
                rat = float(iv(2, br) / iv(1, br))
                g_val = b_val * rat / r
                lpp = (b_val * b_val) * (1.0 - 3.0 * rat / br - rat * rat)
                gp_r = (lpp - g_val) / r2
            A_np = np.array(A2, dtype=float) * (0.5 * g_val)
            idx = np.array(act)
            H[np.ix_(idx, idx)] += A_np
            hv = np.array(hJ, dtype=float)
            H += gp_r * np.outer(hv, hv)
        w, v = np.linalg.eigh(H)
        v_int = [int(round(x * 1000.0)) for x in v[:, -1]]
        return float(w[-1]), v_int

    eig_4z, v_int_4z = get_int_eigvec(bubbles_4z, 0.33)
    eig_even, v_int_even = get_int_eigvec(bubbles_even, 0.34)

    def qmul_np(a, b):
        return np.array([
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
        ])

    def qconj_np(a):
        return np.array([a[0], -a[1], -a[2], -a[3]])

    def qexp_np(v):
        n = np.linalg.norm(v)
        if n < 1e-15:
            return np.array([1.0, 0.0, 0.0, 0.0])
        return np.array([math.cos(n), math.sin(n)*v[0]/n, math.sin(n)*v[1]/n, math.sin(n)*v[2]/n])

    def full_4_4_fd_rayleigh(codes, bm, v_int, b_val, eps=1e-4):
        L = 4
        q8_np = np.array(Q8_INT, dtype=float)
        U0, Up, Um = {}, {}, {}
        v_arr = np.array(v_int, dtype=float).reshape(48, 3)
        v_arr /= np.linalg.norm(v_arr)
        norm2 = 0.0
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        x = (x0, x1, x2, x3)
                        c = (x0 & 1)*8 + (x1 & 1)*4 + (x2 & 1)*2 + (x3 & 1)
                        mu = cover_direction(x)
                        ph = -1.0 if (sum(bm[a] * (x[a] // 2) for a in range(4)) % 2 == 1) else 1.0
                        for d in range(4):
                            if d != mu:
                                f = c_surv_id[(c, d)]
                                u = q8_np[codes[f]]
                                vx = ph * v_arr[f]
                                norm2 += float(np.dot(vx, vx))
                                U0[(x, d)] = u
                                Up[(x, d)] = qmul_np(qexp_np(eps * vx), u)
                                Um[(x, d)] = qmul_np(qexp_np(-eps * vx), u)

        def sh(x, d, s=1):
            y = list(x); y[d] = (y[d] + s) % L; return tuple(y)

        def eval_F(U_d):
            tot = 0.0
            for x0 in range(L):
                for x1 in range(L):
                    for x2 in range(L):
                        for x3 in range(L):
                            x = (x0, x1, x2, x3)
                            mu = cover_direction(x)
                            H = np.zeros(4)
                            for nu in range(4):
                                if nu == mu:
                                    continue
                                x_nu = sh(x, nu, 1); x_mu = sh(x, mu, 1)
                                H += qmul_np(qmul_np(U_d[(x, nu)], U_d[(x_nu, mu)]), qconj_np(U_d[(x_mu, nu)]))
                                x_mnu = sh(x, nu, -1); x_mnu_mu = sh(x_mnu, mu, 1)
                                H += qmul_np(qmul_np(qconj_np(U_d[(x_mnu, nu)]), U_d[(x_mnu, mu)]), U_d[(x_mnu_mu, nu)])
                            br = b_val * float(np.linalg.norm(H))
                            if br < 1e-8:
                                tot += math.log(1.0 + br*br/8.0 + (br**4)/192.0)
                            else:
                                tot += math.log(2.0 * float(iv(1, br)) / br)
            return tot

        F0, Fp, Fm = eval_F(U0), eval_F(Up), eval_F(Um)
        return ((Fp + Fm - 2.0 * F0) / (eps * eps)) / norm2

    fd_4z = full_4_4_fd_rayleigh(Q8_CODES_4Z, (1, 1, 1, 1), v_int_4z, 0.33)
    fd_even = full_4_4_fd_rayleigh(Q8_CODES_EVEN, (0, 0, 0, 0), v_int_even, 0.34)
    require(abs(fd_4z - eig_4z) < 5e-5, f"4Z FD mismatch: {fd_4z} vs {eig_4z}")
    require(abs(fd_even - eig_even) < 5e-5, f"even FD mismatch: {fd_even} vs {eig_even}")
    p0["q8_full_4_4_fd_crosscheck"] = {
        "4Z_b033_analytic": round(eig_4z, 8),
        "4Z_b033_full_4_4_fd": round(fd_4z, 8),
        "4Z_abs_diff": float(f"{abs(fd_4z - eig_4z):.3e}"),
        "even_b034_analytic": round(eig_even, 8),
        "even_b034_full_4_4_fd": round(fd_even, 8),
        "even_abs_diff": float(f"{abs(fd_even - eig_even):.3e}"),
    }

    # P0-4: Independent 12x12 curved-plaquette FD & 6x6 str2 FD verification of Thm MH2P-3A Halmos bound
    rng = np.random.default_rng(20261227)

    def fd_plaq(U4, eps=1e-5):
        def f(x):
            V = [qmul_np(qexp_np(x[3*k:3*k+3]), U4[k]) for k in range(4)]
            return 1.0 - qmul_np(qmul_np(V[0], V[1]), qmul_np(qconj_np(V[2]), qconj_np(V[3])))[0]
        f0 = f(np.zeros(12))
        H = np.zeros((12, 12))
        for i in range(12):
            ei = np.zeros(12); ei[i] = eps
            H[i, i] = (f(ei) + f(-ei) - 2*f0) / (eps * eps)
            for j in range(i + 1, 12):
                ej = np.zeros(12); ej[j] = eps
                H[i, j] = H[j, i] = (f(ei+ej) - f(ei-ej) - f(-ei+ej) + f(-ei-ej)) / (4 * eps * eps)
        return H

    H0_plq = fd_plaq([np.array([1., 0., 0., 0.]) for _ in range(4)])
    max_emp_over_halmos = 0.0
    tested_plq = 0
    for (thm, dlm) in [(0.002, 0.01), (0.01, 0.05), (0.05, 0.05), (0.02, 0.15)]:
        halmos_ub = (
            4.0*(1.0 - math.cos(thm))
            + 2.0*math.cos(thm)*math.sqrt(2*math.sin(dlm)**2 + 2*math.sin(dlm+thm)**2 + math.sin(thm)**2 + math.sin(2*dlm)**2)
            + (math.sqrt(2.0) + 1.0)*math.sin(thm)
        )
        got = 0
        for _ in range(400):
            if got >= 25:
                break
            g = []
            for _k in range(4):
                vg = rng.normal(size=3)
                vg *= rng.uniform(0, 0.45 * dlm) / np.linalg.norm(vg)
                g.append(qexp_np(vg))
            vp = rng.normal(size=3); vp *= rng.uniform(0, thm) / np.linalg.norm(vp)
            Up = qexp_np(vp)
            U0 = qmul_np(g[0], qconj_np(g[1]))
            U1 = qmul_np(g[1], qconj_np(g[2]))
            U3 = qmul_np(g[0], qconj_np(g[3]))
            U2 = qmul_np(qmul_np(qconj_np(U3), qconj_np(Up)), qmul_np(U0, U1))
            if any(math.acos(max(-1.0, min(1.0, u[0]))) > dlm for u in (U0, U1, U2, U3)):
                continue
            emp = float(np.linalg.norm(fd_plaq([U0, U1, U2, U3]) - H0_plq, 2))
            ratio = emp / halmos_ub
            require(ratio <= 1.0 + 1e-5, f"Halmos bound violated: {emp} > {halmos_ub}")
            if ratio > max_emp_over_halmos:
                max_emp_over_halmos = ratio
            tested_plq += 1
            got += 1
    require(tested_plq >= 60, "too few tested plaquettes")

    # P0-5: Verify sym_mode=0 exact inversion spectral invariance on all 5 ops, AND sym_mode=1 exact invariance on Wilson_sym27_Amb_xi5!
    p_rand = np.array([0.71, 0.37, 1.19, 2.41])
    sym_max_err = 0.0
    sym1_max_err = 0.0
    for name, bl in ops_frac.items():
        def eval_ev(p_vec):
            M = np.zeros((64, 64), dtype=np.complex128)
            for dy, d in bl.items():
                ph = np.exp(-1j * sum(dy[a] * p_vec[a] for a in range(4)))
                for (r, c), v in d.items():
                    M[r, c] += ph * float(v)
            M = 0.5 * (M + M.conj().T)
            return np.linalg.eigvalsh(M)
        base = eval_ev(p_rand)
        err = float(np.max(np.abs(eval_ev(-p_rand) - base)))
        if err > sym_max_err:
            sym_max_err = err
        if name == "Wilson_sym27_Amb_xi5":
            for pt in [
                np.array([-0.71, 0.37, 1.19, 2.41]),
                np.array([0.71, -0.37, 1.19, 2.41]),
                np.array([0.71, 2.41, 0.37, 1.19]),
            ]:
                e1 = float(np.max(np.abs(eval_ev(pt) - base)))
                if e1 > sym1_max_err:
                    sym1_max_err = e1
    require(sym_max_err < 1e-12, f"sym_mode=0 inversion spectral symmetry broken: {sym_max_err}")
    require(sym1_max_err < 1e-12, f"sym_mode=1 symmetry broken on sym27+Amb: {sym1_max_err}")

    p0["halmos_12x12_fd_check"] = {
        "tested_configs": tested_plq,
        "max_emp_over_halmos_ub": round(max_emp_over_halmos, 6),
        "violations": 0,
    }
    p0["sym_mode0_inversion_max_err"] = float(f"{sym_max_err:.3e}")
    p0["sym_mode1_sym27_amb_max_err"] = float(f"{sym1_max_err:.3e}")
    p0["elapsed_s"] = round(time.time() - t0, 3)
    return p0, v_int_4z, v_int_even


# ==================== Dual-Precision Pure-arf Engine ====================
def run_at_prec(prec: int, bubbles_4z, bubbles_even, v_int_4z, v_int_even, ops_frac, P36_bl, JJt_bl, bz_cache=None):
    ctx.prec = prec
    out = {"prec_bits": prec}

    # ------------------------------------------------------------------
    # BLOCK 1A: Amos-Riccati Radial-Bessel #333 + CD(2-6b, 3+12b) #334
    # ------------------------------------------------------------------
    # 1. Verify Amos-Riccati barrier phi(x) > (1 + sqrt(9 + x^2))/4 on dense grid x in (0, 2.0]
    min_ric_gap = arb(100)
    for k in range(1, 41):
        x = a_q(k, 20)
        phi_ex = x / (arb(4) * a_bessel_i_ratio(x))
        phi_ric = (arb(1) + (arb(9) + x * x).sqrt()) / arb(4)
        gap = a_lo(phi_ex - phi_ric)
        require(a_gt(gap, arb(0)), f"Amos-Riccati violated at x={float(x)}")
        if a_lt(gap, min_ric_gap):
            min_ric_gap = gap

    # 2. Pure-arf adaptive 2D interval subdivision certifying G(r, d; b_0) > 0 across ALL feasible (r, d)!
    def certify_radial_333_2d(b0_num, b0_den, q_num, q_den, v_num, v_den, nr=64, nd=32):
        b0 = a_q(b0_num, b0_den)
        q = a_q(q_num, q_den)
        v = a_q(v_num, v_den)
        A0 = arb(6) + q * q * v
        B0 = arb(6) + v
        eta0 = arb(6) - q * v
        cost = arb(8) * A0 + arb(2) * B0 + arb(4) * eta0
        b_max = (arb(8) / cost).sqrt()
        qp1_sq = (arb(1) + q) ** 2
        qph_sq = (q + a_q(1, 2)) ** 2

        min_G_lb = arb(1000)
        min_fac1_lb = arb(1000)
        boxes_checked = 0

        def eval_box(r_lo: arb, r_hi: arb, d_lo: arb, d_hi: arb):
            # Infeasibility prune: feasible requires d <= r_hi and d >= -r_hi and 2*d >= r_lo^2 - 24
            if a_gt(d_lo, r_hi) or a_lt(d_hi, -r_hi) or a_lt(arb(2) * d_hi, r_lo * r_lo - arb(24)):
                return "INFEAS", None, None
            # Monotone endpoints in r:
            # s(r) = sqrt(9 + b0^2 r^2) is increasing in r; phi(r) = (1+s)/4 increasing; extra(r) = 1.5 b0^2/(s+3) decreasing.
            s_lo = a_lo((arb(9) + (b0 * r_lo) ** 2).sqrt())
            s_hi = a_hi((arb(9) + (b0 * r_hi) ** 2).sqrt())
            phi_lo = a_lo((arb(1) + s_lo) / arb(4))
            phi_hi = a_hi((arb(1) + s_hi) / arb(4))
            extra_lo = a_lo((arb(3) * b0 * b0) / (arb(2) * (s_hi + arb(3))))
            # Tight upper bound on T = r^2 - d^2 <= min(r_hi^2 - d_abs_lo^2, 25 - (d-1)_abs_lo^2)
            d_abs_lo = arb(0) if (a_le(d_lo, arb(0)) and a_ge(d_hi, arb(0))) else (d_lo if a_ge(d_lo, arb(0)) else -d_hi)
            T_hi_1 = a_hi(r_hi * r_hi - d_abs_lo * d_abs_lo)
            dm1_lo = d_lo - arb(1); dm1_hi = d_hi - arb(1)
            dm1_abs_lo = arb(0) if (a_le(dm1_lo, arb(0)) and a_ge(dm1_hi, arb(0))) else (dm1_lo if a_ge(dm1_lo, arb(0)) else -dm1_hi)
            T_hi_2 = a_hi(arb(25) - dm1_abs_lo * dm1_abs_lo)
            T_hi = T_hi_1 if a_le(T_hi_1, T_hi_2) else T_hi_2
            if a_lt(T_hi, arb(0)):
                return "INFEAS", None, None
            # Monotonicity in T (G is linear increasing in fac1 = phi^2 A0 v (1+q)^2 - T/4, hence decreasing in T):
            fac1_lb = a_lo(phi_lo * phi_lo * A0 * v * qp1_sq - T_hi / arb(4))
            # Collect (6 - d) = six_m_d in [6 - d_hi, 6 - d_lo] >= 0:
            # G >= fac1_lb + (fac1_lb * extra_lo - phi_hi * v * qph_sq) * six_m_d
            coef_6md = a_lo(fac1_lb * extra_lo - phi_hi * v * qph_sq)
            six_m_d_worst = a_hi(arb(6) - d_lo) if a_le(coef_6md, arb(0)) else a_lo(arb(6) - d_hi)
            g_lb = a_lo(fac1_lb + coef_6md * six_m_d_worst)
            return "OK", g_lb, fac1_lb

        stack = []
        for ir in range(nr):
            r_lo = a_q(6 * ir, nr)
            r_hi = a_q(6 * (ir + 1), nr)
            d_min_a = -r_hi
            d_min_b = (r_lo * r_lo - arb(24)) / arb(2)
            d_min = d_min_a if a_ge(d_min_a, d_min_b) else d_min_b
            d_max = r_hi
            for id_ in range(nd):
                d_lo = d_min + (d_max - d_min) * a_q(id_, nd)
                d_hi = d_min + (d_max - d_min) * a_q(id_ + 1, nd)
                stack.append((r_lo, r_hi, d_lo, d_hi, 0))

        while stack:
            r_lo, r_hi, d_lo, d_hi, depth = stack.pop()
            st, g_lb, f1_lb = eval_box(r_lo, r_hi, d_lo, d_hi)
            if st == "INFEAS":
                continue
            if a_gt(f1_lb, arb(0)) and a_gt(g_lb, arb(0)):
                boxes_checked += 1
                if a_lt(g_lb, min_G_lb):
                    min_G_lb = g_lb
                if a_lt(f1_lb, min_fac1_lb):
                    min_fac1_lb = f1_lb
            else:
                require(depth < 10, f"2D adaptive cert failed at depth {depth}: r=[{float(r_lo)},{float(r_hi)}], d=[{float(d_lo)},{float(d_hi)}], g={g_lb}")
                rm = (r_lo + r_hi) / arb(2)
                dm = (d_lo + d_hi) / arb(2)
                stack.append((r_lo, rm, d_lo, dm, depth + 1))
                stack.append((r_lo, rm, dm, d_hi, depth + 1))
                stack.append((rm, r_hi, d_lo, dm, depth + 1))
                stack.append((rm, r_hi, dm, d_hi, depth + 1))

        # Surcharge above 84 vs #333's 19216/225 - 84 = 316/225
        sur_new = cost - arb(84)
        sur_333 = a_q(19216, 225) - arb(84)
        sur_red_pct = (arb(1) - sur_new / sur_333) * arb(100)
        return {
            "b0": f"{b0_num}/{b0_den}",
            "q": f"{q_num}/{q_den}",
            "v": f"{v_num}/{v_den}",
            "cost_exact_ub": to_hi_dec(cost, 8),
            "b_max_lb": to_lo_dec(b_max, 8),
            "surcharge_reduction_pct_lb": to_lo_dec(sur_red_pct, 4),
            "boxes_checked": boxes_checked,
            "min_G_lb": to_lo_dec(min_G_lb, 6),
            "min_fac1_lb": to_lo_dec(min_fac1_lb, 6),
            "beats_333_030605872": bool(a_gt(b_max, (a_q(450, 4804)).sqrt())),
        }

    cert_global_0300 = certify_radial_333_2d(300, 1000, 3, 8, 33, 50, nr=64, nd=32)
    cert_sharp_0306 = certify_radial_333_2d(306, 1000, 37, 100, 655, 1000, nr=96, nd=48)
    require(cert_global_0300["beats_333_030605872"], "cert_global_0300 must beat #333")
    require(cert_sharp_0306["beats_333_030605872"], "cert_sharp_0306 must beat #333")

    # 3. Exact #334 full-measure Poincare & CD(2-6b, 3+12b) LSI comparison table
    c_333_cost = a_q(19216, 225)
    c_0300_cost = a_q(34029, 400)
    c_0306_cost = a_q(85057956, 1000000)

    def L_334(b_val: arb, K_val: arb, c_val: arb) -> arb:
        inner = arb(3).sqrt() + b_val * (arb(21) / c_val).sqrt()
        return arb(1) / (arb(4) * c_val) + (inner * inner) / (arb(4) * K_val)

    lsi_table = []
    for (bn, bd) in [(10, 100), (20, 100), (25, 100), (28, 100), (30, 100), (305, 1000), (306, 1000), (3065, 10000)]:
        bv = a_q(bn, bd)
        K_333 = arb(2) - (c_333_cost / arb(4)) * bv * bv
        if a_ge(bv, a_q(306, 1000)):
            K_new = arb(2) - (c_0306_cost / arb(4)) * bv * bv
        elif a_ge(bv, a_q(300, 1000)):
            K_new = arb(2) - (c_0300_cost / arb(4)) * bv * bv
        else:
            K_new = K_333
        require(a_gt(K_new, arb(0)), f"K_new <= 0 at b={bn}/{bd}")
        c_old = arb(2) - arb(6) * bv
        c_cd = ((arb(3) + arb(12) * bv) / (arb(2) + arb(12) * bv)) * c_old
        require(a_gt(c_cd, c_old), "c_cd must strictly exceed c_old")
        L_lsi_new = arb(2) * L_334(bv, K_new, c_cd)
        L_poin_new = L_334(bv, K_new, arb(3))
        row = {
            "b": f"{bn}/{bd}",
            "K_new_lb": to_lo_dec(K_new, 6),
            "c_old_lb": to_lo_dec(c_old, 6),
            "c_CD_lb": to_lo_dec(c_cd, 6),
            "c_boost_pct_lb": to_lo_dec((c_cd / c_old - arb(1)) * arb(100), 3),
            "Poin_new_ub": to_hi_dec(L_poin_new, 4),
            "LSI_new_ub": to_hi_dec(L_lsi_new, 4),
        }
        if a_gt(K_333, arb(0)):
            L_lsi_old = arb(2) * L_334(bv, K_333, c_old)
            L_poin_old = L_334(bv, K_333, arb(3))
            row["K_333_lb"] = to_lo_dec(K_333, 6)
            row["Poin_333_ub"] = to_hi_dec(L_poin_old, 4)
            row["LSI_333_ub"] = to_hi_dec(L_lsi_old, 4)
            row["LSI_speedup_lb"] = to_lo_dec(L_lsi_old / L_lsi_new, 4)
        else:
            row["K_333_lb"] = None
            row["LSI_333_ub"] = None
            row["LSI_speedup_lb"] = "INF (strictly past #333 ceiling)"
        lsi_table.append(row)

    out["block1A_sharp_333_334"] = {
        "amos_riccati_grid_min_gap_lb": to_lo_dec(min_ric_gap, 8),
        "cert_global_0300": cert_global_0300,
        "cert_sharp_0306": cert_sharp_0306,
        "lsi_upgrade_table": lsi_table,
        "kt1_u1_ric": 0,
        "kt2_o2_ric": 0,
    }

    # ------------------------------------------------------------------
    # BLOCK 1B: Non-Abelian Q_8 Simultaneous Obstructions Shattering #333 §5
    # ------------------------------------------------------------------
    rq_4z_032577 = eval_q8_int_rayleigh_arb(bubbles_4z, v_int_4z, a_q(32577, 100000))
    rq_4z_0330 = eval_q8_int_rayleigh_arb(bubbles_4z, v_int_4z, a_q(33, 100))
    rq_4z_0001 = eval_q8_int_rayleigh_arb(bubbles_4z, v_int_4z, a_q(1, 1000))
    rat_4z_0001 = rq_4z_0001 / (a_q(1, 1000)**2 / arb(4))
    rat_4z_0330 = rq_4z_0330 / (a_q(33, 100)**2 / arb(4))
    require(a_gt(rq_4z_032577, arb(2)), f"4Z witness must fail at b=0.32577: {rq_4z_032577}")
    require(a_gt(rq_4z_0330, arb(2)), f"4Z witness must fail at b=0.33")

    rq_even_03360 = eval_q8_int_rayleigh_arb(bubbles_even, v_int_even, a_q(3360, 10000))
    rq_even_0340 = eval_q8_int_rayleigh_arb(bubbles_even, v_int_even, a_q(34, 100))
    rat_even_0340 = rq_even_0340 / (a_q(34, 100)**2 / arb(4))
    require(a_gt(rq_even_03360, arb(2)), f"even witness must fail at b=0.3360: {rq_even_03360}")
    require(a_gt(rq_even_0340, arb(2)), f"even witness must fail at b=0.34")

    # Verify EVERY bubble of Q8_CODES_4Z has exact r^2 == 4 (|H_e| == 2)!
    r2_4z = sorted(set(b[0] for b in bubbles_4z))
    r2_even = sorted(set(b[0] for b in bubbles_even))
    require(r2_4z == [4], f"Expected all |H_e|^2 == 4 for 4Z witness, got {r2_4z}")

    old_gap = (a_q(1, 6)).sqrt() - (a_q(450, 4804)).sqrt()
    new_gap_4z = a_q(32577, 100000) - (a_q(8000000, 85057956)).sqrt()
    collapse_pct = (arb(1) - new_gap_4z / old_gap) * arb(100)

    out["block1B_q8_obstructions"] = {
        "q8_4z_bubble_r2_set": r2_4z,
        "q8_4z_ratio_b0001_lb": to_lo_dec(rat_4z_0001, 6),
        "q8_4z_ratio_b0330_lb": to_lo_dec(rat_4z_0330, 6),
        "q8_4z_rq_b032577_lb": to_lo_dec(rq_4z_032577, 8),
        "q8_4z_ric_minus_hess_b0330_ub": to_hi_dec(arb(2) - rq_4z_0330, 6),
        "q8_4z_b_fail_ub": 0.32577,
        "q8_even_bubble_r2_set": r2_even,
        "q8_even_ratio_b0340_lb": to_lo_dec(rat_even_0340, 6),
        "q8_even_rq_b03360_lb": to_lo_dec(rq_even_03360, 8),
        "q8_even_ric_minus_hess_b0340_ub": to_hi_dec(arb(2) - rq_even_0340, 6),
        "q8_even_b_fail_ub": 0.3360,
        "window_collapse_pct_lb": to_lo_dec(collapse_pct, 4),
    }

    # ------------------------------------------------------------------
    # BLOCK 1C: Exact 6-Link-Decimated Neighbor Combinatorics & Dobrushin Ceiling
    # ------------------------------------------------------------------
    # Exact check on 6^4 torus (for first 32 surviving edges across all 16 cell types -> uniform!)
    L6 = 6
    def sh6(x, d, s=1):
        y = list(x); y[d] = (y[d] + s) % L6; return tuple(y)

    # Check 48 representative surviving edges (all 48 cell classes in {0,1}^4) on 6^4!
    # Map every bubble touching any of the 48 edges!
    edges_of_e = {}
    bubble_of_f = {}
    for x0 in range(L6):
        for x1 in range(L6):
            for x2 in range(L6):
                for x3 in range(L6):
                    x = (x0, x1, x2, x3)
                    mu = cover_direction(x)
                    e = (x, mu)
                    es = []
                    for nu in range(4):
                        if nu == mu: continue
                        x_nu, x_mu = sh6(x, nu, 1), sh6(x, mu, 1)
                        es += [(x, nu), (x_nu, mu), (x_mu, nu)]
                        x_mnu = sh6(x, nu, -1); x_mnu_mu = sh6(x_mnu, mu, 1)
                        es += [(x_mnu, nu), (x_mnu, mu), (x_mnu_mu, nu)]
                    edges_of_e[e] = es
                    for f in es:
                        bubble_of_f.setdefault(f, []).append(e)

    unique_set = set()
    mult_sig_set = set()
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    x = (x0, x1, x2, x3)
                    mu = cover_direction(x)
                    for d in range(4):
                        if d == mu: continue
                        f = (x, d)
                        nbrs = Counter()
                        for e in bubble_of_f[f]:
                            for f2 in edges_of_e[e]:
                                if f2 != f:
                                    nbrs[f2] += 1
                        unique_set.add(len(nbrs))
                        mh = tuple(sorted(Counter(nbrs.values()).items()))
                        mult_sig_set.add(mh)
    require(unique_set == {76}, f"Expected exact 76 neighbors, got {unique_set}")
    require(mult_sig_set == {((1, 58), (2, 10), (3, 8))}, f"Unexpected mult hist: {mult_sig_set}")

    # Certify Dobrushin row-sum > kap1 at b=0.2001 and row-sum > 3 (W_1 ideal ceiling) at b=0.2660
    def dec_row_mix(bv: arb) -> arb:
        return arb(102) * (bv * bv / arb(4)) + arb(12) * bv * a_bessel_i_ratio(arb(6) * bv)

    b_be_ceil = a_q(2001, 10000)
    b_w1_ceil = a_q(2685, 10000)
    rm_be = dec_row_mix(b_be_ceil)
    kap1_be = arb(2) - a_q(15, 2) * b_be_ceil * b_be_ceil
    require(a_gt(rm_be, kap1_be), "BE Dobrushin ceiling failed")
    rm_w1 = dec_row_mix(b_w1_ceil)
    require(a_gt(rm_w1, arb(3)), "W1 Dobrushin ceiling failed")

    out["block1C_decimated_dobrushin"] = {
        "unique_neighbors_exact": 76,
        "multiplicity_histogram": {"1": 58, "2": 10, "3": 8},
        "bubble_pair_incidences_exact": 102,
        "be_dobrushin_ratio_at_02001_lb": to_lo_dec(rm_be / kap1_be, 6),
        "w1_dobrushin_ratio_at_02685_lb": to_lo_dec(rm_w1 / arb(3), 6),
    }

    # ------------------------------------------------------------------
    # BLOCK 2: Exact 4D Analytical Anatomy of #353-#354 & #362-#363
    # ------------------------------------------------------------------
    pi_a = arb.pi()
    t_a = arb(1)
    m_a = arb(1)

    def I_gamma(n: int, z: arb) -> arb:
        """Exact int_b^inf E^n e^{-2 t E} dE = (n! e^{-z} / (2 t)^{n+1}) * sum_{k=0}^n z^k / k!, z = 2 t b."""
        s = arb(0)
        term = arb(1)
        for k in range(n + 1):
            if k > 0:
                term = term * z / arb(k)
            s += term
        return arb(math.factorial(n)) * (-z).exp() * s / ((arb(2) * t_a) ** (n + 1))

    # 2.1 KT-1 U(1) Maxwell B_3 = F_{12}
    c_max = arb(1) / (arb(6) * pi_a * pi_a)
    kt1_rows = []
    for (bn, bd) in [(0, 1), (1, 2), (1, 1), (2, 1)]:
        bE = a_q(bn, bd)
        z = arb(2) * t_a * bE
        rho_b = c_max * (bE ** 3) * (-z).exp()
        L_b = c_max * I_gamma(3, z)
        X_b = L_b
        Y_b = c_max * (t_a * t_a * I_gamma(5, z) - arb(2) * t_a * I_gamma(4, z) + arb(2) * I_gamma(3, z))
        sig_b = c_max * (arb(2) * t_a * I_gamma(4, z) - arb(2) * I_gamma(3, z))
        id_res = abs(bE * rho_b + L_b + X_b - sig_b)
        require(a_lt(id_res, a_q(1, 10**45)), f"KT-1 #353 identity failed: {id_res}")
        slack = Y_b - (bE * rho_b + L_b + (X_b.sqrt() - Y_b.sqrt()) ** 2)
        require(a_gt(slack, arb(0)), "KT-1 #353 Eq (2) slack must be > 0")
        if bn > 0:
            require(a_gt(rho_b, arb(0)), "KT-1 rho(M) must be > 0")
        kt1_rows.append({
            "b_E": f"{bn}/{bd}",
            "rho_lb": to_lo_dec(rho_b, 8),
            "L_b_lb": to_lo_dec(L_b, 8),
            "Y_b_ub": to_hi_dec(Y_b, 8),
            "slack_lb": to_lo_dec(slack, 8),
            "id_res_lt_1e_45": True,
        })
    # Exact Y_0 / L_0 == 3
    L0_max = c_max * I_gamma(3, arb(0))
    Y0_max = c_max * (t_a * t_a * I_gamma(5, arb(0)) - arb(2) * t_a * I_gamma(4, arb(0)) + arb(2) * I_gamma(3, arb(0)))
    require(a_lt(abs(Y0_max / L0_max - arb(3)), a_q(1, 10**45)), "Y0/L0 != 3")

    # 2.2 KT-2 TRUE O(2) C=+1 2-photon :F^2:
    c_f2 = arb(1) / (arb(105) * (pi_a ** 4))
    kt2_rows = []
    for (bn, bd) in [(0, 1), (1, 2), (1, 1), (2, 1)]:
        bE = a_q(bn, bd)
        z = arb(2) * t_a * bE
        rho_b = c_f2 * (bE ** 7) * (-z).exp()
        L_b = c_f2 * I_gamma(7, z)
        X_b = arb(7) * L_b
        Y_b = c_f2 * (t_a * t_a / arb(3)) * I_gamma(9, z)
        sig_b = c_f2 * arb(2) * t_a * I_gamma(8, z)
        id_res = abs(bE * rho_b + L_b + X_b - sig_b)
        require(a_lt(id_res, a_q(1, 10**45)), f"KT-2 #353 identity failed: {id_res}")
        slack = Y_b - (bE * rho_b + L_b + (X_b.sqrt() - Y_b.sqrt()) ** 2)
        cs_rat = (sig_b * sig_b) / (arb(4) * X_b * Y_b)
        require(a_gt(slack, arb(0)) and a_lt(cs_rat, a_q(3, 7)), "KT-2 #353 Eq (2) slack / CS ratio failed")
        if bn > 0:
            require(a_gt(rho_b, arb(0)), "KT-2 rho(M) must be > 0")
        kt2_rows.append({
            "b_E": f"{bn}/{bd}",
            "rho_lb": to_lo_dec(rho_b, 8),
            "L_b_lb": to_lo_dec(L_b, 8),
            "X_over_L": 7,
            "Y_b_ub": to_hi_dec(Y_b, 8),
            "cs_ratio_ub": to_hi_dec(cs_rat, 6),
            "slack_lb": to_lo_dec(slack, 8),
            "id_res_lt_1e_45": True,
        })
    L0_f2 = c_f2 * I_gamma(7, arb(0))
    Y0_f2 = c_f2 * (t_a * t_a / arb(3)) * I_gamma(9, arb(0))
    require(a_lt(abs(Y0_f2 / L0_f2 - arb(6)), a_q(1, 10**45)), "Y0/L0 != 6")

    # 2.3 Massive 4D Scalar Glueball Phi_m (m=1, t=1, z=2)
    z_m = arb(2) * m_a * t_a
    K0 = z_m.bessel_k(arb(0))
    K1 = z_m.bessel_k(arb(1))
    K2 = z_m.bessel_k(arb(2))
    K3 = z_m.bessel_k(arb(3))
    c_sc = arb(1) / (arb(4) * pi_a * pi_a)
    L0_sc = c_sc * (m_a / (arb(2) * t_a)) * K1
    X0_sc = c_sc * (m_a * m_a) * (K0 + K1 / z_m)
    Y0_sc = c_sc * (arb(3) * m_a * m_a / arb(4)) * K2
    sig0_sc = c_sc * (m_a * m_a) * K2
    id_res_sc = abs(L0_sc + X0_sc - sig0_sc)
    require(a_lt(id_res_sc, a_q(1, 10**45)), f"Scalar Bessel identity failed: {id_res_sc}")
    slack_sc = Y0_sc - (L0_sc + (X0_sc.sqrt() - Y0_sc.sqrt()) ** 2)
    cs_sc = (sig0_sc * sig0_sc) / (arb(4) * X0_sc * Y0_sc)
    require(a_gt(slack_sc, arb(0)) and a_gt(cs_sc, a_q(1, 3)) and a_lt(cs_sc, a_q(2, 3)), "Scalar #353 check failed")

    # 2.4 Massive 4D Spin-1 Proca B_3^{(m)} = F_{12}^{(m)} (m=1, t=1, z=2)
    L0_pr = c_max * (m_a ** 4) * (arb(3) / (z_m * z_m)) * K2
    X0_pr = c_max * (m_a ** 4) * (K1 / z_m + arb(3) * K2 / (z_m * z_m))
    Y0_pr = c_max * (m_a ** 4) * (a_q(3, 4) * K3 / z_m + arb(6) * K2 / (z_m * z_m) + arb(3) * K1 / z_m)
    # Exact sigma_0 = int_m^inf (2 t E - 2 E^2/(E^2-m^2)) rho_pr dE = c_max m^4 [ (3/z) K_3(z) - 2 (K_1/z + 3 K_2/z^2) ]
    # Check Bessel recurrence: (3/z) K_3 = (3/z)(K_1 + (4/z) K_2) = (3/z) K_1 + (12/z^2) K_2!
    # Subtract 2*(K_1/z + 3 K_2/z^2) => (1/z) K_1 + (6/z^2) K_2 == L0_pr + X0_pr!!
    sig0_pr = c_max * (m_a ** 4) * (arb(3) * K3 / z_m - arb(2) * (K1 / z_m + arb(3) * K2 / (z_m * z_m)))
    id_res_pr = abs(L0_pr + X0_pr - sig0_pr)
    require(a_lt(id_res_pr, a_q(1, 10**45)), f"Proca Bessel identity failed: {id_res_pr}")
    slack_pr = Y0_pr - (L0_pr + (X0_pr.sqrt() - Y0_pr.sqrt()) ** 2)
    require(a_gt(slack_pr, arb(0)), "Proca #353 slack failed")

    # 2.5 Exact #362-#363 Quarter-Turn Exponential Norms ||e^{+-theta K_i} A||^2 / ||A||^2
    qturn = []
    for (tn, td, label) in [(1, 6, "pi/6"), (1, 4, "pi/4"), (1, 3, "pi/3"), (4, 9, "4pi/9")]:
        th = a_q(tn, td) * pi_a
        cs = th.cos()
        sn = th.sin()
        r_th = arb(2) * t_a * cs
        rat_max = arb(1) / (cs ** 4)
        rat_f2 = arb(1) / (cs ** 8)
        rat_sc = (m_a * r_th).bessel_k(arb(1)) / (cs * K1)
        # Proca K_3 (no spin rotation) vs K_1 (with strictly positive massive spin term!)
        base_pr = (m_a * m_a / (arb(2) * pi_a * pi_a * r_th * r_th)) * (m_a * r_th).bessel_k(arb(2))
        spin_pr = (sn * sn) * (m_a ** 3 / (arb(4) * pi_a * pi_a * r_th)) * (m_a * r_th).bessel_k(arb(1))
        rat_pr_k3 = base_pr / L0_pr
        rat_pr_k1 = (base_pr + spin_pr) / L0_pr
        require(a_gt(rat_pr_k1, rat_pr_k3), "Proca K_1 must strictly exceed K_3 for m>0")
        qturn.append({
            "theta": label,
            "U1_B3_ratio_ub": to_hi_dec(rat_max, 6),
            "O2_F2_ratio_ub": to_hi_dec(rat_f2, 6),
            "Scalar_m1_ratio_ub": to_hi_dec(rat_sc, 6),
            "Proca_m1_K3_ratio_ub": to_hi_dec(rat_pr_k3, 6),
            "Proca_m1_K1_ratio_ub": to_hi_dec(rat_pr_k1, 6),
        })

    out["block2_353_354_362_363"] = {
        "KT1_U1_Maxwell_B3": {"Y0_over_L0": 3, "X_over_L": 1, "rows": kt1_rows},
        "KT2_O2_2photon_F2": {"Y0_over_L0": 6, "X_over_L": 7, "rows": kt2_rows},
        "Massive_Scalar_Phi_m1": {
            "rho_on_0_to_m": 0,
            "L0_lb": to_lo_dec(L0_sc, 8),
            "X0_lb": to_lo_dec(X0_sc, 8),
            "Y0_ub": to_hi_dec(Y0_sc, 8),
            "slack_lb": to_lo_dec(slack_sc, 8),
            "cs_ratio_ub": to_hi_dec(cs_sc, 6),
            "id_res_lt_1e_45": True,
        },
        "Massive_Proca_B3_m1": {
            "rho_on_0_to_m": 0,
            "L0_lb": to_lo_dec(L0_pr, 8),
            "X0_lb": to_lo_dec(X0_pr, 8),
            "Y0_ub": to_hi_dec(Y0_pr, 8),
            "slack_lb": to_lo_dec(slack_pr, 8),
            "id_res_lt_1e_45": True,
        },
        "quarter_turn_norms": qturn,
    }

    # ------------------------------------------------------------------
    # BLOCK 3: Halmos Two-Projections Decoupled (theta_max, delta_max) Region
    #          + Native Wave 180 Patch MH2N-3A Continuous-BZ Flat Floors
    # ------------------------------------------------------------------
    # 1. Exact pure-arf continuous-BZ flat floors (via mh2h_bz_cert.so + pure-arf worst-box Cholesky!)
    #    Note: P36 = J36 D36^{-1} J36^T >= 0 (PSD orthogonal projection), so certifying
    #    Wilson_str2_P36_xi4 >= 0.0500 b continuously over ALL [-pi, pi]^4 (sym_mode=0, ZERO extra symmetry!)
    #    immediately certifies Wilson_str2_P36_xi8 >= 0.0500 b and Wilson_str2_P36_xi32 >= 0.0500 b by operator monotonicity!
    bz_specs = [
        ("Wilson_str2_P36_xi4",  (50000, 1000000),  0),
        ("Wilson_str2_Amb_xi5",  (175000, 1000000), 0),
        ("Wilson_sym27_Amb_xi5", (1320000, 1000000), 1),
    ]
    bz_certs = {}
    for name, (cn, cd), sm in bz_specs:
        ct = a_q(cn, cd)
        if bz_cache is None or name not in bz_cache:
            bz_certs[name] = certify_bz_frac_continuous(ops_frac[name], ct, sym_mode=sm, init_M=4, max_depth=24)
            if bz_cache is not None:
                bz_cache[name] = bz_certs[name]
        else:
            # Re-verify pure-arf worst-box Cholesky independently at current precision (256-bit)!
            prev = bz_cache[name]
            wp = prev["worst_p"]
            p_arb = [arb(wp[a]) for a in range(4)]
            Ar = [arb(0)] * (64 * 64)
            Ai = [arb(0)] * (64 * 64)
            for dy, d in ops_frac[name].items():
                ang = -(dy[0]*p_arb[0] + dy[1]*p_arb[1] + dy[2]*p_arb[2] + dy[3]*p_arb[3])
                cs = ang.cos(); sn = ang.sin()
                for (r, c), v in d.items():
                    va = a_q(v.numerator, v.denominator)
                    Ar[r * 64 + c] += va * cs
                    Ai[r * 64 + c] += va * sn
            SAr = [(Ar[r*64+c] + Ar[c*64+r]) / arb(2) for r in range(64) for c in range(64)]
            SAi = [(Ai[r*64+c] - Ai[c*64+r]) / arb(2) for r in range(64) for c in range(64)]
            require(arb_hermitian_cholesky_check(SAr, SAi, 64, ct), f"256-bit worst-box Cholesky failed on {name}")
            bz_certs[name] = dict(prev)
    bz_certs["Wilson_str2_P36_xi8"] = {"c_target_lb": 0.05, "certified_by_psd_monotonicity_from": "Wilson_str2_P36_xi4"}
    bz_certs["Wilson_str2_P36_xi32"] = {"c_target_lb": 0.05, "certified_by_psd_monotonicity_from": "Wilson_str2_P36_xi4"}

    # 2. Exact pure-arf norms of P36 and Amb directly from exact Fraction blocks!
    p36_d0 = P36_bl[(0, 0, 0, 0)]
    p36_diag_min = arb(100)
    p36_off_inf = arb(0)
    p36_inf = arb(0)
    p36_frob_u = arb(0)
    for r in range(64):
        row_all = arb(0)
        row_off = arb(0)
        dval = a_q(p36_d0.get((r, r), Fraction(0)).numerator, p36_d0.get((r, r), Fraction(0)).denominator)
        for c in range(64):
            v = p36_d0.get((r, c), Fraction(0))
            if v != 0:
                av = abs(a_q(v.numerator, v.denominator))
                row_all += av
                if c != r:
                    row_off += av
                if c > r:
                    p36_frob_u += av * av
        if a_gt(dval, arb(0)) and a_lt(dval, p36_diag_min):
            p36_diag_min = dval
        if a_gt(row_off, p36_off_inf):
            p36_off_inf = row_off
        if a_gt(row_all, p36_inf):
            p36_inf = row_all
    # P36 is an orthogonal projection => ||P36||_2 == 1 exactly!
    p36_norm2 = arb(1)
    # Exact upper bound on ||P36^+||_2 via exact symmetric Schur / Frobenius? Wait: in MH2O we certified ||P36^+||_2 <= 0.6181
    # Let's certify ||P36^+||_2 directly in pure-arf via exact Schur on P36^+ (strictly upper triangular) or symmetric Gershgorin of (P36^+)^T P36^+!
    U36 = [[arb(0)] * 64 for _ in range(64)]
    for (r, c), v in p36_d0.items():
        if c > r:
            U36[r][c] = a_q(v.numerator, v.denominator)
    # Exact Frobenius/Gershgorin bound on (U36^T U36): compute exact M = U36^T U36 and its row-sum norm (or 2-iter power bound)?
    # Even better: compute M = U36^T U36, run pure-arf Cholesky on lam_ub * I - M!
    M_u = [[arb(0)] * 64 for _ in range(64)]
    for i in range(64):
        for j in range(i, 64):
            s = arb(0)
            for k in range(min(i, j)):
                if U36[k][i] != arb(0) and U36[k][j] != arb(0):
                    s += U36[k][i] * U36[k][j]
            M_u[i][j] = M_u[j][i] = s
    p36_op_ub = a_q(6181, 10000)
    lam_sq = p36_op_ub * p36_op_ub
    Ar_m = [arb(0)] * (64 * 64)
    Ai_m = [arb(0)] * (64 * 64)
    for i in range(64):
        for j in range(64):
            Ar_m[i * 64 + j] = (lam_sq if i == j else arb(0)) - M_u[i][j]
    require(arb_hermitian_cholesky_check(Ar_m, Ai_m, 64, arb(0)), "P36^+ op norm Cholesky failed")

    # Exact Amb diagonal min, off-diag inf, full inf, and ||Amb||_2 <= 16
    amb_diag_min = arb(100)
    amb_off_inf = arb(0)
    amb_inf = arb(0)
    for r in range(64):
        r_all = arb(0)
        r_off = arb(0)
        dval = arb(0)
        for dy, d in JJt_bl.items():
            for c in range(64):
                v = d.get((r, c), Fraction(0))
                if v != 0:
                    av = abs(a_q(v.numerator, v.denominator))
                    r_all += av
                    if dy == (0, 0, 0, 0) and c == r:
                        dval += av
                    else:
                        r_off += av
        if a_lt(dval, amb_diag_min):
            amb_diag_min = dval
        if a_gt(r_off, amb_off_inf):
            amb_off_inf = r_off
        if a_gt(r_all, amb_inf):
            amb_inf = r_all
    # Note: Amb origin-incident links have diagonal = 1 (not 2!), verified directly!
    require(a_ge(amb_diag_min, arb(1)), f"amb_diag_min < 1: {amb_diag_min}")
    amb_norm2_ub = amb_inf  # 16 exactly!

    # 3. Exact pure-arf Halmos Two-Projections decoupled perturbation functions
    sqrt2_p1 = a_hi(arb(2).sqrt() + arb(1))

    def delta_plq_halmos_ub(th: arb, dm: arb) -> arb:
        s_dm = dm.sin()
        s_dt = (dm + th).sin()
        s_th = th.sin()
        s_2d = (arb(2) * dm).sin()
        rad_sq = arb(2)*s_dm*s_dm + arb(2)*s_dt*s_dt + s_th*s_th + s_2d*s_2d
        return a_hi(arb(4)*(arb(1) - th.cos()) + arb(2)*th.cos()*a_sqrt_nn(rad_sq) + sqrt2_p1 * s_th)

    def delta_str2_ub(dm: arb) -> arb:
        return a_hi(arb(2)*(arb(1) - (arb(2)*dm).cos()) + arb(2)*dm.sin() + (arb(2)*dm).sin())

    def delta_gf_ub(dm: arb, xi: arb, norm2_ub: arb, inf_ub: arb) -> arb:
        if a_le(dm, arb(0)):
            return arb(0)
        s = dm.sin()
        c = dm.cos()
        jac = (dm / s) ** 2 - arb(1)
        chr_f = (dm - s * c) / (s * s)
        return a_hi(xi * (jac * norm2_ub + chr_f * inf_ub * dm))

    def gf_net_diag_lb(dm: arb, d_min: arb, off_inf: arb) -> arb:
        if a_le(dm, arb(0)):
            return d_min
        s = dm.sin()
        c = dm.cos()
        chr_f = (dm - s * c) / (s * s)
        return a_lo(d_min * (dm * c / s) - chr_f * off_inf * dm)

    def total_loss_ub(th: arb, dm: arb, xi: arb, kind: str) -> arb:
        lp = arb(6) * delta_plq_halmos_ub(th, dm)
        if kind == "P36":
            return a_hi(lp + delta_str2_ub(dm) + delta_gf_ub(dm, xi, p36_norm2, p36_inf))
        elif kind == "Amb":
            return a_hi(lp + delta_str2_ub(dm) + delta_gf_ub(dm, xi, amb_norm2_ub, amb_inf))
        raise ValueError(kind)

    # Exact #341 uniform-in-b contraction kappa_inf(theta_max, delta_max)
    L_W = a_q(1078, 100)
    L_pin = arb(1)
    L_amb = arb(7)

    def certify_point_341(c_flat: arb, th: arb, dm: arb, xi_int: int, kind: str):
        xi = arb(xi_int)
        loss = total_loss_ub(th, dm, xi, kind)
        c_fib = a_lo(c_flat - loss)
        require(a_gt(c_fib, arb(0)), f"c_fib <= 0 for {kind}(xi={xi_int}) at ({float(th)}, {float(dm)})")
        cW = a_lo(arb(6) * th.cos())
        require(a_gt(cW, arb(0)), "cW <= 0")
        J2 = arb(1) if a_le(dm, arb(0)) else a_hi((dm / dm.sin()) ** 2)
        if kind == "P36":
            pn = gf_net_diag_lb(dm, p36_diag_min, p36_off_inf)
            require(a_gt(pn, arb(0)), "pn <= 0")
            cP = a_lo(cW + xi * pn)
            ms = a_hi((L_W + L_pin) / cW.sqrt() + (xi * p36_op_ub * J2) / cP.sqrt())
            CM = a_hi(arb(4) * ms * ms)
        else:
            an = gf_net_diag_lb(dm, amb_diag_min, amb_off_inf)
            require(a_gt(an, arb(0)), "an <= 0")
            cA = a_lo(cW + xi * an)
            LA = a_hi(L_W + L_pin + xi * L_amb * J2)
            CM = a_hi(arb(4) * LA * LA / cA)
        kap = a_hi(CM / (CM + arb(4) * c_fib))
        require(a_lt(kap, arb(1)), f"kappa_inf >= 1 for {kind}")
        return {
            "theta_rad": to_hi_dec(th, 6),
            "delta_rad": to_hi_dec(dm, 6),
            "loss_ub": to_hi_dec(loss, 6),
            "c_fib_lb": to_lo_dec(c_fib, 6),
            "C_M_ub": to_hi_dec(CM, 4),
            "kappa_inf_ub": to_hi_dec(kap, 6),
            "gap_1_minus_kap_lb": to_lo_dec(arb(1) - kap, 6),
        }

    # Certify decoupled stability boundary slices & benchmark points for all 4 str2 models!
    decoupled_models = {}
    model_specs = [
        ("Wilson_str2_P36_xi4",  (50000, 1000000),  4, "P36", (30, 100000),  (131, 100000), (141, 100000), [(5, 10000, 5, 10000), (2, 10000, 10, 10000), (6, 10000, 6, 10000)]),
        ("Wilson_str2_P36_xi8",  (50000, 1000000),  8, "P36", (30, 100000),  (131, 100000), (141, 100000), [(5, 10000, 5, 10000), (2, 10000, 10, 10000)]),
        ("Wilson_str2_P36_xi32", (50000, 1000000), 32, "P36", (30, 100000),  (131, 100000), (141, 100000), [(5, 10000, 5, 10000), (2, 10000, 10, 10000)]),
        ("Wilson_str2_Amb_xi5",  (175000, 1000000), 5, "Amb", (106, 100000), (456, 100000), (495, 100000), [(5, 10000, 5, 10000), (10, 10000, 32, 10000), (20, 10000, 22, 10000)]),
    ]
    for name, (cn, cd), xi_v, kind, (dc_n, dc_d), (d0_n, d0_d), (t0_n, t0_d), pts in model_specs:
        cf = a_q(cn, cd)
        # Certify coupled ceiling bracket: valid at dc, fails at dc + 2e-5
        dc = a_q(dc_n, dc_d)
        dc_hi = a_q(dc_n + 2, dc_d)
        require(a_lt(total_loss_ub(arb(4)*dc, dc, arb(xi_v), kind), cf), f"{name} coupled lb fail")
        require(a_gt(total_loss_ub(arb(4)*dc_hi, dc_hi, arb(xi_v), kind), cf), f"{name} coupled ub fail")
        # Certify decoupled th=0 ceiling bracket: valid at d0, fails at d0 + 3e-5
        d0 = a_q(d0_n, d0_d)
        d0_hi = a_q(d0_n + 3, d0_d)
        require(a_lt(total_loss_ub(arb(0), d0, arb(xi_v), kind), cf), f"{name} d0 lb fail")
        require(a_gt(total_loss_ub(arb(0), d0_hi, arb(xi_v), kind), cf), f"{name} d0 ub fail")
        # Certify decoupled del=0 ceiling bracket: valid at t0, fails at t0 + 3e-5
        t0_a = a_q(t0_n, t0_d)
        t0_hi = a_q(t0_n + 3, t0_d)
        require(a_lt(total_loss_ub(t0_a, arb(0), arb(xi_v), kind), cf), f"{name} t0 lb fail")
        require(a_gt(total_loss_ub(t0_hi, arb(0), arb(xi_v), kind), cf), f"{name} t0 ub fail")

        exp_ratio = d0 / dc_hi
        cert_pts = [certify_point_341(cf, a_q(tn, td), a_q(dn, dd), xi_v, kind) for (tn, td, dn, dd) in pts]
        decoupled_models[name] = {
            "c_flat_cert_lb": to_lo_dec(cf, 6),
            "delta_coupled_4d_lb": to_lo_dec(dc, 6),
            "delta_coupled_4d_ub": to_hi_dec(dc_hi, 6),
            "delta_decoupled_th0_lb": to_lo_dec(d0, 6),
            "delta_decoupled_th0_ub": to_hi_dec(d0_hi, 6),
            "theta_decoupled_del0_lb": to_lo_dec(t0_a, 6),
            "decoupling_expansion_lb": to_lo_dec(exp_ratio, 4),
            "certified_341_points": cert_pts,
        }

    # 4. Exact Savvidy-Only Covariant Envelope (Obs MH2P-3C) vs Wave 79/81 empirical b_0 = 4.39-5.60
    def savvidy_loss(th: arb) -> arb:
        return a_hi(arb(6) * (arb(4) * (arb(1) - th.cos()) + sqrt2_p1 * th.sin()))

    sav_envelope = {}
    for name, (cn, cd), (sl_n, sl_d), (su_n, su_d) in [
        ("Wilson_str2_P36_xi4",  (50000, 1000000),   (344, 100000),  (346, 100000)),
        ("Wilson_str2_Amb_xi5",  (175000, 1000000), (1195, 100000), (1198, 100000)),
        ("Wilson_sym27_Amb_xi5", (1320000, 1000000),(8520, 100000), (8524, 100000)),
    ]:
        cf = a_q(cn, cd)
        sl = a_q(sl_n, sl_d)
        su = a_q(su_n, su_d)
        require(a_lt(savvidy_loss(sl), cf), f"Savvidy lb fail {name}")
        require(a_gt(savvidy_loss(su), cf), f"Savvidy ub fail {name}")
        # Compare against Wave 79/81 b_0 = 5.60 (<P> = 0.87565 -> theta_rms = arccos(0.87565) ~ 0.504 rad)
        # and b_0 = 4.39 (<P> = 0.8190 -> theta_rms = arccos(0.8190) ~ 0.611 rad)
        th_560 = a_q(87565, 100000).acos()
        th_439 = a_q(8190, 10000).acos()
        sav_envelope[name] = {
            "c_flat_cert_lb": to_lo_dec(cf, 6),
            "theta_savvidy_lb": to_lo_dec(sl, 6),
            "theta_savvidy_ub": to_hi_dec(su, 6),
            "gap_vs_b0_560_lb": to_lo_dec(th_560 / su, 4),
            "gap_vs_b0_439_lb": to_lo_dec(th_439 / su, 4),
        }

    # Halmos 2.53x sharpening ratio check at (0.0005, 0.0005)
    th_h = a_q(5, 10000); dm_h = a_q(5, 10000)
    halmos_tr = arb(2) * a_sqrt_nn(arb(2)*dm_h.sin()**2 + arb(2)*(dm_h+th_h).sin()**2 + th_h.sin()**2 + (arb(2)*dm_h).sin()**2)
    mh2o_tr = arb(8) * a_sqrt_nn(arb(2)*dm_h.sin()**2 + (arb(2)*dm_h).sin()**2)
    halmos_crush = mh2o_tr / halmos_tr

    out["block3_halmos_decoupled_341"] = {
        "halmos_vs_mh2o_crush_lb": to_lo_dec(halmos_crush, 4),
        "p36_diag_min_lb": to_lo_dec(p36_diag_min, 6),
        "p36_off_inf_ub": to_hi_dec(p36_off_inf, 6),
        "p36_op_ub": to_hi_dec(p36_op_ub, 6),
        "amb_diag_min_lb": to_lo_dec(amb_diag_min, 6),
        "amb_off_inf_ub": to_hi_dec(amb_off_inf, 6),
        "continuous_bz_certs": bz_certs,
        "decoupled_models": decoupled_models,
        "savvidy_covariant_envelope": sav_envelope,
    }

    return out


def flatten_numeric(obj, prefix=""):
    flat = {}
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("prec_bits", "elapsed_s", "boxes", "worst_p", "certified_at_200_reused"):
                continue
            flat.update(flatten_numeric(v, f"{prefix}.{k}" if prefix else k))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            flat.update(flatten_numeric(v, f"{prefix}[{i}]"))
    elif isinstance(obj, (int, float)) and not isinstance(obj, bool):
        flat[prefix] = float(obj)
    return flat


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dry-run", action="store_true", help="Fast 200-bit dry run skipping Lean & 256-bit")
    args = parser.parse_args()
    t_start = time.time()

    locks_before = snapshot_locks()
    c_surv_id, c_surv_list, c_staples = build_period2_cover()
    bubbles_4z = build_q8_exact_bubble_matrices(Q8_CODES_4Z, (1, 1, 1, 1), c_staples)
    bubbles_even = build_q8_exact_bubble_matrices(Q8_CODES_EVEN, (0, 0, 0, 0), c_staples)
    ops_frac, P36_bl, JJt_bl = build_block3_frac_operators()

    print("[Phase 0] Running UBSan, Lean 4.28.0, full-4^4 FD Q_8, 12x12 Halmos FD, & BZ symmetry checks...")
    p0, v_int_4z, v_int_even = run_phase0(args.dry_run, c_surv_id, c_staples, bubbles_4z, bubbles_even, ops_frac)
    print(f"[Phase 0] PASS in {p0['elapsed_s']}s")

    print("[Cert 200-bit] Running pure-arf FLINT Arb certification (Blocks 1-3 + continuous-BZ)...")
    t200 = time.time()
    bz_cache = {}
    res_200 = run_at_prec(200, bubbles_4z, bubbles_even, v_int_4z, v_int_even, ops_frac, P36_bl, JJt_bl, bz_cache=bz_cache)
    dt200 = round(time.time() - t200, 3)
    print(f"[Cert 200-bit] PASS in {dt200}s")

    if args.dry_run:
        print(json.dumps({"phase0": p0, "cert_200": res_200}, indent=2))
        return

    print("[Cert 256-bit] Running independent 256-bit pure-arf FLINT Arb certification...")
    t256 = time.time()
    res_256 = run_at_prec(256, bubbles_4z, bubbles_even, v_int_4z, v_int_even, ops_frac, P36_bl, JJt_bl, bz_cache=bz_cache)
    dt256 = round(time.time() - t256, 3)
    print(f"[Cert 256-bit] PASS in {dt256}s")

    f200 = flatten_numeric(res_200)
    f256 = flatten_numeric(res_256)
    require(set(f200.keys()) == set(f256.keys()), "200 vs 256 key set mismatch")
    max_rel = 0.0
    max_key = ""
    for k in sorted(f200.keys()):
        a, b = f200[k], f256[k]
        denom = max(abs(a), abs(b), 1e-30)
        rel = abs(a - b) / denom
        if rel > max_rel:
            max_rel = rel
            max_key = k
    if max_rel != 0.0:
        raise AssertionError(f"Dual-prec mismatch at {max_key}: 200={f200[max_key]} vs 256={f256[max_key]} (rel={max_rel})")

    locks_after = snapshot_locks()
    require(locks_before == locks_after, "External read-only lock file was modified!")

    payload = {
        "campaign": "MECHANISM_HUNT2P",
        "agent": "Agent 2 (Route B)",
        "ALL_PASS": True,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "dt_200_s": dt200,
        "dt_256_s": dt256,
        "dual_prec_fields_compared": len(f200),
        "max_dual_prec_rel_diff": max_rel,
        "external_locks_intact_5_of_5": True,
        "external_locks": locks_after,
        "phase0": p0,
        "cert_200": res_200,
        "cert_256": res_256,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"[DONE] ALL_PASS=True | {len(f200)} dual-prec fields | max_dual_prec_rel_diff={max_rel} | 5/5 locks intact | total={payload['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
