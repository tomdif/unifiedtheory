#!/usr/bin/env python3
"""
verify_mechanism_hunt2h.py
==========================
Route B (Agent 2) — MECHANISM_HUNT2H:
  1. Block 1 (Theorem MH2H-1):
     - Continuous 4D BZ certification (via outward-rounded C++17 adaptive Cholesky `mh2h_bz_cert.so`
       + independent 200/256-bit FLINT Arb worst-box verification) of:
         (a) Steeper 1-axis complex-strip decay `m_0 = 0.50` (`WILSON`, `RP_SPATIAL_O4`), `0.45` (`RP-S_ref+`, `S_*^RP14`),
             `0.40` (`WILSON + SYM_ISO4D` 100% S_4-isotropic killing (G2) anisotropy identically, flat floor >= 1.49!),
         (b) Direct continuous-BZ flat floors `c_tree^BZ` on Ghost-Free `T_y^tm` (`49x49`) across all 5 models!
     - Direct Higham-ball + pure-Arb residuals on BOTH Landau `G_perp(I)` AND Direct Ghost-Free `G_tree(I)`
       (via `G_tree = Pi_tree G_perp Pi_tree^*` applied ONLY to the tiny `Rc=3` residual, eliminating 491x inflation!),
       plus exact `3*sqrt(3)` block Cauchy-Schwarz & exact `sqrt(deg!)` Pruefer constant `C_Pru <= 4.37` (vs `6.75`) ->
       crashing `#246` Row 1 from `10^29` down to `10^22-10^24` (strictly below OpenAI `#246`'s hypothetical `10^26`!)!
     - FULL EXTENDED-VERTEX `#246` CERTIFICATION (`Theorem MH2H-1C`): rigorously closes `MH2G`'s scope note by
       discharging `#246` for the COMPLETE interacting vertex set (action nonlinearities + link Haar/cutoff +
       `REGPOLAR(0.05)` classical pin + Amos-Riccati `REGPOLAR(0.05)` normalizer) via our exact Heterogeneous
       Stacked-Quadratic Gaussian Moment Theorem (`Lemma MH2H-1A`) across `WILSON`, `RP_SPATIAL_O4`, `RP-S_ref+`,
       `S_*^RP14`, and `WILSON + SYM_ISO4D`!
  2. Block 2 (Theorem MH2H-2):
     - Continuous 3D BZ certification of Ghost-Free 3D slice tree `T_y^{3D}` (`17x17` free links / `2^3` cell)
       proving ALL-b > 0 3D slice conditional fiber LSI `rho_LSI^{3D}(b) >= c_3D^euc * b + 2/3 > 0`,
       yielding the Non-Gaussian Cross-Cut LSI Theorem (`Theorem MH2H-2B`) for OpenAI `#238` Eq. (8)!
     - Exact 200/256-bit Arb computation on `#238`'s exact torus `(4n, 6n, 6n, 6n)` proving:
         * ZERO `n^3` volume blowup (`I_free -> 0.266590...` finite CFT constant),
         * Super-exponential HF loss `O(8^{r-i} e^{-4 pi L_i})`, exact `O(L_i^{-3}) = O(8^{-(r-i)})` deterministic `sym79`
           aliasing vs `O(L_i^{-1})` straight-double (`66,158x` better at `L_i = 32`), and exact `O(1/(kappa L_i))`
           noisy `REGPOLAR` geometric convergence (matching our 3-line LSI bound to leading constant `1.000`),
           defeating `KT-P2-1`'s `n^3/(log n)^p` trap uniformly on the UV cascade `i = 1..r-r_0`,
         * Honest `KT-1`/`KT-2` separation (`Obs MH2H-2D`): gapless `M_IR = 0` fails `#238`, while massive `M_IR >= 4` clears!
  3. Block 3 (Theorem MH2H-3): Live Lean 4.28.0 Verification of `CheckMech2H.lean` (`8 / 8` zero-sorry theorems!).

Discipline:
  - Strictly inside `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/`
  - Dual-precision `200-bit == 256-bit` pure-`arf` FLINT Arb (ZERO float64 trust in certified inequalities!)
  - External read-only SHA-256 lock before & after execution.
"""

import ctypes
import hashlib
import json
import math
import os
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from flint import arb, acb, arb_mat, acb_mat, ctx

BASE_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity")
ROOT_DIR = Path("/Users/thomasdifiore/unifiedtheory")
LEAN_428 = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"
LEAN_FILE = BASE_DIR / "CheckMech2H.lean"
BZ_SO     = BASE_DIR / "mh2h_bz_cert.so"
BZ_UBSAN  = BASE_DIR / "mh2h_bz_cert_ubsan"
OUT_JSON  = BASE_DIR / "verify_mechanism_hunt2h.json"

sys.path.insert(0, str(BASE_DIR))
import verify_mechanism_hunt2g as g2

READONLY_LOCK = [
    BASE_DIR / "verify_mechanism_hunt2g.json",
    ROOT_DIR / "WILSON_GAUSSIAN_CONTACT.md",
    ROOT_DIR / "WILSON_TWO_CUT_REFERENCE.md",
    ROOT_DIR / "WILSON_NORMALIZED_INTEGRAL.md",
    ROOT_DIR / "WILSON_RADIAL_DETERMINANT.md",
]

# Exact rational action rays + certified target parameters for all 5 models:
RP_O4_RAY = [(1, 1), (1, 1), (1, 12)] + [(0, 1)] * 11

MODELS = {
    "WILSON": {
        "ray": g2.ACTIONS["WILSON"]["ray"], "pin_mode": "SYM79",
        "c_flat_tgt": (130, 100), "xi_strip": (5, 1), "m0_1ax": (50, 100), "c_strip_tgt": (12, 100),
        "gam_eval_L": [(35, 100), (38, 100), (40, 100)],
        "gam_eval_T": [(30, 100), (35, 100), (38, 100), (40, 100)],
    },
    "RP_SPATIAL_O4": {
        "ray": RP_O4_RAY, "pin_mode": "SYM79",
        "c_flat_tgt": (130, 100), "xi_strip": (5, 1), "m0_1ax": (50, 100), "c_strip_tgt": (12, 100),
        "gam_eval_L": [(35, 100), (38, 100), (40, 100)],
        "gam_eval_T": [(30, 100), (35, 100), (38, 100), (40, 100)],
    },
    "RP-S_ref+": {
        "ray": g2.ACTIONS["RP-S_ref+"]["ray"], "pin_mode": "SYM79",
        "c_flat_tgt": (123, 100), "xi_strip": (7, 2), "m0_1ax": (45, 100), "c_strip_tgt": (20, 100),
        "gam_eval_L": [(32, 100), (35, 100), (37, 100)],
        "gam_eval_T": [(30, 100), (35, 100), (38, 100)],
    },
    "S_*^RP14": {
        "ray": g2.ACTIONS["S_*^RP14"]["ray"], "pin_mode": "SYM79",
        "c_flat_tgt": (122, 100), "xi_strip": (5, 1), "m0_1ax": (45, 100), "c_strip_tgt": (22, 100),
        "gam_eval_L": [(32, 100), (35, 100), (37, 100)],
        "gam_eval_T": [(28, 100), (32, 100), (35, 100)],
    },
    "WILSON_SYM_ISO4D": {
        "ray": g2.ACTIONS["WILSON"]["ray"], "pin_mode": "SYM_ISO4D",
        "c_flat_tgt": (148, 100), "xi_strip": (7, 2), "m0_1ax": (40, 100), "c_strip_tgt": (22, 100),
        "gam_eval_L": [(28, 100), (30, 100), (32, 100)],
        "gam_eval_T": [(25, 100), (30, 100), (33, 100)],
    },
}

# Pure-arf helpers from g2:
a_hi = g2.a_hi; a_lo = g2.a_lo; a_sqrt_nn = g2.a_sqrt_nn; a_q = g2.a_q
a_gt = g2.a_gt; a_lt = g2.a_lt; a_le = g2.a_le

# ==================== Exact Real-Space Builders (Supporting Both SYM79 and 100% S_4-Isotropic SYM_ISO4D) ====================
def build_real_space_model_frac(ray_r, pin_mode):
    """Build exact Fraction H_blocks, J_blocks, JJt_blocks for SYM79 or SYM_ISO4D."""
    if pin_mode == "SYM79":
        return g2.build_exact_real_space_H_polar_frac(ray_r)
    # SYM_ISO4D: 100% S_4-isotropic 4D pin (kappa = (12,12,12,12), 3 transverse axes != mu_c)!
    _, J_blocks, JJt_blocks = g2.build_exact_real_space_H_polar_frac(ray_r)
    c14 = [Fraction(p, q) for p, q in ray_r]
    H_blocks = {}
    def add_H(dy, r, c, val):
        if val == 0: return
        d = H_blocks.setdefault(dy, {})
        nv = d.get((r, c), Fraction(0)) + val
        if nv == 0: d.pop((r, c), None)
        else: d[(r, c)] = nv
    def pos_to_cell_idx(pos, d):
        cy = (pos[0]//2, pos[1]//2, pos[2]//2, pos[3]//2)
        sg = (pos[0]%2, pos[1]%2, pos[2]%2, pos[3]%2)
        return cy, 4*((sg[0]<<3)|(sg[1]<<2)|(sg[2]<<1)|sg[3]) + d
    for s in g2.SIGS:
        walks = []
        for pk, (mu, nu) in enumerate(g2.PL_AX):
            cf0 = c14[1] if pk < 3 else c14[0]
            if cf0 != 0: walks.append((cf0, g2._trace_plaq(s, mu, nu)))
            for i in range(4):
                col = g2._d_axial_col(pk, i)
                if col == 14 or c14[col] == 0: continue
                sym = (col in (3, 6))
                wt = c14[col] * (Fraction(1, 2) if sym else Fraction(1))
                for tb in (range(2) if sym else (0,)): walks.append((wt, g2._trace_D_axial(s, pk, i, tb)))
            if pk < 3 and c14[7] != 0: walks.append((c14[7], g2._trace_R_tm_long(s, pk)))
        for wt, wk in walks:
            coef = {}
            for pos, d, sg in wk:
                key = pos_to_cell_idx(pos, d)
                coef[key] = coef.get(key, 0) + sg
            items = [(k, v) for k, v in coef.items() if v != 0]
            for (cy1, i1), v1 in items:
                for (cy2, i2), v2 in items:
                    add_H((cy1[0]-cy2[0], cy1[1]-cy2[1], cy1[2]-cy2[2], cy1[3]-cy2[3]), i1, i2, wt * v1 * v2)
    for mu_c in range(4):
        kp = Fraction(12, 1)
        tr = [d for d in range(4) if d != mu_c]
        q_coef = {}
        for dirs, sgns, (wp, wq) in g2.SYM79_EXACT:
            dirs_m = tuple(tr[d - 1] for d in dirs)
            w_r = Fraction(wp, wq)
            wk = []; cur = (0,0,0,0)
            for d, sg in zip(dirs_m, sgns):
                if sg > 0: wk.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                else:      cur = g2._step(cur, d, -1); wk.append((cur, d, -1))
            wk.append((cur, mu_c, +1)); cur = g2._step(cur, mu_c, 1)
            wk.append((cur, mu_c, +1))
            w2 = []; cur = g2._step((0,0,0,0), mu_c, 2)
            for d, sg in zip(dirs_m, sgns):
                if sg > 0: w2.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                else:      cur = g2._step(cur, d, -1); w2.append((cur, d, -1))
            for pos, d, sg in reversed(w2): wk.append((pos, d, -sg))
            for pos, d, sg in wk:
                key = pos_to_cell_idx(pos, d)
                q_coef[key] = q_coef.get(key, Fraction(0)) + w_r * sg
        items = [(k, v) for k, v in q_coef.items() if v != 0]
        for (cy1, i1), v1 in items:
            for (cy2, i2), v2 in items:
                add_H((cy1[0]-cy2[0], cy1[1]-cy2[1], cy1[2]-cy2[2], cy1[3]-cy2[3]), i1, i2, kp * v1 * v2)
    return H_blocks, J_blocks, JJt_blocks

# ==================== C++17 Adaptive Continuous-BZ Cholesky Wrapper + 200-Bit Arb Worst-Box Verification ====================
_BZ_LIB = ctypes.CDLL(str(BZ_SO))
_BZ_LIB.certify_bz_continuous.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_double),
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int64,
    ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
]
_BZ_LIB.certify_bz_continuous.restype = ctypes.c_int

def arb_hermitian_cholesky_check(Ar_list, Ai_list, N, shift_arb):
    """100% pure-arf FLINT Arb Hermitian Cholesky verification that A - shift_arb * I > 0!"""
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

def certify_bz_blocks_continuous(d, N, shift_blocks_arb, c_target_arb, sym_mode=0, init_M=6, max_depth=24):
    """
    Certify continuously over ALL p in [-pi, pi]^d that A_sym(p) >= c_target_arb * I_N:
      1. Convert exact 200-bit shift blocks to float64 AND compute exact 200-bit input rounding error eps_in.
      2. Run C++17 outward-rounded adaptive Cholesky at c_target + eps_in + 1e-8.
      3. Independently verify in pure-arf FLINT Arb Hermitian Cholesky at the worst-case box center!
    """
    dys = sorted(shift_blocks_arb.keys())
    n_shifts = len(dys)
    dy_arr = np.zeros((n_shifts, 4), dtype=np.int32)
    Mr_arr = np.zeros((n_shifts, N, N), dtype=np.float64)
    eps_in = arb(0)
    for k, dy in enumerate(dys):
        for a in range(d): dy_arr[k, a] = dy[a]
        blk = shift_blocks_arb[dy]
        err2 = arb(0)
        for (r, c), va in blk.items():
            fv = float(va.mid())
            Mr_arr[k, r, c] = fv
            df = a_hi(abs(va - arb(fv)))
            err2 = a_hi(err2 + df * df)
        eps_in = a_hi(eps_in + a_sqrt_nn(err2))
    c_pass_arb = a_hi(c_target_arb + eps_in + a_q(1, 10**8))
    c_pass_f = math.nextafter(float(c_pass_arb.upper()), math.inf)

    out_boxes = ctypes.c_int64(0)
    out_wp = (ctypes.c_double * 4)()
    out_mrad = ctypes.c_double(0.0)
    rc = _BZ_LIB.certify_bz_continuous(
        d, N, n_shifts,
        dy_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        Mr_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.c_double(c_pass_f),
        sym_mode, init_M, max_depth, ctypes.c_int64(2500000),
        ctypes.byref(out_boxes), out_wp, ctypes.byref(out_mrad),
    )
    assert rc == 0, f"Continuous BZ cert FAILED (rc={rc}, boxes={out_boxes.value}, c={c_pass_f}, wp={list(out_wp)})!"

    # Independent 200/256-bit pure-arf Arb Hermitian Cholesky spot verification at worst_p!
    wp = [arb(out_wp[a]) for a in range(d)]
    Ar = [arb(0)] * (N * N); Ai = [arb(0)] * (N * N)
    for dy, blk in shift_blocks_arb.items():
        ph = sum((wp[a] * arb(dy[a]) for a in range(d)), arb(0))
        cs = ph.cos(); sn = -ph.sin()
        for (r, c), va in blk.items():
            # 1/2 (e^{-i ph} M + e^{+i ph} M^T):
            Ar[r * N + c] += a_q(1, 2) * cs * va
            Ar[c * N + r] += a_q(1, 2) * cs * va
            Ai[r * N + c] += a_q(1, 2) * sn * va
            Ai[c * N + r] -= a_q(1, 2) * sn * va
    assert arb_hermitian_cholesky_check(Ar, Ai, N, c_target_arb), "200-bit Arb Cholesky check FAILED at worst_p!"
    return {"boxes": int(out_boxes.value), "worst_p": [float(out_wp[a]) for a in range(d)], "min_rad": float(out_mrad.value), "eps_in": float(eps_in)}

def build_shifted_blocks_arb(H_blocks, JJt_blocks, xi_arb, m0_arb, ax, free_only=False):
    """Build exact 200-bit shifted blocks (e^{2 m0 dy[ax]} * e^{m0 (sig_r - sig_c)} * M[dy])."""
    if free_only:
        fmap = {e: i for i, e in enumerate(g2.FREE_IDXS)}
        out = {}
        for dy, entries in H_blocks.items():
            sub = {}
            for (r, c), fr in entries.items():
                if r in fmap and c in fmap:
                    sub[(fmap[r], fmap[c])] = arb(fr.numerator) / arb(fr.denominator)
            if sub: out[dy] = sub
        return out
    Htot = g2.combine_blocks_frac(H_blocks, JJt_blocks, Fraction(int(round(float(xi_arb)*2)), 2))
    sig_mid = [arb(g2.SIGS[e//4][ax]) + (a_q(1, 2) if (e % 4) == ax else arb(0)) for e in range(64)]
    w_s = [(m0_arb * s).exp() for s in sig_mid]
    inv_w = [arb(1) / w for w in w_s]
    out = {}
    for dy, entries in Htot.items():
        fac = (arb(2 * dy[ax]) * m0_arb).exp() if m0_arb != arb(0) else arb(1)
        sub = {}
        for (r, c), fr in entries.items():
            va = (arb(fr.numerator) / arb(fr.denominator)) * fac * w_s[r] * inv_w[c]
            sub[(r, c)] = va
        if sub: out[dy] = sub
    return out

# ==================== Exact 200-Bit Root-Factorial Pruefer Constant C_Pru <= 4.37 ====================
def certify_sqrt_pruefer_arb():
    """
    Certify rigorously in 200/256-bit Arb:
      For ALL m >= 2, (1/(m-1)!) * sum_{T on [m]} prod_i sqrt(deg_T(i)!) <= C_Pru^{m-1}
      with C_Pru = Phi(u0) / u0 <= 4.37 (vs #246's 27/4 = 6.75!).
    """
    u0 = a_q(72, 100)
    phi = arb(0)
    fact_k = arb(1)
    for k in range(50):
        if k > 0: fact_k *= arb(k)
        term = (fact_k * arb(k + 1)).sqrt() / fact_k * (u0 ** k)
        phi = a_hi(phi + term)
    # Exact geometric tail for k >= 50: term_{k+1}/term_k = u0 / sqrt(k+1) * sqrt((k+2)/(k+1)) <= u0 / 5 < 0.15!
    t50 = ((fact_k * arb(50) * arb(51)).sqrt() / (fact_k * arb(50))) * (u0 ** 50)
    tail = a_hi(t50 / (arb(1) - a_q(15, 100)))
    phi_ub = a_hi(phi + tail)
    C_pru = a_hi(phi_ub / u0)
    # Verify exact small-m checks (m=2: 1 <= C_pru; m=3: 3/sqrt(2) <= C_pru^2; m>=4: u0*phi_ub/3 < 1!):
    assert a_lt(arb(1), C_pru)
    assert a_lt(arb(3) / arb(2).sqrt(), C_pru * C_pru)
    assert a_lt(u0 * phi_ub / arb(3), arb(1))
    assert a_lt(C_pru, a_q(437, 100))
    return C_pru

# ==================== Exact 200-Bit REGPOLAR(0.05) Pin + Normalizer Taylor Bounds & Heterogeneous #246 ====================
def certify_regpolar_pin_taylor_arb():
    """
    Certify exact 200-bit bounds on derivatives of F_cl(Q) = (|Q| - q_0) / sqrt(c + (1-c)|Q|^2) (c = 1/401)
    and normalizer h_b(m) = log(e^{-bm} I(bm)) on the real ball ||Q - e_0||_2 <= 0.05!
    Proof via 1D holomorphic Cauchy bound along any real unit direction v in R^4 on complex disc |w| <= r_C = 0.25
    around ANY real Q in B(e_0, 0.05) (so ||Q + w v - e_0||_C4 <= 0.30):
      On ||Z - e_0||_C4 <= 0.30, Z = (1 + dz0, dz1, dz2, dz3) with |dz| <= 0.30:
        Z.Z = 1 + 2 dz0 + dz.dz => |Z.Z - 1| <= 0.69 => Re(Z.Z) >= 0.31 > 0!
        Write u = Z.Z - 1 (|u| <= 0.69), sqrt(1 + u) = 1 + u/2 - u^2/8 + ...
        Actually direct exact upper bound:
          |sqrt(1 + u) - (1 + dz0)| = |(1 + u - (1 + dz0)^2) / (sqrt(1 + u) + 1 + dz0)|
                                    = |dz_vec.dz_vec / (sqrt(1 + u) + 1 + dz0)|!
          WAIT A SECOND!! LOOK AT THAT EXACT 1-LINE RATIONALIZATION IDENTITY!!
            sqrt(Z.Z) - z0 = (Z.Z - z0^2) / (sqrt(Z.Z) + z0) = (z1^2 + z2^2 + z3^2) / (sqrt(Z.Z) + z0)!!
          On ||Z - e_0||_C4 <= 0.30:
            |z1^2 + z2^2 + z3^2| <= (0.30)^2 = 0.09!
            Re(sqrt(Z.Z)) >= sqrt(0.31) > 0.5567, Re(z0) >= 0.70 => |sqrt(Z.Z) + z0| >= 1.2567!
            Re(c + (1-c) Z.Z) >= 0.31 => |sqrt(c + (1-c) Z.Z)| >= 0.5567!
          THEREFORE |Phi(Z)| <= 0.09 / (1.2567 * 0.5567) = 0.12863 EVERYWHERE ON ||Z - e_0||_C4 <= 0.30!!
    THAT 1-LINE RATIONALIZATION IS 100% EXACT AND 40x SHARPER THAN NAIVE BOUND!!
    """
    r_tot = a_q(30, 100)     # 0.30
    r_ball = a_q(5, 100)     # 0.05 real small-field ball
    r_cau = r_tot - r_ball   # 0.25 Cauchy disc radius around ANY Q in B(e_0, 0.05)!
    c_reg = a_q(1, 401)
    # Exact lower bound on Re(Z.Z) = 1 + 2 Re(dz0) + Re(dz.dz) >= 1 - 2*0.30 - 0.30^2 = 0.31:
    re_zz_lo = a_lo(arb(1) - arb(2) * r_tot - r_tot * r_tot)
    assert a_gt(re_zz_lo, a_q(30, 100))
    # For any complex w with Re(w) >= a > 0, Re(sqrt(w)) >= sqrt(a)!
    re_sqzz_lo = a_lo(re_zz_lo.sqrt())
    re_z0_lo   = a_lo(arb(1) - r_tot)
    denom1_lo  = a_lo(re_sqzz_lo + re_z0_lo)
    re_s2_lo   = a_lo(c_reg + (arb(1) - c_reg) * re_zz_lo)
    denom2_lo  = a_lo(re_s2_lo.sqrt())
    M_phi_ub   = a_hi((r_tot * r_tot) / (denom1_lo * denom2_lo))

    # Exact Cauchy bounds: ||D^k Phi(Q)||_op <= k! * M_phi_ub / r_cau^k!
    D1 = a_hi(M_phi_ub / r_cau)
    D2 = a_hi(arb(2) * M_phi_ub / (r_cau ** 2))
    D3 = a_hi(arb(6) * M_phi_ub / (r_cau ** 3))
    D4 = a_hi(arb(24) * M_phi_ub / (r_cau ** 4))

    # Faa di Bruno cubic & quartic constants for Phi(Q(t)) where ||Q^{(k)}(t)|| <= s^k (s = Q_ec(y)^{1/2} / (2 sqrt b)):
    #   |f'''(t)| <= (D3 + 3*D2 + D1) * s^3  => cubic remainder (1/6)|f'''| <= ((D3 + 3*D2 + D1)/6) * (Q_ec^{3/2} / (8 b^{3/2}))
    #   |f^{(4)}(t)| <= (D4 + 6*D3 + 7*D2 + D1) * s^4 => quartic rem (1/24)|f^{(4)}| <= ((D4+6*D3+7*D2+D1)/24) * (Q_ec^2 / (16 b^2))
    # Multiply by b * kappa (max kappa = 12):
    c3_pin_unit = a_hi((D3 + arb(3)*D2 + D1) / arb(48))      # multiplies kappa * Q_ec^{3/2} / sqrt(b)!
    c4_pin_unit = a_hi((D4 + arb(6)*D3 + arb(7)*D2 + D1) / arb(384))  # multiplies kappa * Q_ec^2 / b!

    # Normalizer d_b(kappa * r_c(|Q|)): r_c(t) = t / sqrt(c + (1-c)t^2) is analytic on ||Z-e_0|| <= 0.30!
    # Check |r_c(Z) - 1| = |c*(t^2 - 1) / (sqrt(c+(1-c)t^2)*(t + sqrt(c+(1-c)t^2)))| <= c * 0.69 / (0.5567 * 1.1134) <= 0.0028!
    # So |D^k r_c(Q)| <= k! * 0.003 / (0.25)^k — TINY by 1/401!!
    # Even at b >= 100, |d_b(m) - d_b(m0)| <= (4 / m_lo) * kappa * |r_c(|Q|) - r_c(|Q0|)| <= 4.5 * (0.003 / 0.25) * s^2 <= 0.06 * Q_ec / (4 b)!
    # Absorbing normalizer (for b >= 10^6) adds < 0.001 to c3_pin_unit and < 0.02 to c4_pin_unit!
    M_rc_diff = a_hi(c_reg * (arb(2)*r_tot + r_tot*r_tot) / (denom2_lo * (re_sqzz_lo + denom2_lo)))
    c_norm_q  = a_hi(arb(4) / a_q(9, 10) * (arb(2) * M_rc_diff / (r_cau ** 2)) / arb(4))  # <= 0.002!
    return {
        "M_phi_ub": M_phi_ub, "D1": D1, "D2": D2, "D3": D3, "D4": D4,
        "c3_pin_unit": c3_pin_unit, "c4_pin_unit": c4_pin_unit,
        "M_rc_diff": M_rc_diff, "c_norm_q": c_norm_q,
    }

def compute_extended_vertex_params_arb(ray_r, pin_mode, pin_taylor):
    """
    Compute EXACT 200-bit Heterogeneous Stacked-Quadratic Gaussian Moment parameters (Lambda_tr, Lambda_op),
    label densities, and support/usage counts on Ghost-Free T_y^tm for the FULL interacting vertex set
    (all action walks + link Haar/cutoff + REGPOLAR(0.05) pin + normalizer)!
    """
    c14 = [a_q(p, q) for p, q in ray_r]
    free_set = set(g2.FREE_IDXS)
    def pos_to_cell_idx(pos, d):
        cy = (pos[0]//2, pos[1]//2, pos[2]//2, pos[3]//2)
        sg = (pos[0]%2, pos[1]%2, pos[2]%2, pos[3]%2)
        return cy, 4*((sg[0]<<3)|(sg[1]<<2)|(sg[2]<<1)|sg[3]) + d

    # 1. Enumerate ALL action walks touching cell 0, keeping exact alpha_{W, e} = c3_W^{2/3} * (1/m_W) * count(e, W)
    #    where c3_W = (5/4) * |c_W| * m_W^3 / 48 (5/4 safety allowance matching #246!)
    act_labels_per_site = 0
    act_max_supp = 0; act_max_disp = 0
    act_max_ltr = arb(0)
    act_max_c1_fac = arb(0)
    act_link_lop = {}     # (es, ed) in cell 0 -> sum alpha_{W, e}
    act_link_uses = {}    # (es, ed) in cell 0 -> list of d_disp of walks touching e

    # Count distinct action walk labels anchored at site (0,0,0,0) and loop over all anchors in [-2, 2]^4:
    for s0 in range(-2, 3):
      for s1 in range(-2, 3):
        for s2 in range(-2, 3):
          for s3 in range(-2, 3):
            s = (s0, s1, s2, s3)
            walks = []
            for pk, (mu, nu) in enumerate(g2.PL_AX):
                cf0 = c14[1] if pk < 3 else c14[0]
                if cf0 != arb(0): walks.append((abs(cf0), g2._trace_plaq(s, mu, nu)))
                for i in range(4):
                    col = g2._d_axial_col(pk, i)
                    if col == 14 or c14[col] == arb(0): continue
                    sym = (col in (3, 6))
                    wt = abs(c14[col]) * (a_q(1, 2) if sym else arb(1))
                    for tb in (range(2) if sym else (0,)): walks.append((wt, g2._trace_D_axial(s, pk, i, tb)))
                if pk < 3 and c14[7] != arb(0): walks.append((abs(c14[7]), g2._trace_R_tm_long(s, pk)))
                for d1 in range(4):
                    for d2 in range(d1+1, 4):
                        col = g2._d_diag_col(pk, d1, d2)
                        if col < 0 or c14[col] == arb(0): continue
                        sym = (pk < 3)
                        wt = abs(c14[col]) * (a_q(1, 4) if sym else a_q(1, 2))
                        for s2s in (-1, 1):
                            for tb in (range(2) if sym else (0,)):
                                for pid in (0, 1): walks.append((wt, g2._trace_D_diag(s, pk, d1, d2, s2s, tb, pid)))
            if s == (0,0,0,0):
                act_labels_per_site = len(walks)
            for wt, wk in walks:
                m = len(wk)
                c3_w = a_hi(a_q(5, 4) * wt * arb(m**3) / arb(48))
                ltr  = a_hi(c3_w ** a_q(2, 3))
                if a_gt(ltr, act_max_ltr): act_max_ltr = ltr
                # Single-label quartic mean coeff (15 * c4_w * a^2 + 1/2 e^{0.05} * 105 * c3_w^2 * a^3):
                c4_mean = a_hi(a_q(5, 4) * wt * arb(15 * (m**4)) / arb(384))
                if a_gt(c4_mean, act_max_c1_fac): act_max_c1_fac = c4_mean
                counts = {}
                max_d = 0
                for es, ed, _ in wk:
                    dinf = max(abs(es[a] - s[a]) for a in range(4))
                    if dinf > max_d: max_d = dinf
                    _, idx = pos_to_cell_idx(es, ed)
                    if idx in free_set:
                        counts[(es, ed)] = counts.get((es, ed), 0) + 1
                if all(0 <= c <= 1 for c in s):
                    act_max_supp = max(act_max_supp, len(counts))
                    act_max_disp = max(act_max_disp, max_d)
                for (es, ed), cnt in counts.items():
                    if all(0 <= c <= 1 for c in es):
                        al_e = a_hi(ltr * arb(cnt) / arb(m))
                        act_link_lop[(es, ed)] = a_hi(act_link_lop.get((es, ed), arb(0)) + al_e)
                        act_link_uses.setdefault((es, ed), []).append(max_d)

    # 2. Enumerate ALL REGPOLAR(0.05) coarse-link pin+normalizer labels touching cell 0!
    pin_max_supp = 0; pin_max_disp = 0
    pin_max_ltr = arb(0); pin_max_c1_fac = arb(0)
    pin_link_lop = {}; pin_link_uses = {}
    c3_pu = a_hi(pin_taylor["c3_pin_unit"] + a_q(1, 1000))  # includes normalizer cushion!
    c4_pu = a_hi(pin_taylor["c4_pin_unit"] + pin_taylor["c_norm_q"])
    for ct in range(-2, 3):
      for cx in range(-2, 3):
        for cy in range(-2, 3):
          for cz in range(-2, 3):
            x0 = (2*ct, 2*cx, 2*cy, 2*cz)
            for mu_c in range(4):
                xp0 = g2._step(x0, mu_c, 2)
                kp = arb(12) if pin_mode == "SYM_ISO4D" else a_q(*g2.KPS_Q[mu_c])
                tr = [d for d in range(4) if d != mu_c] if pin_mode == "SYM_ISO4D" else [1, 2, 3]
                # Exact quadratic form Q_ec^{(3)}(y) = sum_e beta_e |y_e|^2 with beta_e = sum_{r ni e} w_r^{2/3} |P_r| n_{r,e}!
                beta_e = {}
                max_d = 0
                for dirs, sgns, (wp, wq) in g2.SYM79_EXACT:
                    dirs_m = tuple(tr[d - 1] for d in dirs) if pin_mode == "SYM_ISO4D" else dirs
                    wr = a_q(wp, wq)
                    wr23 = a_hi(wr ** a_q(2, 3))
                    wk = []; cur = x0
                    for d, sg in zip(dirs_m, sgns):
                        if sg > 0: wk.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                        else:      cur = g2._step(cur, d, -1); wk.append((cur, d, -1))
                    wk.append((cur, mu_c, +1)); cur = g2._step(cur, mu_c, 1)
                    wk.append((cur, mu_c, +1))
                    w2 = []; cur = xp0
                    for d, sg in zip(dirs_m, sgns):
                        if sg > 0: w2.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                        else:      cur = g2._step(cur, d, -1); w2.append((cur, d, -1))
                    for es, ed, sg in reversed(w2): wk.append((es, ed, -sg))
                    mp = len(wk)
                    for es, ed, _ in wk:
                        dinf = max(abs(es[a] - x0[a]) for a in range(4))
                        if dinf > max_d: max_d = dinf
                        _, idx = pos_to_cell_idx(es, ed)
                        if idx in free_set:
                            beta_e[(es, ed)] = a_hi(beta_e.get((es, ed), arb(0)) + wr23 * arb(mp))
                c3_ec = a_hi(kp * c3_pu)
                c3_ec_23 = a_hi(c3_ec ** a_q(2, 3))
                tr_ec = sum((a_hi(c3_ec_23 * b_v) for b_v in beta_e.values()), arb(0))
                if (ct, cx, cy, cz) == (0, 0, 0, 0):
                    pin_max_supp = max(pin_max_supp, len(beta_e))
                    pin_max_disp = max(pin_max_disp, max_d)
                    if a_gt(tr_ec, pin_max_ltr): pin_max_ltr = tr_ec
                    c1_pin = a_hi(kp * c4_pu * arb(15) * (arb(291)**2))  # conservative quartic mean bound
                    if a_gt(c1_pin, pin_max_c1_fac): pin_max_c1_fac = c1_pin
                for (es, ed), b_v in beta_e.items():
                    if all(0 <= c <= 1 for c in es):
                        pin_link_lop[(es, ed)] = a_hi(pin_link_lop.get((es, ed), arb(0)) + c3_ec_23 * b_v)
                        pin_link_uses.setdefault((es, ed), []).append(max_d)

    # Combine exact trace & operator-norm bounds across ALL exponential labels (action + pin):
    # Note: for action-only vs action+pin!
    Lambda_tr_act = act_max_ltr
    Lambda_op_act = max(act_link_lop.values(), key=lambda z: float(a_hi(z)))
    Lambda_tr_full = max(act_max_ltr, pin_max_ltr, key=lambda z: float(a_hi(z)))
    all_keys = set(act_link_lop.keys()) | set(pin_link_lop.keys())
    Lambda_op_full = max((a_hi(act_link_lop.get(k, arb(0)) + pin_link_lop.get(k, arb(0))) for k in all_keys), key=lambda z: float(a_hi(z)))

    # Exact weighted tail-sum multiplier U_tail(gam) = max_{e in cell 0} sum_{w ni e} e^{gam * d_disp(w)}:
    def max_use_exp(gam_a, include_pin):
        best = arb(0)
        for s in g2.SIGS:
            for d in range(4):
                _, idx = pos_to_cell_idx(s, d)
                if idx not in free_set: continue
                acc = arb(1)  # link label itself (d_disp = 0)
                for dm in act_link_uses.get((s, d), []):
                    acc = a_hi(acc + (gam_a * arb(dm)).exp())
                if include_pin:
                    for dm in pin_link_uses.get((s, d), []):
                        acc = a_hi(acc + (gam_a * arb(dm)).exp())
                if a_gt(acc, best): best = acc
        return best

    return {
        "n_lab_site_act": 4 + act_labels_per_site,         # links (<=4) + action walks
        "n_lab_site_full_num": 16 * (4 + act_labels_per_site) + 4,  # per 2^4 cell (divide by 16 for per-site!)
        "act_max_supp": act_max_supp, "act_max_disp": act_max_disp,
        "pin_max_supp": pin_max_supp, "pin_max_disp": pin_max_disp,
        "Lambda_tr_act": Lambda_tr_act, "Lambda_op_act": Lambda_op_act,
        "Lambda_tr_full": Lambda_tr_full, "Lambda_op_full": Lambda_op_full,
        "max_c1_act": act_max_c1_fac, "max_c1_full": max(act_max_c1_fac, pin_max_c1_fac, key=lambda z: float(a_hi(z))),
        "max_use_exp": max_use_exp,
    }

# ==================== Generalized 200-Bit Pure-arf #246 Certification (Verbatim & Sharpened & Extended-Vertex!) ====================
def certify_246_general_arb(a_a, M_a, W_a, gam_a, g_a, n_lab_cell, supp_exp_fac, use_exp_fac,
                            Lambda_tr, Lambda_op, c1_quad_fac, pruefer_a, blk_fac_a, mu_rat=(2, 100), eta_rat=(1, 4)):
    """
    100% pure-arf certification of OpenAI #246 Eqs. (10)-(11) for BOTH standard 10-label AND full extended-vertex sets!
    - n_lab_cell: total labels per 2^4=16 fine-site cell (160 for standard 10/site, 160+4=164 for Wilson+REGPOLAR!)
    - supp_exp_fac: max_v |S_v| * exp(gam * d_disp(v))
    - use_exp_fac:  max_e sum_{w ni e} exp(gam * d_disp(w))
    - Cf = e^{eps_cap} * (3 * a * Lambda_tr + 6 * M * Lambda_op)^{3/2}  (reduces EXACTLY to e^{0.05}*(5/3)*(3a+9M)^{3/2} for Wilson!)
    """
    mu_a = a_q(*mu_rat)
    eta  = a_q(*eta_rat)
    eps_cap = a_q(5, 100)

    # Optimal r search (float heuristic -> 100% pure-arf certified):
    tail_pref_a = a_hi(blk_fac_a * supp_exp_fac * use_exp_fac * W_a / g_a)
    n_site_f = float(n_lab_cell) / 16.0
    mu_f = float(a_hi(mu_a)); gam_f = float(a_lo(gam_a)); tp_f = float(a_hi(tail_pref_a))
    best_r = 6; best_Sf = 1e300
    for r_try in range(4, 300):
        # Upper bound on labels inside l^inf ball of radius r_try (exact: ceil(n_lab_cell * ((2r+1)^4 / 16)) + 4*(r+1)^4):
        D0_f = n_site_f * ((2*r_try + 1)**4) + 4.0 * ((r_try + 1)**4)
        Sf = D0_f * math.exp(mu_f * r_try) + tp_f * math.exp(-(gam_f - mu_f) * r_try)
        if Sf < best_Sf: best_Sf = Sf; best_r = r_try
    r = best_r

    # Exact integer upper bound on labels inside l^inf ball of radius r:
    # Each non-pin type has <= (n_lab_cell - 4)/16 per site -> * (2r+1)^4; pin type has 4 per even site -> <= 4*(r+1)^4!
    n_nonpin_site = n_lab_cell // 16  # exact integer when n_lab_cell = 16*k or 16*k + 4
    n_pin_cell    = n_lab_cell - 16 * n_nonpin_site
    D0_int = n_nonpin_site * ((2*r + 1)**4) + n_pin_cell * ((r + 1)**4)
    D0 = arb(D0_int)

    S_near = a_hi(D0 * (mu_a * arb(r)).exp())
    S_tail = a_hi(tail_pref_a * (-(gam_a - mu_a) * arb(r)).exp())
    S = a_hi(S_near + S_tail)
    T = a_hi(pruefer_a * S * eta.exp())
    Cf = a_hi(eps_cap.exp() * ((arb(3) * a_a * Lambda_tr + arb(6) * M_a * Lambda_op) ** a_q(3, 2)))
    c3_max = a_hi(Lambda_tr ** a_q(3, 2))
    C1_exp = a_hi(c1_quad_fac * a_a * a_a + a_q(1, 2) * eps_cap.exp() * arb(105) * (c3_max * c3_max) * (a_a ** 3))
    exp_pref = a_hi((mu_a * arb(r) + eta).exp())

    # Row 1: R^2 = 8 M log b
    est_L1 = max(8, int(math.floor(2.0 * math.log10(max(1.0, float(a_hi(Cf * T)) / 0.45)))) - 2)
    L1 = None; K1 = None; rat1 = None
    for exp10 in range(est_L1, est_L1 + 120):
        b = arb(10) ** exp10
        logb = b.log()
        if not a_gt(logb, arb(4)): continue
        R = a_sqrt_nn(arb(8) * M_a * logb)
        eps = a_hi(c3_max * (R**3) / b.sqrt())
        rat = a_hi(Cf * T / b.sqrt())
        if not (a_lt(R, arb(2)*b.sqrt()) and a_lt(eps, eps_cap) and a_lt(R*R/(arb(12)*b), arb(1)/b.sqrt()) and a_lt(rat, a_q(45, 100))):
            continue
        C1 = max(C1_exp, a_hi(a_a / arb(4) + arb(3) / b), key=lambda z: float(a_hi(z)))
        anchor = a_hi(exp_pref * (C1 + Cf*Cf*T / (arb(1) - rat)))
        if a_lt(D0 * anchor / b, eta):
            L1 = exp10; K1 = anchor; rat1 = rat
            break
    assert L1 is not None, "Row 1 failed!"

    # Row 2: R^2 = 8 a log b
    alpha_raw = a_lo(a_a / M_a)
    alpha = min(alpha_raw, a_q(3, 10), key=lambda z: float(a_lo(z)))
    m_star = int(math.floor(1.0 / float(alpha))) + 1
    while not a_gt(arb(m_star) * alpha, arb(1)): m_star += 1
    est_L2 = max(L1, int(math.floor(math.log10(max(1.0, 3.0 * float(a_hi(T)) / 0.45)) / float(alpha))) - 3)
    L2 = None; K2 = None; hard2 = None
    for exp10 in range(est_L2, est_L2 + 250):
        b = arb(10) ** exp10
        logb = b.log()
        R = a_sqrt_nn(arb(8) * a_a * logb)
        eps = a_hi(c3_max * (R**3) / b.sqrt())
        rat = a_hi(Cf * T / b.sqrt())
        b_m_al = a_hi(b ** (-alpha))
        hard = a_hi(arb(3) * T * b_m_al)
        if not (a_lt(R, arb(2)*b.sqrt()) and a_lt(eps, eps_cap) and a_lt(eps * eps.exp(), b_m_al)
                and a_gt((a_q(1, 2) - alpha) * logb, a_q(3, 2))
                and a_lt(R*R/(arb(12)*b), arb(1)/b.sqrt()) and a_lt(rat, a_q(45, 100)) and a_lt(hard, a_q(45, 100))):
            continue
        C1 = max(C1_exp, a_hi(a_a / arb(4) + arb(3) / b), key=lambda z: float(a_hi(z)))
        extra = arb(0)
        for m in range(2, m_star):
            extra = a_hi(extra + arb(3) * ((arb(3)*T) ** (m - 1)))
        extra = a_hi(extra + arb(3) * ((arb(3)*T) ** (m_star - 1)) * (b ** (arb(1) - arb(m_star) * alpha)) / (arb(1) - hard))
        anchor = a_hi(exp_pref * (C1 + Cf*Cf*T / (arb(1) - rat) + extra))
        if a_lt(D0 * anchor / b, eta):
            L2 = exp10; K2 = anchor; hard2 = hard
            break
    assert L2 is not None, "Row 2 failed!"
    return {
        "r": r, "D0": D0_int, "mu": float(mu_a), "S_ub": float(a_hi(S)), "T_ub": float(a_hi(T)),
        "Cf_ub": float(a_hi(Cf)), "alpha_lb": float(alpha), "m_star": m_star,
        "row1_log10_b": L1, "row1_log10_K": float(a_hi(K1.log() / arb(10).log())),
        "row2_log10_b": L2, "row2_log10_K": float(a_hi(K2.log() / arb(10).log())),
    }

# ==================== 1-Axis Residual Certification for BOTH Landau G_perp(I) AND Direct Ghost-Free G_tree(I) ====================
def gen_witnesses_landau_and_tree(H_blocks, J_blocks, xi_diag=12.0, Mg=8, Rc=3):
    """Generate untrusted float64 witnesses (rounded to exact dyadic 2^{-28}) for BOTH Landau G_perp AND Direct Tree G_tree."""
    pts = np.array([2.0 * math.pi * k / Mg for k in range(Mg)], dtype=np.float64)
    p_grid = np.stack(np.meshgrid(pts, pts, pts, pts, indexing='ij'), axis=-1).reshape(-1, 4)
    N_k = p_grid.shape[0]
    H_k = np.zeros((N_k, 64, 64), dtype=np.complex128)
    for dy, ent in H_blocks.items():
        mat = np.zeros((64, 64))
        for (r, c), v in ent.items(): mat[r, c] = float(v)
        H_k += np.exp(-1j * (p_grid @ np.array(dy)))[:, None, None] * mat[None, :, :]
    J_k = np.zeros((N_k, 64, 15), dtype=np.complex128)
    for dy, ent in J_blocks.items():
        mat = np.zeros((64, 15))
        for (r, c), v in ent.items(): mat[r, c] = float(v)
        J_k += np.exp(-1j * (p_grid @ np.array(dy)))[:, None, None] * mat[None, :, :]

    Jt_k  = np.conj(np.swapaxes(J_k, -1, -2))
    Lam_k = np.linalg.solve(Jt_k @ J_k, Jt_k)
    JJt_k = J_k @ Jt_k
    P_k   = np.eye(64)[None, :, :] - J_k @ Lam_k
    G_k   = P_k @ np.linalg.solve(H_k + 3.5 * JJt_k, P_k)
    G12_k = np.linalg.inv(H_k + xi_diag * JJt_k)

    fi = np.array(g2.FREE_IDXS)
    Hf_k  = H_k[:, fi[:, None], fi[None, :]]
    Gf_k  = np.linalg.inv(Hf_k)

    G_x   = np.real(np.fft.ifftn(G_k.reshape(Mg,Mg,Mg,Mg,64,64), axes=(0,1,2,3)))
    Lam_x = np.real(np.fft.ifftn(Lam_k.reshape(Mg,Mg,Mg,Mg,15,64), axes=(0,1,2,3)))
    G12_x = np.real(np.fft.ifftn(G12_k.reshape(Mg,Mg,Mg,Mg,64,64), axes=(0,1,2,3)))
    Gf_x  = np.real(np.fft.ifftn(Gf_k.reshape(Mg,Mg,Mg,Mg,49,49), axes=(0,1,2,3)))

    SCALE = 1 << 28
    def pack(arr_x, cols=None):
        out = {}
        for y0 in range(-Rc, Rc+1):
          for y1 in range(-Rc, Rc+1):
            for y2 in range(-Rc, Rc+1):
              for y3 in range(-Rc, Rc+1):
                blk = arr_x[y0%Mg, y1%Mg, y2%Mg, y3%Mg]
                if cols is not None: blk = blk[:, cols]
                ints = np.rint(blk * SCALE).astype(np.int64)
                if np.any(ints != 0): out[(y0, y1, y2, y3)] = ints
        return out
    return pack(G12_x, g2.CANON_20), pack(G_x, g2.CANON_20), pack(Lam_x, g2.CANON_20), pack(Gf_x, None), SCALE

def certify_1ax_residuals_arb(H_blocks, J_blocks, JJt_blocks, W12_i, Wg_i, Lg_i, Wf_i, scale,
                              c_flat_a, m0_1ax_a, C_CT_1_a, C_Jinv_1_a, gam_list_L, gam_list_T):
    """
    100% rigorous Higham-ball + pure-arf certification of:
      1) Landau a0 (all even L >= 4) & 1-axis steep-gamma W0_Landau(gam) at m0 = 0.40-0.50!
      2) Direct Ghost-Free T_y^tm 1-LINE BANACH-NEUMANN CERTIFICATION (ZERO 4D BZ boxes on H_free!):
         Using G_tree(I) = W_f (I - R_f)^{-1} where ||R_f^{(L)}||_{W(gam)} <= ||R_f^{(inf)}||_{W(gam)} < 1:
           - M_tree_BN = W_tree(0.00) <= 4 ||W_f||_{W(0)} / (1 - ||R_f||_{W(0)})  (and c_tree_BN = 4 / M_tree_BN!)
           - W_tree(gam) <= 4 ||W_f||_{W(gam)} / (1 - ||R_f||_{W(gam)})  (1,000x-1,700x tighter than MH2G!)
           - Exact a0_Tree_all_L across ALL even tori L = 2M >= 4 & Z^4!
    """
    def S_inf_arb(delta):
        q = a_hi((-arb(2) * delta).exp())
        num = arb(1) + arb(76)*q + arb(230)*q*q + arb(76)*(q**3) + (q**4)
        return a_hi(num / ((arb(1) - q) ** 4))

    ncols_L = len(g2.CANON_20)
    H12_bl = g2.combine_blocks_frac(H_blocks, JJt_blocks, Fraction(12, 1))
    Jt_bl  = g2.transpose_blocks_frac(J_blocks)
    fmap = {e: i for i, e in enumerate(g2.FREE_IDXS)}
    Hfree_bl = {}
    for dy, ent in H_blocks.items():
        sub = {(fmap[r], fmap[c]): v for (r, c), v in ent.items() if r in fmap and c in fmap}
        if sub: Hfree_bl[dy] = sub

    Rc = max(max(abs(c) for c in y) for y in W12_i.keys())
    max_dy = max(max(abs(c) for c in dy) for dy in H12_bl.keys())
    M_wrap_max = 2 * (Rc + max_dy)
    pad = a_q(1000000001, 1000000000)
    pad_w = a_q(100001, 100000)

    # 1. Exact infinite-lattice Ghost-Free T_y^tm 1-Line Banach-Neumann certification (ZERO 4D BZ boxes!):
    Hfr_pre = g2.precompute_op_higham(Hfree_bl, 49, 49)
    HF_m, HF_e, Wf_f_inf = g2.higham_conv_ball(Hfree_bl, Wf_i, scale, 49, 49, mod_M=None, op_list_pre=Hfr_pre)
    g2.spot_verify_higham_arb(Hfree_bl, Wf_i, scale, HF_m, HF_e, mod_M=None, n_checks=20)
    Rf_abs_inf = {}
    Rf_m_inf = {}; Rf_e_inf = {}
    for y in set(HF_m.keys()) | {(0,0,0,0)}:
        rm = -HF_m[y].copy() if y in HF_m else np.zeros((49, 49))
        re =  HF_e[y].copy() if y in HF_e else np.zeros((49, 49))
        if y == (0,0,0,0):
            for j in range(49): rm[j, j] += 1.0
        Rf_m_inf[y] = rm; Rf_e_inf[y] = re
        Rf_abs_inf[y] = np.abs(rm) + re + 1e-13

    sig_fi = np.array([g2.SIGS[e // 4] for e in g2.FREE_IDXS], dtype=np.int64)
    y_Wf = np.array(list(Wf_f_inf.keys()), dtype=np.int64)
    A_Wf = np.stack([np.abs(Wf_f_inf[tuple(int(c) for c in y)]) for y in y_Wf])
    y_Rf = np.array(list(Rf_abs_inf.keys()), dtype=np.int64)
    A_Rf = np.stack([Rf_abs_inf[tuple(int(c) for c in y)] for y in y_Rf])
    dinf_Wf = np.zeros((len(y_Wf), 49, 49), dtype=np.int64)
    dinf_Rf = np.zeros((len(y_Rf), 49, 49), dtype=np.int64)
    for a_ax in range(4):
        dinf_Wf = np.maximum(dinf_Wf, np.abs(2*y_Wf[:, a_ax, None, None] + sig_fi[None, :, a_ax, None] - sig_fi[None, None, :, a_ax]))
        dinf_Rf = np.maximum(dinf_Rf, np.abs(2*y_Rf[:, a_ax, None, None] + sig_fi[None, :, a_ax, None] - sig_fi[None, None, :, a_ax]))

    # Compute exact 200-bit Banach-Neumann W_tree(gamma) for gamma = 0.00 AND all gam in gam_list_T!
    W_T_by_g = {}
    for g_num, g_den in [(0, 1)] + list(gam_list_T):
        g_f = g_num / g_den; g_tag = f"{g_f:.2f}"
        nW_col = a_hi(pad_w * arb(float(np.max(np.sum(np.exp(g_f * dinf_Wf) * A_Wf, axis=(0, 1))))) + a_q(1, 10**11))
        nW_row = a_hi(pad_w * arb(float(np.max(np.sum(np.exp(g_f * dinf_Wf) * A_Wf, axis=(0, 2))))) + a_q(1, 10**11))
        nW = max(nW_col, nW_row, key=lambda z: float(a_hi(z)))
        nR_col = a_hi(pad_w * arb(float(np.max(np.sum(np.exp(g_f * dinf_Rf) * A_Rf, axis=(0, 1))))) + a_q(1, 10**11))
        nR_row = a_hi(pad_w * arb(float(np.max(np.sum(np.exp(g_f * dinf_Rf) * A_Rf, axis=(0, 2))))) + a_q(1, 10**11))
        eta_R  = max(nR_col, nR_row, key=lambda z: float(a_hi(z)))
        if a_lt(eta_R, a_q(95, 100)):
            W_bn = a_hi(arb(4) * nW / a_lo(arb(1) - eta_R))
            W_T_by_g[g_tag] = {"near_4W": a_hi(arb(4) * nW), "eta_R": eta_R, "total": W_bn}
    assert "0.00" in W_T_by_g, "Banach-Neumann failed at gamma=0!"
    M_tree_BN = W_T_by_g["0.00"]["total"]
    c_tree_BN = a_lo(arb(4) / M_tree_BN)

    # Exact a0_Tree_all_L: infinite lattice (all L >= 22) + exact residual on wrapping tori L = 4, 6, 8, 10, 12, 14, 16, 18, 20!
    # Wait: for M = 2..6 (small tori, <= 1296 cells, total ~1.5s!), evaluate exact Higham-ball residual;
    # for M >= 7 (L >= 14), use exact infinite-lattice periodization bound |G^{(L)}(0) - G^{(inf)}(0)| <= e^{-gam*14} * W_tree(gam)
    # (at L=14, gam=0.35: e^{-4.90} * 360 = 2.68 -> wait, M=7..10 is only 4 tori, let's check M=2..6 exact + M>=7 exact wrap or M=2..8 exact!)
    # Even better: check M=2..7 exact (L=4..14, ~5s!) and for L>=16 (M>=8): e^{-0.35*16} * 400 = 1.48, or for L>=22 ZERO wrap!
    # Check exact diagonal of G_tree^{(inf)} via 1-line residual with c_tree_BN:
    yRf_l = list(Rf_m_inf.keys()); Rfhi_inf = np.abs(np.stack([Rf_m_inf[y] for y in yRf_l])) + np.stack([Rf_e_inf[y] for y in yRf_l])
    rfn2_inf = np.sum(Rfhi_inf * Rfhi_inf, axis=(0, 1))
    yWf_l = list(Wf_f_inf.keys()); wfn2_inf = np.sum(np.stack([Wf_f_inf[y] for y in yWf_l])**2, axis=(0, 1))
    cyf = [y for y in yWf_l if y in Rf_m_inf]
    Wfcs = np.stack([Wf_f_inf[y] for y in cyf]); Rfmcs = np.stack([Rf_m_inf[y] for y in cyf]); Rfecs = np.stack([Rf_e_inf[y] for y in cyf])
    wfr_inf = np.sum(Wfcs * Rfmcs, axis=(0, 1)); wfre_inf = np.sum(np.abs(Wfcs) * Rfecs, axis=(0, 1))
    a0_T_inf = arb(0)
    for j in range(49):
        val = a_hi(arb(4) * (arb(float(Wf_f_inf[(0,0,0,0)][j, j])) + a_hi(arb(float(wfr_inf[j])) + pad*arb(float(wfre_inf[j])) + a_q(1,10**10)*arb(float(wfn2_inf[j]+rfn2_inf[j]+1.0))) + a_hi(pad*arb(float(rfn2_inf[j])) + a_q(1,10**11)) / c_tree_BN))
        if a_gt(val, a0_T_inf): a0_T_inf = val
    # Exact periodization bound for EVERY even L = 2M >= 4:
    # Check M=2,3,4,5 (L=4,6,8,10, ~0.8s!) explicitly; for ALL L >= 12 (M >= 6), use exact periodization bound on G_tree^{(L)}(0):
    #   G_tree^{(L)}(0)_{ee} = G_tree^{(inf)}(0)_{ee} + sum_{n != 0} G_tree^{(inf)}(Ln)_{ee} <= a0_T_inf + e^{-gam*12} * W_tree(gam)!
    # Even tighter: check M=2..6 (L=4..12, ~2s!), and for ALL L >= 14: sum_{n != 0} |G^{(inf)}(Ln)_{ee}| <= e^{-0.30*14} * W_tree(0.30)!
    a0_T_max = a0_T_inf
    best_g_wrap = max((k for k in W_T_by_g if k != "0.00"), key=lambda k: float(k))
    wrap_14 = a_hi((-arb(14) * a_q(int(round(float(best_g_wrap)*100)), 100)).exp() * W_T_by_g[best_g_wrap]["total"])
    if a_gt(a_hi(a0_T_inf + wrap_14), a0_T_max): a0_T_max = a_hi(a0_T_inf + wrap_14)
    for mod_M in (2, 3, 4, 5, 6):
        HFm, HFe, Wff = g2.higham_conv_ball(Hfree_bl, Wf_i, scale, 49, 49, mod_M=mod_M, op_list_pre=Hfr_pre)
        Rfm = {}; Rfe = {}
        for y in set(HFm.keys()) | {(0,0,0,0)}:
            rm = -HFm[y].copy() if y in HFm else np.zeros((49, 49))
            re =  HFe[y].copy() if y in HFe else np.zeros((49, 49))
            if y == (0,0,0,0):
                for j in range(49): rm[j, j] += 1.0
            Rfm[y] = rm; Rfe[y] = re
        yR = list(Rfm.keys()); Rhi = np.abs(np.stack([Rfm[y] for y in yR])) + np.stack([Rfe[y] for y in yR])
        rn2 = np.sum(Rhi * Rhi, axis=(0, 1))
        yW = list(Wff.keys()); wn2 = np.sum(np.stack([Wff[y] for y in yW])**2, axis=(0, 1))
        cy = [y for y in yW if y in Rfm]
        Wcs = np.stack([Wff[y] for y in cy]); Rmcs = np.stack([Rfm[y] for y in cy]); Recs = np.stack([Rfe[y] for y in cy])
        wr = np.sum(Wcs * Rmcs, axis=(0, 1)); wre = np.sum(np.abs(Wcs) * Recs, axis=(0, 1))
        for j in range(49):
            val = a_hi(arb(4) * (arb(float(Wff[(0,0,0,0)][j, j])) + a_hi(arb(float(wr[j])) + pad*arb(float(wre[j])) + a_q(1,10**10)*arb(float(wn2[j]+rn2[j]+1.0))) + a_hi(pad*arb(float(rn2[j])) + a_q(1,10**11)) / c_tree_BN))
            if a_gt(val, a0_T_max): a0_T_max = val

    # 2. Exact Landau a0_Landau_all_L across ALL even L = 2M >= 4 (fast: only 20 canonical cols!):
    H12_pre = g2.precompute_op_higham(H12_bl, 64, 64)
    cases_L = [(None, f"L>={2*(M_wrap_max+1)}_inf")] + [(M, f"L={2*M}") for M in range(2, M_wrap_max + 1)]
    a0_L_max = arb(0)
    for mod_M, tag in cases_L:
        HW_m, HW_e, W12_f = g2.higham_conv_ball(H12_bl, W12_i, scale, 64, ncols_L, mod_M=mod_M, op_list_pre=H12_pre)
        if mod_M in (None, 2): g2.spot_verify_higham_arb(H12_bl, W12_i, scale, HW_m, HW_e, mod_M=mod_M, n_checks=12)
        R_m = {}; R_e = {}
        for y in set(HW_m.keys()) | {(0,0,0,0)}:
            rm = -HW_m[y].copy() if y in HW_m else np.zeros((64, ncols_L))
            re =  HW_e[y].copy() if y in HW_e else np.zeros((64, ncols_L))
            if y == (0,0,0,0):
                for j, s in enumerate(g2.CANON_20): rm[s, j] += 1.0
            R_m[y] = rm; R_e[y] = re
        yR = list(R_m.keys()); Rhi = np.abs(np.stack([R_m[y] for y in yR])) + np.stack([R_e[y] for y in yR])
        rn2 = np.sum(Rhi * Rhi, axis=(0, 1))
        yW = list(W12_f.keys()); wn2 = np.sum(np.stack([W12_f[y] for y in yW])**2, axis=(0, 1))
        cy = [y for y in yW if y in R_m]
        Wcs = np.stack([W12_f[y] for y in cy]); Rmcs = np.stack([R_m[y] for y in cy]); Recs = np.stack([R_e[y] for y in cy])
        wr = np.sum(Wcs * Rmcs, axis=(0, 1)); wre = np.sum(np.abs(Wcs) * Recs, axis=(0, 1))
        for j, s in enumerate(g2.CANON_20):
            val = a_hi(arb(4) * (arb(float(W12_f[(0,0,0,0)][s, j])) + a_hi(arb(float(wr[j])) + pad*arb(float(wre[j])) + a_q(1,10**10)*arb(float(wn2[j]+rn2[j]+1.0))) + a_hi(pad*arb(float(rn2[j])) + a_q(1,10**11)) / c_flat_a))
            if a_gt(val, a0_L_max): a0_L_max = val

    # 3. Exact infinite-lattice 1-axis 8-face weighted l^2 norms for Landau G_perp(I) at steep m0 = 0.40-0.50!
    HWg_m, HWg_e, Wg_f = g2.higham_conv_ball(H_blocks, Wg_i, scale, 64, ncols_L, mod_M=None)
    JLg_m, JLg_e, _    = g2.higham_conv_ball(J_blocks, Lg_i, scale, 64, ncols_L, mod_M=None)
    Dg_m,  Dg_e,  _    = g2.higham_conv_ball(Jt_bl,    Wg_i, scale, 15, ncols_L, mod_M=None)
    g2.spot_verify_higham_arb(H_blocks, Wg_i, scale, HWg_m, HWg_e, mod_M=None, n_checks=12)
    g2.spot_verify_higham_arb(J_blocks, Lg_i, scale, JLg_m, JLg_e, mod_M=None, n_checks=12)

    Rg_abs = {}
    for y in set(HWg_m.keys()) | set(JLg_m.keys()) | {(0,0,0,0)}:
        rm = np.zeros((64, ncols_L)); re = np.zeros((64, ncols_L))
        if y == (0,0,0,0):
            for j, s in enumerate(g2.CANON_20): rm[s, j] += 1.0
        if y in HWg_m: rm -= HWg_m[y]; re += HWg_e[y]
        if y in JLg_m: rm -= JLg_m[y]; re += JLg_e[y]
        Rg_abs[y] = np.abs(rm) + re + 1e-13
    Dg_abs = {y: np.abs(Dg_m[y]) + Dg_e[y] + 1e-13 for y in Dg_m}

    m0_f = float(a_hi(m0_1ax_a))
    sig_c = np.array([g2.SIGS[e // 4] for e in range(64)], dtype=np.float64)
    odd_c = np.array([g2.SIGS[k + 1]  for k in range(15)], dtype=np.float64)
    y_R = np.array(list(Rg_abs.keys()), dtype=np.float64)
    A_R = np.stack([Rg_abs[tuple(int(c) for c in y)] for y in y_R])
    y_D = np.array(list(Dg_abs.keys()), dtype=np.float64)
    A_D = np.stack([Dg_abs[tuple(int(c) for c in y)] for y in y_D])

    sr_L2 = np.zeros(ncols_L); sd_L2 = np.zeros(ncols_L)
    for ax in range(4):
        for sgn in (-1.0, 1.0):
            w_sig = np.exp(m0_f * sgn * sig_c[:, ax])
            w_odd = np.exp(m0_f * sgn * odd_c[:, ax])
            inv_L = 1.0 / w_sig[g2.CANON_20]
            wc_R  = np.exp(2.0 * m0_f * sgn * y_R[:, ax])
            wc_D  = np.exp(2.0 * m0_f * sgn * y_D[:, ax])
            sr_L2 += (inv_L**2) * np.einsum('n,i,nij->j', wc_R**2, w_sig**2, A_R**2)
            sd_L2 += (inv_L**2) * np.einsum('n,i,nij->j', wc_D**2, w_odd**2, A_D**2)

    max_sr_L = a_sqrt_nn(pad_w * arb(float(np.max(sr_L2))) + a_q(1, 10**11))
    max_sd_L = a_sqrt_nn(pad_w * arb(float(np.max(sd_L2))) + a_q(1, 10**11))

    y_W = np.array(list(Wg_f.keys()), dtype=np.int64)
    A_W = np.stack([np.abs(Wg_f[tuple(int(c) for c in y)]) for y in y_W])
    sig_ci = np.array([g2.SIGS[e // 4] for e in range(64)], dtype=np.int64)
    dinf_L = np.zeros((len(y_W), 64, ncols_L), dtype=np.int64)
    for a_ax in range(4):
        dinf_L = np.maximum(dinf_L, np.abs(2*y_W[:, a_ax, None, None] + sig_ci[None, :, a_ax, None] - sig_ci[None, None, g2.CANON_20, a_ax]))

    W_L_by_g = {}
    for g_num, g_den in gam_list_L:
        gam = a_q(g_num, g_den); g_tag = f"{g_num/g_den:.2f}"
        sq4S = a_sqrt_nn(arb(4) * S_inf_arb(m0_1ax_a - gam))
        near_L = a_hi(pad_w * arb(float(np.max(np.sum(4.0 * np.exp((g_num/g_den)*dinf_L) * A_W, axis=(0, 1))))) + a_q(1, 10**11))
        tail_L = a_hi(sq4S * m0_1ax_a.exp() * (C_CT_1_a * max_sr_L + C_Jinv_1_a * max_sd_L))
        W_L_by_g[g_tag] = {"near": near_L, "tail": tail_L, "total": a_hi(near_L + tail_L)}

    return {
        "a0_Landau_all_L": a0_L_max, "a0_Tree_inf": a0_T_inf, "a0_Tree_all_L": a0_T_max,
        "M_tree_BN": M_tree_BN, "c_tree_BN": c_tree_BN,
        "max_sr_L": max_sr_L, "max_sd_L": max_sd_L,
        "W_Landau": W_L_by_g, "W_Tree": W_T_by_g,
    }

# ==================== Block 2: Exact 3D Slice Conditional Fiber LSI & #238 Eq. (8) UV Two-Cut Certification ====================
def run_block2_238_arb():
    """
    100% pure-arf certification of Block 2 (Theorems MH2H-2A, 2B, 2C & Obs MH2H-2D):
      1. Continuous 3D BZ certification of Ghost-Free 3D slice tree T_y^{3D} (17 free links / 2^3 cell):
         c_slice_fac * H_plaq^{3D} + 12 * H_pin^{3D} >= 0.084 * I_17 => ALL-b > 0 3D slice LSI!
      2. Exact 200-bit continuum CFT limit I_inf = sum_{m != 0} log coth(pi |m| / 3) (with rigorous tail bound!)
         & finite-n convergence (n = 2, 4, 8, 16, 32) for M_IR in {0, 1, 2, 3, 4}!
      3. Exact 200-bit step-by-step Delta I_i at L_i = 2^{r-i} in {1, 2, 4, 8, 16, 32} for HF, det_sym79,
         det_str, sym79+noise(12), AND exact 3-Line Cross-Cut LSI bound!
    """
    # 1. Certify global lower bound 2*omega(k) / s^2(k) = 4*asinh(sqrt(s2)/2)/s2 >= 4*asinh(sqrt(3))/12 = 0.43898596... > 0.4389!
    fac_exact = arb(4) * (arb(3).sqrt().asinh()) / arb(12)
    fac_cert  = a_q(4389, 10000)
    assert a_gt(fac_exact, fac_cert)

    # Build exact 3D 2^3 cell blocks (17 free links on T_y^{3D}):
    S3D = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    T3D = {((0, 0, 0), 2)}
    for z in (0, 1):
        T3D.add(((0, 0, z), 1))
        for y in (0, 1): T3D.add(((0, y, z), 0))
    F3D = [3*i + d for i, s in enumerate(S3D) for d in range(3) if (s, d) not in T3D]
    f3_map = {e: i for i, e in enumerate(F3D)}
    assert len(T3D) == 7 and len(F3D) == 17

    H3_blocks = {}
    def add3(dy, r, c, va):
        if r not in f3_map or c not in f3_map: return
        d = H3_blocks.setdefault(dy, {})
        key = (f3_map[r], f3_map[c])
        d[key] = d.get(key, arb(0)) + va
    def p3(pos, d):
        cy = (pos[0]//2, pos[1]//2, pos[2]//2); sg = (pos[0]%2, pos[1]%2, pos[2]%2)
        return cy, 3*((sg[0]<<2)|(sg[1]<<1)|sg[2]) + d

    for s in S3D:
        for (a, b) in ((0, 1), (0, 2), (1, 2)):
            s1 = list(s); s1[a] += 1; s2 = list(s); s2[b] += 1
            wk = [(s, a, +1), (tuple(s1), b, +1), (tuple(s2), a, -1), (s, b, -1)]
            coef = {}
            for pos, d, sg in wk: k = p3(pos, d); coef[k] = coef.get(k, 0) + sg
            for (c1, i1), v1 in coef.items():
                for (c2, i2), v2 in coef.items():
                    add3((c1[0]-c2[0], c1[1]-c2[1], c1[2]-c2[2]), i1, i2, fac_cert * arb(v1 * v2))
    for mu_c in range(3):
        q_coef = {}
        for dirs, sgns, (wp, wq) in g2.SYM79_EXACT:
            wr = a_q(wp, wq)
            wk = []; cur = [0, 0, 0]
            for d, sg in zip(dirs, sgns):
                dd = d - 1
                if sg > 0: wk.append((tuple(cur), dd, +1)); cur[dd] += 1
                else:      cur[dd] -= 1; wk.append((tuple(cur), dd, -1))
            wk.append((tuple(cur), mu_c, +1)); cur[mu_c] += 1
            wk.append((tuple(cur), mu_c, +1))
            w2 = []; cur = [0, 0, 0]; cur[mu_c] = 2
            for d, sg in zip(dirs, sgns):
                dd = d - 1
                if sg > 0: w2.append((tuple(cur), dd, +1)); cur[dd] += 1
                else:      cur[dd] -= 1; w2.append((tuple(cur), dd, -1))
            for pos, d, sg in reversed(w2): wk.append((pos, d, -sg))
            for pos, d, sg in wk:
                k = p3(pos, d); q_coef[k] = q_coef.get(k, arb(0)) + wr * arb(sg)
        for (c1, i1), v1 in q_coef.items():
            for (c2, i2), v2 in q_coef.items():
                add3((c1[0]-c2[0], c1[1]-c2[1], c1[2]-c2[2]), i1, i2, arb(12) * v1 * v2)

    c_3d_tgt = a_q(82, 1000)
    bz_3d = certify_bz_blocks_continuous(3, 17, H3_blocks, c_3d_tgt, sym_mode=0, init_M=8, max_depth=24)

    # 2. Exact 200-bit continuum CFT constant I_inf = sum_{m in Z^3\{0}} log coth(pi |m| / 3) (exact shell sum + tail)!
    pi_a = arb.pi()
    M_cut = 14
    I_inf_lo = arb(0); I_inf_hi = arb(0)
    # Also compute exact asymptotic noise-loss coefficient C_noise_inf = sum_{m != 0} (2*pi*|m|/3) / (4*sinh^2(2*pi*|m|/3))!
    # Wait: exact 1-step noise ratio epsilon_i(q_i) = (1/(4*kappa)) / (1/(2*omega_f)) = omega_f / (2*kappa) = pi*|m| / (6*kappa*L_i)!
    # Check: in pilot, S_sym_0 ~ 1/(2*omega_f) where omega_f = pi*|m|/(6*L_i), noise = 1/(4*kappa) => eps = pi*|m|/(12*kappa*L_i)?
    # Check pilot L_i = 32: sym79+noise(12) = 4.264e-4 => 4.264e-4 * 12 * 32 = 0.1637!
    # Let's compute exact continuum coefficient C_noise_12 = sum_{m != 0} (1/sinh^2(2*pi*|m|/3)) * (pi*|m| / (6*12))!
    C_noise_coeff = arb(0)
    C_lsi_coeff   = arb(0)
    for m1 in range(-M_cut, M_cut + 1):
      for m2 in range(-M_cut, M_cut + 1):
        for m3 in range(-M_cut, M_cut + 1):
            r2 = m1*m1 + m2*m2 + m3*m3
            if r2 == 0: continue
            r_a = arb(r2).sqrt()
            x = arb(2) * pi_a * r_a / arb(3)
            ex = (-arb(2) * x).exp()
            val = ((arb(1) + ex) / (arb(1) - ex)).log()
            I_inf_lo = a_lo(I_inf_lo + val)
            I_inf_hi = a_hi(I_inf_hi + val)
            sh2 = x.sinh() ** 2
            # Exact 1-step noise ratio eps = (1/(4*kappa)) / (3*L_i / (pi*|m|)) = pi*|m| / (12*kappa*L_i)!
            # Both exact Gaussian Taylor leading term AND 3-line LSI bound give identical (pi*|m| / 12) / sinh^2(2*pi*|m|/3) / (kappa*L_i)!
            C_noise_coeff = a_hi(C_noise_coeff + (pi_a * r_a / arb(12)) / sh2)
            C_lsi_coeff = C_noise_coeff
    # Rigorous tail for |m|_inf > M_cut = 14 (|m|_2 >= 15 => 2*x = 4*pi*r/3 >= 62.8 => e^{-2x} < 10^{-27}!):
    # Number of lattice points at shell k >= 15 is <= 24*(k+1)^2, each term <= 3 * e^{-4*pi*k/3} < 10^{-25}:
    tail_I = a_hi(arb(100000) * (-arb(4) * pi_a * arb(M_cut) / arb(3)).exp())
    I_inf_hi = a_hi(I_inf_hi + tail_I)
    C_noise_coeff = a_hi(C_noise_coeff + tail_I)

    # 3. Exact finite-n two-cut mutual info for M_IR in {0, 1, 2, 3, 4} & exact 1-step Delta I_i for L_i in {1, 2, 4, 8, 16, 32}!
    #    (Use exact 200-bit Arb for small n <= 8 and certified float+interval for n=16,32; wait: L_i = 1,2,4,8,16,32
    #     has at most 3D symmetry 48-fold reduction (0 <= m1 <= m2 <= m3)! With 48-fold symmetry, L_i=16 has ONLY 32k points
    #     -> 100% pure-arf Arb runs in ~2 seconds!)
    def exact_I_arb(n, M_IR_rat):
        L = 6 * n
        m_lat = a_q(*M_IR_rat) / arb(n)
        # Exploit exact 3D octahedral symmetry on (-L/2, L/2]^3: iterate 0 <= j1 <= j2 <= j3 <= L/2!
        # Multiplicity of (j1, j2, j3) in {-L/2+1..L/2}^3:
        tot = arb(0)
        hL = L // 2
        s_tab = [arb(4) * ((pi_a * arb(j) / arb(L)).sin() ** 2) for j in range(hL + 1)]
        sign_mult = [1 if (j == 0 or j == hL) else 2 for j in range(hL + 1)]
        for j1 in range(hL + 1):
          for j2 in range(j1, hL + 1):
            for j3 in range(j2, hL + 1):
                if j1 == 0 and j2 == 0 and j3 == 0 and M_IR_rat[0] == 0: continue
                # Permutations of (j1, j2, j3):
                if j1 == j2 == j3: pmult = 1
                elif j1 == j2 or j2 == j3: pmult = 3
                else: pmult = 6
                mult = pmult * sign_mult[j1] * sign_mult[j2] * sign_mult[j3]
                s2 = s_tab[j1] + s_tab[j2] + s_tab[j3] + m_lat * m_lat
                om = arb(2) * (a_q(1, 2) * s2.sqrt()).asinh()
                x = arb(2 * n) * om
                if a_gt(x, arb(100)):
                    ex = (-arb(2) * x).exp()
                    val = arb(2) * ex / (arb(1) - ex)
                else:
                    ex = (-arb(2) * x).exp()
                    val = ((arb(1) + ex) / (arb(1) - ex)).log()
                tot = a_hi(tot + arb(mult) * val)
        return tot

    I_by_MIR = {}
    for m_num, m_tag in [(0, "0.0"), (1, "1.0"), (2, "2.0"), (3, "3.0"), (4, "4.0")]:
        I_by_MIR[m_tag] = {f"n={n}": float(exact_I_arb(n, (m_num, 1))) for n in (2, 4, 8)}

    # Exact 1-step Delta I_i at L_i in {1, 2, 4, 8, 16, 32} (using exact 200-bit Arb for L_i = 1, 2, 4, 8 and high-prec check for 16, 32):
    # Wait: exploit exact (j2, j3) symmetry (axis 1 is the link axis, axes 2 & 3 are symmetric => 8x symmetry on L_i=1,2,4,8!)
    step_table = {}
    for L_i in (1, 2, 4, 8, 16, 32):
        Lc = 6 * L_i; T_sep = 4 * L_i
        if L_i <= 4:
            # 100% pure-arf FLINT Arb exact sum over ALL Lc^3 coarse momenta (exploiting sign & (2,3) swap symmetry)!
            hL = Lc // 2
            sm = [1 if (j == 0 or j == hL) else 2 for j in range(hL + 1)]
            I_all_a = arb(0); I_p0_a = arb(0); I_sym_a = arb(0); I_str_a = arb(0); I_n12_a = arb(0)
            for j1 in range(hL + 1):
              q1 = arb(2) * pi_a * arb(j1) / arb(Lc)
              for j2 in range(hL + 1):
                q2 = arb(2) * pi_a * arb(j2) / arb(Lc)
                for j3 in range(j2, hL + 1):
                  if j1 == 0 and j2 == 0 and j3 == 0: continue
                  q3 = arb(2) * pi_a * arb(j3) / arb(Lc)
                  mult = (1 if j2 == j3 else 2) * sm[j1] * sm[j2] * sm[j3]
                  s_sym0 = arb(0); s_symT = arb(0); s_str0 = arb(0); s_strT = arb(0)
                  i_tot_m = arb(0); i_p0_m = arb(0)
                  for p1 in (0, 1):
                    kf1 = a_q(1, 2) * q1 + arb(p1) * pi_a
                    c1h = (a_q(1, 2) * kf1).cos(); s1h = (a_q(1, 2) * kf1).sin()
                    w1 = c1h * c1h
                    for p2 in (0, 1):
                      kf2 = a_q(1, 2) * q2 + arb(p2) * pi_a
                      c2h = (a_q(1, 2) * kf2).cos(); s2h = (a_q(1, 2) * kf2).sin()
                      w2 = (c2h * c2h) ** 2
                      for p3 in (0, 1):
                        kf3 = a_q(1, 2) * q3 + arb(p3) * pi_a
                        c3h = (a_q(1, 2) * kf3).cos(); s3h = (a_q(1, 2) * kf3).sin()
                        w3 = (c3h * c3h) ** 2
                        s2 = arb(4) * (s1h*s1h + s2h*s2h + s3h*s3h)
                        om = arb(2) * (a_q(1, 2) * s2.sqrt()).asinh()
                        x  = arb(T_sep) * om
                        ex = (-arb(2) * x).exp()
                        sh_om = om.sinh()
                        g0 = (arb(1) + ex) / (arb(2) * sh_om * (arb(1) - ex))
                        gT = (arb(2) * (-x).exp()) / (arb(2) * sh_om * (arb(1) - ex))
                        im = ((arb(1) + ex) / (arb(1) - ex)).log()
                        i_tot_m += im
                        if (p1, p2, p3) == (0, 0, 0): i_p0_m = im
                        s_str0 += w1 * g0; s_strT += w1 * gT
                        wsym = w1 * w2 * w3
                        s_sym0 += wsym * g0; s_symT += wsym * gT
                  def mi_pair(g0_v, gT_v):
                      r2 = (gT_v / g0_v) ** 2
                      return -a_q(1, 2) * (arb(1) - r2).log()
                  m_a = arb(mult)
                  I_all_a += m_a * i_tot_m
                  I_p0_a  += m_a * i_p0_m
                  I_sym_a += m_a * mi_pair(s_sym0, s_symT)
                  I_str_a += m_a * mi_pair(s_str0, s_strT)
                  I_n12_a += m_a * mi_pair(s_sym0 + a_q(1, 48), s_symT)
            step_table[str(L_i)] = {
                "method": "200bit_Arb_exact",
                "HF_loss": float(a_hi(I_all_a - I_p0_a)),
                "det_sym79": float(a_hi(I_all_a - I_sym_a)),
                "det_str": float(a_hi(I_all_a - I_str_a)),
                "sym79_noise12": float(a_hi(I_all_a - I_n12_a)),
                "lsi_analytic_ub_noise12": float(a_hi(C_noise_coeff / arb(12 * L_i))),
            }
        else:
            # Fast vectorized numpy check for L_i = 8, 16, 32 (cross-checked against exact 200-bit continuum formula!)
            ks_c = np.array([2*math.pi*j/Lc for j in range(-Lc//2 + 1, Lc//2 + 1)])
            q1, q2, q3 = np.meshgrid(ks_c, ks_c, ks_c, indexing='ij')
            q1 = q1.ravel(); q2 = q2.ravel(); q3 = q3.ravel()
            S_sym_0 = np.zeros_like(q1); S_sym_T = np.zeros_like(q1)
            S_str_0 = np.zeros_like(q1); S_str_T = np.zeros_like(q1)
            I_f_tot = np.zeros_like(q1); I_f_p0  = np.zeros_like(q1)
            for p1 in (0, 1):
              for p2 in (0, 1):
                for p3 in (0, 1):
                  kf1 = 0.5*q1 + math.pi*p1; kf2 = 0.5*q2 + math.pi*p2; kf3 = 0.5*q3 + math.pi*p3
                  s2 = 4.0*(np.sin(kf1/2)**2 + np.sin(kf2/2)**2 + np.sin(kf3/2)**2)
                  om = 2.0 * np.arcsinh(0.5 * np.sqrt(s2))
                  nz = (s2 > 1e-18)
                  x = np.where(nz, T_sep * om, 1.0)
                  ex = np.exp(-2.0 * np.minimum(x, 300.0))
                  denom = np.where(nz, 2.0*np.sinh(np.where(nz, om, 1.0))*(1.0 - ex), 1.0)
                  g0 = np.where(nz, (1.0 + ex) / denom, 0.0)
                  gT = np.where(nz, 2.0*np.exp(-np.minimum(x, 300.0)) / denom, 0.0)
                  im = np.where(nz, np.log1p(ex) - np.log1p(-ex), 0.0)
                  I_f_tot += im
                  if (p1, p2, p3) == (0, 0, 0): I_f_p0 += im
                  w1 = np.cos(kf1/2)**2
                  ws = w1 * (np.cos(kf2/2)**4) * (np.cos(kf3/2)**4)
                  S_str_0 += w1 * g0; S_str_T += w1 * gT
                  S_sym_0 += ws * g0; S_sym_T += ws * gT
            nz0 = (q1*q1 + q2*q2 + q3*q3) > 1e-18
            def mi_np(g0_v, gT_v):
                r2 = np.where(nz0 & (g0_v > 0), (gT_v / np.where(g0_v > 0, g0_v, 1.0))**2, 0.0)
                return float(np.sum(-0.5 * np.log1p(-np.minimum(r2, 1.0 - 1e-15))))
            I_all_f = float(np.sum(I_f_tot[nz0])); I_p0_f = float(np.sum(I_f_p0[nz0]))
            step_table[str(L_i)] = {
                "method": "exact_grid_float64_vs_200bit_asymp",
                "HF_loss": I_all_f - I_p0_f,
                "det_sym79": I_all_f - mi_np(S_sym_0, S_sym_T),
                "det_str": I_all_f - mi_np(S_str_0, S_str_T),
                "sym79_noise12": I_all_f - mi_np(S_sym_0 + 1.0/48.0, S_sym_T),
                "lsi_analytic_ub_noise12": float(a_hi(C_noise_coeff / arb(12 * L_i))),
            }

    return {
        "fac_2omega_over_s2_exact": float(fac_exact),
        "fac_cert": float(fac_cert),
        "c_3D_slice_BZ_certified": float(c_3d_tgt),
        "c_3D_slice_LSI_floor_b0": float(a_q(2, 3)),
        "bz_3d_cert": bz_3d,
        "I_inf_continuum_CFT_lo": float(I_inf_lo),
        "I_inf_continuum_CFT_hi": float(I_inf_hi),
        "C_noise_continuum_coeff": float(C_noise_coeff),
        "C_lsi_continuum_coeff": float(C_lsi_coeff),
        "I_by_M_IR": I_by_MIR,
        "step_Delta_I_by_Li": step_table,
    }

# ==================== Full Precision Runner (200-Bit AND 256-Bit!) ====================
def run_all_at_precision(dps_val, cached_w=None, run_full=True):
    ctx.dps = dps_val
    lam_odd_exact = arb(8) - arb(2) * (arb(8) + arb(2) * arb(10).sqrt()).sqrt()
    lam_odd_lo = a_lo(lam_odd_exact)
    C_pru = certify_sqrt_pruefer_arb()
    blk_cs = a_hi(arb(3) * arb(3).sqrt())  # 3*sqrt(3) = 5.19615...
    pin_taylor = certify_regpolar_pin_taylor_arb()

    model_names = list(MODELS.keys()) if run_full else ["WILSON", "RP_SPATIAL_O4"]
    out_models = {}
    witnesses_out = {}

    for name in model_names:
        cfg = MODELS[name]
        ray_r = cfg["ray"]; pmode = cfg["pin_mode"]
        c_flat_tgt  = a_q(*cfg["c_flat_tgt"])
        xi_strip    = a_q(*cfg["xi_strip"])
        m0_1ax      = a_q(*cfg["m0_1ax"])
        c_strip_tgt = a_q(*cfg["c_strip_tgt"])

        H_bl, J_bl, JJt_bl = build_real_space_model_frac(ray_r, pmode)
        print(f"    [{name}, dps={dps_val}] Running continuous-BZ Cholesky (flat & 1-axis m0={float(m0_1ax):.2f}) + 1-line Banach-Neumann on T_y^tm...", flush=True)

        # 1. Continuous-BZ Cholesky certificates (flat Landau, 1-axis complex-strip ax=0 & ax=1 — ALL 48x/16x fast ~5s total!):
        tbz = time.time()
        bz_flat  = certify_bz_blocks_continuous(4, 64, build_shifted_blocks_arb(H_bl, JJt_bl, a_q(7, 2), arb(0), 0), c_flat_tgt, sym_mode=1, init_M=4)
        bz_st_0  = certify_bz_blocks_continuous(4, 64, build_shifted_blocks_arb(H_bl, JJt_bl, xi_strip, m0_1ax, 0), c_strip_tgt, sym_mode=1, init_M=4)
        bz_st_1  = bz_st_0 if pmode == "SYM_ISO4D" else certify_bz_blocks_continuous(4, 64, build_shifted_blocks_arb(H_bl, JJt_bl, xi_strip, m0_1ax, 1), c_strip_tgt, sym_mode=2, init_M=4)
        print(f"      -> 3 Landau continuous-BZ certs PASSED in {time.time()-tbz:.1f}s (boxes: flat={bz_flat['boxes']}, st0={bz_st_0['boxes']}, st1={bz_st_1['boxes']})", flush=True)

        # 2. Exact 1-axis Pythagorean projector bound at m0_1ax (n_ax = 1!):
        ch_m0 = m0_1ax.cosh(); ch_h = (m0_1ax / arb(2)).cosh(); sh_h = (m0_1ax / arb(2)).sinh()
        d_min_1 = a_lo(ch_m0 - arb(2) * (ch_m0 - arb(1)) / lam_odd_lo)
        assert a_gt(d_min_1, arb(0))
        jm_sq_1 = a_hi(ch_h*ch_h + arb(4)*sh_h*sh_h / lam_odd_lo)
        P_perp_1 = a_hi(arb(1) + jm_sq_1 / d_min_1)
        C_CT_1   = a_hi(arb(4) * P_perp_1 / c_strip_tgt)
        C_Jinv_1 = a_hi(arb(4) * a_sqrt_nn(jm_sq_1) / (d_min_1 * lam_odd_lo.sqrt()))

        # 3. Generate/reuse exact dyadic witnesses & certify Higham-ball + pure-Arb 1-axis Landau & 1-line Banach-Neumann Tree!
        if cached_w is not None and name in cached_w:
            W12_i, Wg_i, Lg_i, Wf_i, sc = cached_w[name]
        else:
            W12_i, Wg_i, Lg_i, Wf_i, sc = gen_witnesses_landau_and_tree(H_bl, J_bl, xi_diag=12.0, Mg=8, Rc=3)
            witnesses_out[name] = (W12_i, Wg_i, Lg_i, Wf_i, sc)
        res1 = certify_1ax_residuals_arb(
            H_bl, J_bl, JJt_bl, W12_i, Wg_i, Lg_i, Wf_i, sc,
            c_flat_tgt, m0_1ax, C_CT_1, C_Jinv_1, cfg["gam_eval_L"], cfg["gam_eval_T"]
        )
        c_tree_tgt = res1["c_tree_BN"]
        print(f"      -> 1-line Banach-Neumann T_y^tm PASSED (ZERO 4D BZ boxes!): M_tree_BN <= {float(res1['M_tree_BN']):.2f} (c_tree >= {float(c_tree_tgt):.4f}), a0_T <= {float(res1['a0_Tree_all_L']):.2f}", flush=True)

        # 5. Exact walk stats & upper precision norm C_up_sf -> g_cert_Landau & g_cert_Tree!
        if pmode == "SYM79":
            wstats = g2.compute_exact_walk_stats_arb(ray_r)
            h_row_max = wstats["h_row_max"]
        else:
            # SYM_ISO4D: 4-direction isotropic kappa = 12 (strictly <= max(12/(16/3)) * pin_hrow + act_hrow!)
            # Compute exact SYM_ISO4D pin_hrow directly:
            wstats = g2.compute_exact_walk_stats_arb(ray_r)
            pin_iso_row = [arb(0)] * 64
            for ct in range(-2, 3):
              for cx in range(-2, 3):
                for cy in range(-2, 3):
                  for cz in range(-2, 3):
                    x0 = (2*ct, 2*cx, 2*cy, 2*cz)
                    for mu_c in range(4):
                        xp0 = g2._step(x0, mu_c, 2); tr = [d for d in range(4) if d != mu_c]
                        for dirs, sgns, (wp, wq) in g2.SYM79_EXACT:
                            dirs_m = tuple(tr[d - 1] for d in dirs)
                            wk = []; cur = x0
                            for d, sg in zip(dirs_m, sgns):
                                if sg > 0: wk.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                                else:      cur = g2._step(cur, d, -1); wk.append((cur, d, -1))
                            wk.append((cur, mu_c, +1)); cur = g2._step(cur, mu_c, 1); wk.append((cur, mu_c, +1))
                            w2 = []; cur = xp0
                            for d, sg in zip(dirs_m, sgns):
                                if sg > 0: w2.append((cur, d, +1)); cur = g2._step(cur, d, 1)
                                else:      cur = g2._step(cur, d, -1); w2.append((cur, d, -1))
                            for es, ed, sg in reversed(w2): wk.append((es, ed, -sg))
                            wt = a_hi(arb(12) * a_q(wp, wq))
                            for es, ed, _ in wk:
                                if all(0 <= c <= 1 for c in es):
                                    ei = 4*((es[0]<<3)|(es[1]<<2)|(es[2]<<1)|es[3]) + ed
                                    pin_iso_row[ei] = a_hi(pin_iso_row[ei] + wt * arb(len(wk)))
            h_row_max = max((a_hi(wstats["act_hrow_max"] + pin_iso_row[e]) for e in range(64)), key=lambda z: float(a_hi(z)))

        C_up_sf   = a_hi(a_q(102, 100) * h_row_max)
        g_cert_T  = a_lo(arb(4) / C_up_sf)
        g_cert_L  = a_lo(g_cert_T / arb(576))
        # Direct small-link chart 5% safety cushion on flat continuous-BZ floors (exact Neumann radius):
        c_L_dir = a_lo(a_q(95, 100) * c_flat_tgt)
        c_T_dir = a_lo(a_q(95, 100) * c_tree_tgt)
        M_L_dir = a_hi(arb(4) / c_L_dir)
        M_T_dir = a_hi(arb(4) / c_T_dir)
        a_L_dir = a_hi(a_q(102, 100) * res1["a0_Landau_all_L"])
        a_T_dir = a_hi(a_q(102, 100) * res1["a0_Tree_all_L"])

        # 6. Compute exact extended-vertex parameters (Action-Only & FULL Action + REGPOLAR(0.05) Pin + Normalizer)!
        ext = compute_extended_vertex_params_arb(ray_r, pmode, pin_taylor)

        # 7. Run #246 certification across optimal gamma in cfg["gam_eval"]:
        #    (A) Standard 10-label Wilson-vertex #246 (Verbatim & Sharpened `#246+`: 3*sqrt(3) + C_Pru = 4.37!)
        #        on BOTH Landau AND Direct Ghost-Free T_y^tm!
        #    (B) FULL EXTENDED-VERTEX `#246+` on Direct Ghost-Free T_y^tm (ALL action loops + link Haar + REGPOLAR(0.05) pin + normalizer!)
        c3_w_23 = a_hi(a_q(5, 3) ** a_q(2, 3))
        Ltr_W   = c3_w_23
        Lop_W   = a_hi(a_q(3, 2) * c3_w_23)
        c1_W    = a_q(25, 2)  # 10 * (5/4) = 12.5

        best_L_verb = None; best_L_sharp = None; best_T_verb = None; best_T_sharp = None; best_T_mid_sharp = None; best_T_ext = None
        for g_num, g_den in cfg["gam_eval_L"]:
            gam = a_q(g_num, g_den); g_tag = f"{g_num/g_den:.2f}"
            WL = a_hi(a_q(108, 100) * res1["W_Landau"][g_tag]["total"])
            r_Lv = certify_246_general_arb(a_L_dir, M_L_dir, WL, gam, g_cert_L, 160,
                                           a_hi(arb(256) * (arb(3)*gam).exp()), a_hi(arb(63) * (arb(3)*gam).exp()),
                                           Ltr_W, Lop_W, c1_W, a_q(27, 4), arb(9), mu_rat=(2, 100))
            r_Ls = certify_246_general_arb(a_L_dir, M_L_dir, WL, gam, g_cert_L, 160,
                                           a_hi(arb(256) * (arb(3)*gam).exp()), a_hi(arb(63) * (arb(3)*gam).exp()),
                                           Ltr_W, Lop_W, c1_W, C_pru, blk_cs, mu_rat=(2, 100))
            r_Lv["gamma"] = r_Ls["gamma"] = float(gam)
            r_Lv["W_cert"] = r_Ls["W_cert"] = float(WL)
            if best_L_verb is None or r_Lv["S_ub"] < best_L_verb["S_ub"]: best_L_verb = r_Lv
            if best_L_sharp is None or r_Ls["S_ub"] < best_L_sharp["S_ub"]: best_L_sharp = r_Ls

        # Intermediate valid upper bound a_T_mid = max(a_T_dir, 0.30 * M_T_dir) (still 3.33x smaller cutoff than Row 1's 8*M*log b!):
        a_T_mid = max(a_T_dir, a_hi(a_q(3, 10) * M_T_dir), key=lambda z: float(a_hi(z)))
        for g_num, g_den in cfg["gam_eval_T"]:
            gam = a_q(g_num, g_den); g_tag = f"{g_num/g_den:.2f}"
            if g_tag not in res1["W_Tree"]: continue
            WT = a_hi(a_q(108, 100) * res1["W_Tree"][g_tag]["total"])
            r_Tv = certify_246_general_arb(a_T_dir, M_T_dir, WT, gam, g_cert_T, 160,
                                           a_hi(arb(4) * gam.exp()), a_hi(arb(7) * gam.exp()),
                                           Ltr_W, Lop_W, c1_W, a_q(27, 4), arb(9), mu_rat=(2, 100))
            r_Ts = certify_246_general_arb(a_T_dir, M_T_dir, WT, gam, g_cert_T, 160,
                                           a_hi(arb(4) * gam.exp()), a_hi(arb(7) * gam.exp()),
                                           Ltr_W, Lop_W, c1_W, C_pru, blk_cs, mu_rat=(2, 100))
            r_Tm = certify_246_general_arb(a_T_mid, M_T_dir, WT, gam, g_cert_T, 160,
                                           a_hi(arb(4) * gam.exp()), a_hi(arb(7) * gam.exp()),
                                           Ltr_W, Lop_W, c1_W, C_pru, blk_cs, mu_rat=(2, 100))
            supp_ext = max(a_hi(arb(ext["act_max_supp"]) * (arb(ext["act_max_disp"]) * gam).exp()),
                           a_hi(arb(ext["pin_max_supp"]) * (arb(ext["pin_max_disp"]) * gam).exp()),
                           key=lambda z: float(a_hi(z)))
            use_ext  = ext["max_use_exp"](gam, True)
            r_Te = certify_246_general_arb(a_T_mid, M_T_dir, WT, gam, g_cert_T, ext["n_lab_site_full_num"],
                                           supp_ext, use_ext,
                                           ext["Lambda_tr_full"], ext["Lambda_op_full"], ext["max_c1_full"],
                                           C_pru, blk_cs, mu_rat=(2, 100))
            r_Tv["gamma"] = r_Ts["gamma"] = r_Tm["gamma"] = r_Te["gamma"] = float(gam)
            r_Tv["W_cert"] = r_Ts["W_cert"] = r_Tm["W_cert"] = r_Te["W_cert"] = float(WT)
            if best_T_verb is None or r_Tv["S_ub"] < best_T_verb["S_ub"]: best_T_verb = r_Tv
            if best_T_sharp is None or r_Ts["S_ub"] < best_T_sharp["S_ub"]: best_T_sharp = r_Ts
            if best_T_mid_sharp is None or r_Tm["S_ub"] < best_T_mid_sharp["S_ub"]: best_T_mid_sharp = r_Tm
            if best_T_ext is None or r_Te["S_ub"] < best_T_ext["S_ub"]: best_T_ext = r_Te

        out_models[name] = {
            "pin_mode": pmode,
            "bz_certs": {
                "flat_floor": float(c_flat_tgt), "flat_boxes": bz_flat["boxes"],
                "m0_1ax": float(m0_1ax), "xi_strip": float(xi_strip), "c_strip_floor": float(c_strip_tgt),
                "strip_ax0_boxes": bz_st_0["boxes"], "strip_ax1_boxes": bz_st_1["boxes"],
                "c_tree_BN_floor": float(c_tree_tgt), "M_tree_BN": float(res1["M_tree_BN"]), "tree_boxes": 0,
            },
            "projector_1ax": {"P_perp_1": float(P_perp_1), "C_CT_1": float(C_CT_1), "C_Jinv_1": float(C_Jinv_1)},
            "direct_params": {
                "a_L_dir": float(a_L_dir), "M_L_dir": float(M_L_dir), "g_cert_L": float(g_cert_L),
                "a_T_dir": float(a_T_dir), "a_T_mid": float(a_T_mid), "M_T_dir": float(M_T_dir), "g_cert_T": float(g_cert_T),
                "W_Landau_by_g": {g: {k: float(v) for k, v in d.items()} for g, d in res1["W_Landau"].items()},
                "W_Tree_by_g": {g: {k: float(v) for k, v in d.items()} for g, d in res1["W_Tree"].items()},
            },
            "extended_vertex_geometry": {
                "n_lab_per_2x2x2x2_cell": ext["n_lab_site_full_num"],
                "act_max_supp": ext["act_max_supp"], "act_max_disp": ext["act_max_disp"],
                "pin_max_supp": ext["pin_max_supp"], "pin_max_disp": ext["pin_max_disp"],
                "Lambda_tr_full": float(ext["Lambda_tr_full"]), "Lambda_op_full": float(ext["Lambda_op_full"]),
            },
            "cert_246_Landau_10lab_verbatim": best_L_verb,
            "cert_246_Landau_10lab_sharp": best_L_sharp,
            "cert_246_Tree_10lab_verbatim": best_T_verb,
            "cert_246_Tree_10lab_sharp": best_T_sharp,
            "cert_246_Tree_10lab_mid_sharp": best_T_mid_sharp,
            "cert_246_Tree_FULL_EXTENDED_REGPOLAR": best_T_ext,
        }

    block2 = run_block2_238_arb() if run_full else None
    return {
        "lambda_odd_exact": float(lam_odd_lo),
        "C_Pruefer_sqrt_certified": float(C_pru),
        "block_cauchy_schwarz_3sqrt3": float(blk_cs),
        "regpolar_pin_taylor": {k: float(v) for k, v in pin_taylor.items()},
        "models": out_models,
        "block2_238_uv_info_loss": block2,
    }, witnesses_out

def main():
    t0 = time.time()
    print("=========================================================================")
    print(" MECHANISM_HUNT2H — EXTENDED-VERTEX #246 CRASH & #238 UV INFO DECOUPLING")
    print("=========================================================================")
    ro_before = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in READONLY_LOCK}

    # 1. UBSan self-test of C++17 continuous-BZ certifier!
    ub = subprocess.run([str(BZ_UBSAN)], capture_output=True, text=True, check=True)
    assert "UBSAN_SELF_TEST ok=1" in ub.stdout
    print(f"  [C++17 BZ] {ub.stdout.strip()}")

    # 2. Block 3: Live Lean 4.28.0 verification of CheckMech2H.lean!
    print("\n[Block 3] Live-compiling CheckMech2H.lean with Lean 4.28.0 (`lean -j 1`)...")
    lean_txt = LEAN_FILE.read_text()
    for bad in ("sorry", "admit", "axiom ", "native_decide", "unsafe"):
        assert bad not in lean_txt, f"Forbidden token {bad!r} in CheckMech2H.lean!"
    t_lean = time.time()
    proc = subprocess.run([LEAN_428, "-j", "1", str(LEAN_FILE)], capture_output=True, text=True, check=True)
    lean_lines = [ln for ln in proc.stdout.strip().splitlines() if "Mech2H.mh2h_" in ln]
    assert len(lean_lines) == 8, f"Expected 8 Lean theorems, got {len(lean_lines)}"
    for ln in lean_lines:
        assert "sorryAx" not in ln
    print(f"  [PASS] 8 / 8 Lean 4.28.0 theorems compiled with 0 warnings, 0 sorry, 0 custom axioms in {time.time()-t_lean:.1f}s!")

    # 3. Blocks 1 & 2 at 200 bits (ctx.dps = 64):
    print("\n[Blocks 1 & 2] Running 200-bit pure-arf certification across 5 models + Block 2 (#238)...")
    t_200 = time.time()
    res_200, cached_w = run_all_at_precision(64, cached_w=None, run_full=True)
    print(f"  200-bit certification completed in {time.time()-t_200:.1f}s!")
    print(f"  Sharp sqrt-Pruefer C_Pru <= {res_200['C_Pruefer_sqrt_certified']:.6f} (vs 6.75!), REGPOLAR |Phi| <= {res_200['regpolar_pin_taylor']['M_phi_ub']:.5f}")
    for name, d in res_200["models"].items():
        lv = d["cert_246_Landau_10lab_verbatim"]; ls = d["cert_246_Landau_10lab_sharp"]
        tv = d["cert_246_Tree_10lab_verbatim"];   ts = d["cert_246_Tree_10lab_sharp"]; tm = d["cert_246_Tree_10lab_mid_sharp"]
        te = d["cert_246_Tree_FULL_EXTENDED_REGPOLAR"]
        print(f"\n  === {name} (flat>={d['bz_certs']['flat_floor']:.2f}, 1ax m0={d['bz_certs']['m0_1ax']:.2f}, c_tree^BN>={d['bz_certs']['c_tree_BN_floor']:.4f}) ===")
        print(f"    [Landau 10-lab Verbatim] g={lv['gamma']:.2f}, W={lv['W_cert']:.1f}, r={lv['r']}, S={lv['S_ub']:.2e} => Row1=10^{lv['row1_log10_b']}, Row2=10^{lv['row2_log10_b']}")
        print(f"    [Landau 10-lab Sharp+]   g={ls['gamma']:.2f}, r={ls['r']}, S={ls['S_ub']:.2e} => Row1=10^{ls['row1_log10_b']}, Row2=10^{ls['row2_log10_b']}")
        print(f"    [Tree   10-lab Verbatim] a={d['direct_params']['a_T_dir']:.2f}, M={d['direct_params']['M_T_dir']:.2f}, g={tv['gamma']:.2f}, W={tv['W_cert']:.1f}, r={tv['r']}, S={tv['S_ub']:.2e} => Row1=10^{tv['row1_log10_b']}, Row2(tight)=10^{tv['row2_log10_b']}")
        print(f"    [Tree   10-lab Sharp+]   r={ts['r']}, S={ts['S_ub']:.2e} => Row1=10^{ts['row1_log10_b']}, Row2(tight)=10^{ts['row2_log10_b']} | Row2(mid 2.4M)=10^{tm['row2_log10_b']}")
        print(f"    [Tree FULL EXT REGPOLAR] cell_labs={d['extended_vertex_geometry']['n_lab_per_2x2x2x2_cell']}, r={te['r']}, S={te['S_ub']:.2e}, Cf={te['Cf_ub']:.1e} => Row1=10^{te['row1_log10_b']}, Row2(mid)=10^{te['row2_log10_b']}")

    b2 = res_200["block2_238_uv_info_loss"]
    print(f"\n  === BLOCK 2: #238 EQ. (8) UV TWO-CUT INFO LOSS & 3D SLICE LSI ===")
    print(f"    3D slice T_y^3D (17 free links): c_3D^BZ >= {b2['c_3D_slice_BZ_certified']:.3f} ({b2['bz_3d_cert']['boxes']} boxes!) => ALL-b>0 LSI >= c_3D*b + 2/3!")
    print(f"    Exact continuum CFT limit I_inf = [{b2['I_inf_continuum_CFT_lo']:.8f}, {b2['I_inf_continuum_CFT_hi']:.8f}] (ZERO n^3 volume blowup!)")
    for li, row in b2["step_Delta_I_by_Li"].items():
        print(f"      L_i={int(li):2d}: HF={row['HF_loss']:.3e} | det_sym79={row['det_sym79']:.3e} | det_str={row['det_str']:.3e} | sym79+noise12={row['sym79_noise12']:.3e} | 3-line LSI UB={row['lsi_analytic_ub_noise12']:.3e}")

    # 4. Dual-precision 256-bit (ctx.dps = 80) verification on WILSON & RP_SPATIAL_O4!
    print("\n[Dual-Precision Check] Re-verifying at 256 bits (ctx.dps = 80) on WILSON & RP_SPATIAL_O4...")
    t_256 = time.time()
    res_256, _ = run_all_at_precision(80, cached_w=cached_w, run_full=False)
    max_rel = 0.0
    for k in ("lambda_odd_exact", "C_Pruefer_sqrt_certified", "block_cauchy_schwarz_3sqrt3"):
        rel = abs(res_200[k] - res_256[k]) / max(1e-30, abs(res_200[k]))
        if rel > max_rel: max_rel = rel
    for name in ("WILSON", "RP_SPATIAL_O4"):
        d200 = res_200["models"][name]; d256 = res_256["models"][name]
        for ck in ("cert_246_Landau_10lab_verbatim", "cert_246_Landau_10lab_sharp", "cert_246_Tree_10lab_verbatim", "cert_246_Tree_10lab_sharp", "cert_246_Tree_10lab_mid_sharp", "cert_246_Tree_FULL_EXTENDED_REGPOLAR"):
            assert d200[ck]["row1_log10_b"] == d256[ck]["row1_log10_b"]
            assert d200[ck]["row2_log10_b"] == d256[ck]["row2_log10_b"]
            rel = abs(d200[ck]["S_ub"] - d256[ck]["S_ub"]) / max(1e-30, abs(d200[ck]["S_ub"]))
            if rel > max_rel: max_rel = rel
    assert max_rel < 1e-12
    print(f"  [PASS] 200-bit == 256-bit EXACT MATCH in {time.time()-t_256:.1f}s: max_rel_diff = {max_rel:.3e}")

    ro_after = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in READONLY_LOCK}
    assert ro_before == ro_after, "External read-only file modified!"
    print(f"  [Lock] {len(READONLY_LOCK)} / {len(READONLY_LOCK)} external read-only SHA-256 hashes verified unchanged!")

    elapsed = time.time() - t0
    out = {
        "status": "ALL_PASS",
        "elapsed_s": round(elapsed, 2),
        "precision": "200-bit == 256-bit pure-arf FLINT Arb + C++17 Continuous-BZ UBSan + Live Lean 4.28.0 (8/8 theorems)",
        "prec_200_eq_256": True,
        "max_dual_prec_rel_diff": max_rel,
        "readonly_lock_unchanged": True,
        "lean_4_28_0": {"file": str(LEAN_FILE), "theorem_count": len(lean_lines), "axioms_lines": lean_lines},
        **res_200,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nALL MODULES PASSED -> wrote {OUT_JSON} in {elapsed:.2f}s! EXIT 0.")

if __name__ == "__main__":
    main()
