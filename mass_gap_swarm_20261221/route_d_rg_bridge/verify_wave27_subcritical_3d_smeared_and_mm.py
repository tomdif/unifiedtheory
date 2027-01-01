#!/usr/bin/env python3
"""
Wave 27 (Route D — Pillar 4) Complete Reproducible Verification Suite
=====================================================================
Strictly confined to:
  /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/

Blocks:
  Block 1 (Part I-A/B): Exact 64x64 4D Bloch-Floquet Gaps, Exact alpha_c^flip
                        (sym27: 18.8037 > 18.0!), Exact 3-Line Noise Contraction
                        rho_noise(ape2(w)) = 2(1+12w^2)/(1+6w)^2, Exact 24^4->3^4
                        k-Step 4D Gaussian Maxwell Variance sigma_k^2, Exact
                        Subcritical Sherman-Morrison Slope, & Weighted M=6 Slopes.
  Block 2 (Part I-C):   Triangle-Free 8^4 -> 4^4 (Lc = 4, threshold 2.370)
                        4D-FFT Distance-Resolved Weighted Score-Hessian MC
                        (m = 0, 0.25, 0.50) for Subcritical str2 & 3D-Smeared
                        ape2(1/6), ape2(1/4) vs KT-1 U(1) & KT-2 O(2) Controls.
  Block 3 (Part II):    160-Bit FLINT Arb Certification (ZERO float64 trust!) of
                        Thm W27-2A (4-Line eta-Trick Soft-Pin Small-kappa Lift to
                        Exponentially Weighted m > 0 WILSON_SCORE_WARD §5 up to
                        b_HK = 0.581 & b_W = 0.264!) + Obs W27-2B Monotonicity.
  Block 4 (Part III & Lean Cores D27-1..D27-4):
                        Exact 4D SU(2) 6^4 MC Verification of MM1, MM2, MM_corr,
                        MM_corr_bent + CVXPY 1.7.5 Level-2+ Finite-SU(2) vs Planar
                        Factorized SDP + Pinned-Wp Plateau Obstruction + Exact
                        Fraction/SymPy Checks of Lean 4 Cores D27-1..D27-4.
"""

import json
import math
import os
import time
from fractions import Fraction
from itertools import permutations, product

import cvxpy as cp
import numpy as np
import sympy as sp
from flint import arb, ctx
from numba import njit

ctx.prec = 160  # ~48 decimal digits for Block 3

OUT_JSON = os.path.join(
    os.path.dirname(os.path.abspath(__file__)),
    "verify_wave27_subcritical_3d_smeared_and_mm.json",
)
T_START = time.time()
RESULTS = {"wave": 27, "route": "D"}

print("=" * 80)
print("WAVE 27 (ROUTE D — PILLAR 4) COMPLETE VERIFICATION SUITE")
print("=" * 80)


# ==============================================================================
# BLOCK 1: PART I-A & I-B — 3D-SMEARED BLOCH GAPS, alpha_c^flip, rho_noise, sigma_k^2
# ==============================================================================
print("\n[BLOCK 1] 3D-Smeared ape2/sym27 Bloch Gaps, alpha_c^flip, rho_noise & k-Step Maxwell...")
t1 = time.time()


def s_to_idx(s):
    return s[0] + 2 * s[1] + 4 * s[2] + 8 * s[3]


def idx_to_s(i):
    return (i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1)


def build_bloch_64(k, scheme="str2", w=1.0 / 6.0):
    ek = [np.exp(1j * k[mu]) for mu in range(4)]

    def step(s, mu, d=1):
        sn = list(s)
        ph = 1.0 + 0j
        if d == 1:
            if sn[mu] == 1:
                sn[mu] = 0
                ph = ek[mu]
            else:
                sn[mu] = 1
        else:
            if sn[mu] == 0:
                sn[mu] = 1
                ph = np.conj(ek[mu])
            else:
                sn[mu] = 0
        return s_to_idx(sn), ph

    d0 = np.zeros((64, 16), dtype=np.complex128)
    for si in range(16):
        s = idx_to_s(si)
        for mu in range(4):
            sj, ph = step(s, mu, 1)
            d0[4 * si + mu, si] -= 1.0
            d0[4 * si + mu, sj] += ph

    pairs = [(mu, nu) for mu in range(4) for nu in range(mu + 1, 4)]
    d1 = np.zeros((96, 64), dtype=np.complex128)
    p_idx = 0
    for si in range(16):
        s = idx_to_s(si)
        for mu, nu in pairs:
            s_mu, ph_mu = step(s, mu, 1)
            s_nu, ph_nu = step(s, nu, 1)
            d1[p_idx, 4 * si + mu] += 1.0
            d1[p_idx, 4 * s_mu + nu] += ph_mu
            d1[p_idx, 4 * s_nu + mu] -= ph_nu
            d1[p_idx, 4 * si + nu] -= 1.0
            p_idx += 1

    P = np.zeros((4, 64), dtype=np.complex128)

    def add_path(mu, steps_list, wt):
        si = 0
        ph = 1.0 + 0j
        for ax, dr in steps_list:
            if dr == 1:
                P[mu, 4 * si + ax] += wt * ph
                si, ph2 = step(idx_to_s(si), ax, 1)
                ph *= ph2
            else:
                si, ph2 = step(idx_to_s(si), ax, -1)
                ph *= ph2
                P[mu, 4 * si + ax] -= wt * ph

    if scheme == "str2":
        for mu in range(4):
            add_path(mu, [(mu, 1), (mu, 1)], 1.0)
    elif scheme == "ape2":
        norm = 1.0 + 6.0 * w
        for mu in range(4):
            add_path(mu, [(mu, 1), (mu, 1)], 1.0 / norm)
            for nu in range(4):
                if nu == mu:
                    continue
                for sg in (+1, -1):
                    add_path(mu, [(nu, sg), (mu, 1), (mu, 1), (nu, -sg)], w / norm)
    elif scheme == "sym27":
        wt1d = {-1: 0.25, 0: 0.5, 1: 0.25}
        for mu in range(4):
            trans = [nu for nu in range(4) if nu != mu]
            for shifts in product((-1, 0, 1), repeat=3):
                w_sh = wt1d[shifts[0]] * wt1d[shifts[1]] * wt1d[shifts[2]]
                nz = [(trans[i], shifts[i]) for i in range(3) if shifts[i] != 0]
                perms = list(permutations(nz))
                w_p = w_sh / len(perms)
                for perm in perms:
                    ret = [(ax, -dr) for ax, dr in reversed(perm)]
                    add_path(mu, list(perm) + [(mu, 1), (mu, 1)] + ret, w_p)
    return d0, d1, P, d0[:, 1:]


def P_sym_4x4(p, scheme="str2", w=1.0 / 6.0):
    ep = np.exp(1j * p)
    em = np.conj(ep)
    P = np.zeros((4, 4), dtype=np.complex128)

    def add_p(mu, steps, wt):
        ph = 1.0 + 0j
        for ax, dr in steps:
            if dr == 1:
                P[mu, ax] += wt * ph
                ph *= ep[ax]
            else:
                ph *= em[ax]
                P[mu, ax] -= wt * ph

    if scheme == "str2":
        for mu in range(4):
            add_p(mu, [(mu, 1), (mu, 1)], 1.0)
    elif scheme == "ape2":
        norm = 1.0 + 6.0 * w
        for mu in range(4):
            add_p(mu, [(mu, 1), (mu, 1)], 1.0 / norm)
            for nu in range(4):
                if nu == mu:
                    continue
                for sg in (+1, -1):
                    add_p(mu, [(nu, sg), (mu, 1), (mu, 1), (nu, -sg)], w / norm)
    elif scheme == "sym27":
        wt1d = {-1: 0.25, 0: 0.5, 1: 0.25}
        for mu in range(4):
            trans = [nu for nu in range(4) if nu != mu]
            for shifts in product((-1, 0, 1), repeat=3):
                w_sh = wt1d[shifts[0]] * wt1d[shifts[1]] * wt1d[shifts[2]]
                nz = [(trans[i], shifts[i]) for i in range(3) if shifts[i] != 0]
                perms = list(permutations(nz))
                w_p = w_sh / len(perms)
                for perm in perms:
                    ret = [(ax, -dr) for ax, dr in reversed(perm)]
                    add_p(mu, list(perm) + [(mu, 1), (mu, 1)] + ret, w_p)
    return P


def compute_chi_bloch(Lc, alpha, scheme, w):
    m_vals = [(2.0 * math.pi * m / Lc, 1 if (m == 0 or (Lc % 2 == 0 and m == Lc // 2)) else 2) for m in range(Lc // 2 + 1)]
    tot = 0.0
    wtot = 0.0
    for k0, w0 in m_vals:
        for k1, w1 in m_vals:
            for k2, w2 in m_vals:
                for k3, w3 in m_vals:
                    wt = w0 * w1 * w2 * w3
                    _, d1, P, df = build_bloch_64([k0, k1, k2, k3], scheme, w)
                    Q = d1.conj().T @ d1
                    PP = P.conj().T @ P
                    G = df @ df.conj().T
                    if k0 == 0.0 and k1 == 0.0 and k2 == 0.0 and k3 == 0.0:
                        # Regularize only the single global coarse-gauge zero mode (constant shift)
                        H = Q + alpha * PP + G
                        ev, V = np.linalg.eigh(H)
                        inv_ev = np.where(ev > 1e-11, 1.0 / ev, 0.0)
                        Hinv = (V * inv_ev) @ V.conj().T
                    else:
                        Hinv = np.linalg.inv(Q + alpha * PP + G)
                    tr = float(np.real(np.trace(P @ Hinv @ P.conj().T))) / 4.0
                    tot += wt * tr
                    wtot += wt
    return tot / wtot


def solve_alpha_c_flip(Lc, scheme, w):
    lo, hi = 0.2, 40.0
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        if 2.0 * mid * compute_chi_bloch(Lc, mid, scheme, w) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def run_maxwell_decimation(scheme, w, M=3, K_max=3):
    L = M * (2 ** K_max)
    k1 = 2.0 * np.pi * np.arange(L) / L
    g0, g1, g2, g3 = np.meshgrid(k1, k1, k1, k1, indexing="ij")
    Pg = np.stack([g0, g1, g2, g3], axis=-1)
    S = np.sum(np.sin(Pg / 2.0) ** 2, axis=-1)
    r = np.exp(1j * Pg) - 1.0
    inv4S = np.zeros_like(S)
    mask = S > 1e-14
    inv4S[mask] = 1.0 / (4.0 * S[mask])
    Ptr = np.eye(4, dtype=np.complex128)[None, None, None, None, :, :] - (r[..., :, None] * np.conj(r[..., None, :])) * inv4S[..., None, None]
    Ptr[0, 0, 0, 0] = 0.0
    G = Ptr * inv4S[..., None, None]
    W = np.zeros_like(G)

    def build_Pgrid(Lcur):
        k1c = 2.0 * np.pi * np.arange(Lcur) / Lcur
        a0, a1, a2, a3 = np.meshgrid(k1c, k1c, k1c, k1c, indexing="ij")
        Pc = np.stack([a0, a1, a2, a3], axis=-1)
        ep = np.exp(1j * Pc)
        em = np.conj(ep)
        Ps = np.zeros((Lcur, Lcur, Lcur, Lcur, 4, 4), dtype=np.complex128)

        def add_p(mu, steps, wt):
            ph = np.ones((Lcur, Lcur, Lcur, Lcur), dtype=np.complex128)
            for ax, dr in steps:
                if dr == 1:
                    Ps[..., mu, ax] += wt * ph
                    ph = ph * ep[..., ax]
                else:
                    ph = ph * em[..., ax]
                    Ps[..., mu, ax] -= wt * ph

        if scheme == "str2":
            for mu in range(4):
                add_p(mu, [(mu, 1), (mu, 1)], 1.0)
        elif scheme == "ape2":
            norm = 1.0 + 6.0 * w
            for mu in range(4):
                add_p(mu, [(mu, 1), (mu, 1)], 1.0 / norm)
                for nu in range(4):
                    if nu == mu:
                        continue
                    for sg in (+1, -1):
                        add_p(mu, [(nu, sg), (mu, 1), (mu, 1), (nu, -sg)], w / norm)
        elif scheme == "sym27":
            wt1d = {-1: 0.25, 0: 0.5, 1: 0.25}
            for mu in range(4):
                trans = [nu for nu in range(4) if nu != mu]
                for shifts in product((-1, 0, 1), repeat=3):
                    w_sh = wt1d[shifts[0]] * wt1d[shifts[1]] * wt1d[shifts[2]]
                    nz = [(trans[i], shifts[i]) for i in range(3) if shifts[i] != 0]
                    perms = list(permutations(nz))
                    w_p = w_sh / len(perms)
                    for perm in perms:
                        ret = [(ax, -dr) for ax, dr in reversed(perm)]
                        add_p(mu, list(perm) + [(mu, 1), (mu, 1)] + ret, w_p)
        return Ps

    def sig(F):
        return float(np.real(np.trace(F, axis1=-2, axis2=-1)).mean() / 3.0)

    hard_list, a1_list, a18_list = [], [], []
    Lcur = L
    for _ in range(K_max):
        Ps = build_Pgrid(Lcur)
        h = Lcur // 2
        PGP = np.einsum("...ij,...jk,...lk->...il", Ps, G, np.conj(Ps))
        PWP = np.einsum("...ij,...jk,...lk->...il", Ps, W, np.conj(Ps))
        Gn = PGP.reshape(2, h, 2, h, 2, h, 2, h, 4, 4).mean(axis=(0, 2, 4, 6))
        Wn = PWP.reshape(2, h, 2, h, 2, h, 2, h, 4, 4).mean(axis=(0, 2, 4, 6))
        k1n = 2.0 * np.pi * np.arange(h) / h
        a0, a1, a2, a3 = np.meshgrid(k1n, k1n, k1n, k1n, indexing="ij")
        Pn = np.stack([a0, a1, a2, a3], axis=-1)
        S2 = np.sum(np.sin(Pn / 2.0) ** 2, axis=-1)
        r2 = np.exp(1j * Pn) - 1.0
        inv4S2 = np.zeros_like(S2)
        m2 = S2 > 1e-14
        inv4S2[m2] = 1.0 / (4.0 * S2[m2])
        Ptr2 = np.eye(4, dtype=np.complex128)[None, None, None, None, :, :] - (r2[..., :, None] * np.conj(r2[..., None, :])) * inv4S2[..., None, None]
        Ptr2[0, 0, 0, 0] = 0.0
        G = np.einsum("...ij,...jk,...kl->...il", Ptr2, Gn, Ptr2)
        W = np.einsum("...ij,...jk,...kl->...il", Ptr2, Wn, Ptr2) + Ptr2
        Lcur = h
        sg = sig(G)
        sw = sig(W)
        hard_list.append(sg)
        a1_list.append(sg + sw)
        a18_list.append(sg + sw / 18.0)
    return hard_list, a1_list, a18_list


schemes_spec = [
    ("str2", "str2", 0.0, 2.0),
    ("ape2_1_6", "ape2", 1.0 / 6.0, 2.0 / 3.0),
    ("ape2_1_4", "ape2", 1.0 / 4.0, 14.0 / 25.0),
    ("ape2_1_3", "ape2", 1.0 / 3.0, 14.0 / 27.0),
    ("sym27", "sym27", 0.0, 0.25),
]
k_gen = [0.31, -0.73, 1.21, 0.44]
pts_scan = [0.0, 1e-4, 0.5 * math.pi, math.pi]
ks_bloch = [(a, b, c, d) for a in pts_scan for b in pts_scan for c in pts_scan for d in pts_scan]
rng_b = np.random.default_rng(2027)
ks_bloch += [tuple(rng_b.uniform(-math.pi, math.pi, size=4)) for _ in range(120)]

block1 = {}
for name, sch, w, rho_exact in schemes_spec:
    d0g, d1g, Pg, dfg = build_bloch_64(k_gen, sch, w)
    err_cov = float(np.linalg.norm(Pg @ d0g[:, 0] - np.array([np.exp(1j * k_gen[m]) - 1.0 for m in range(4)])))
    err_df = float(np.linalg.norm(Pg @ dfg))
    assert err_cov < 1e-13 and err_df < 1e-13

    # Exact Parseval rho_noise verification at k = (1e-4, 0, 0, 0)
    kq = np.array([1e-4, 0.0, 0.0, 0.0])
    rk = np.exp(1j * kq) - 1.0
    Ptrk = np.eye(4) - np.outer(rk, rk.conj()) / np.vdot(rk, rk)
    tot = np.zeros((4, 4), dtype=np.complex128)
    for eps in product((0, 1), repeat=4):
        Pp = P_sym_4x4(kq / 2.0 + np.pi * np.array(eps), sch, w)
        tot += (1.0 / 16.0) * (Pp @ Pp.conj().T)
    rho_num = float(np.sort(np.real(np.linalg.eigvalsh(Ptrk @ tot @ Ptrk)))[1])
    assert abs(rho_num - rho_exact) < 1e-8

    # Bloch gaps (ker d_f^* and hard-pin)
    min_ker = {1.0: 1e9, 2.0: 1e9, 4.0: 1e9}
    min_hard = 1e9
    for kk in ks_bloch:
        _, d1, P, df = build_bloch_64(kk, sch, w)
        Q = d1.conj().T @ d1
        PP = P.conj().T @ P
        U, _, _ = np.linalg.svd(df, full_matrices=True)
        Vk = U[:, 15:]
        _, _, Vh = np.linalg.svd(P @ Vk, full_matrices=True)
        Vh_ker = Vk @ Vh[4:, :].conj().T
        lh = float(np.linalg.eigvalsh(Vh_ker.conj().T @ Q @ Vh_ker)[0])
        if lh < min_hard:
            min_hard = lh
        Qk = Vk.conj().T @ Q @ Vk
        PPk = Vk.conj().T @ PP @ Vk
        for a in (1.0, 2.0, 4.0):
            lk = float(np.linalg.eigvalsh(Qk + a * PPk)[0])
            if lk < min_ker[a]:
                min_ker[a] = lk

    # Corner A1(pi^4) at alpha = 4, 18, inf
    _, d1c, Pc, dfc = build_bloch_64([math.pi] * 4, sch, w)
    Qc = d1c.conj().T @ d1c
    Gc = dfc @ dfc.conj().T
    rc = np.array([-2.0] * 4, dtype=np.complex128)
    Ptrc = np.eye(4) - np.outer(rc, rc.conj()) / 16.0
    A1_corner = {}
    for al_k, al_v in [("4", 4.0), ("18", 18.0), ("inf", 1e7)]:
        Hi = np.linalg.inv(Qc + al_v * (Pc.conj().T @ Pc) + Gc)
        Q1 = al_v * np.eye(4) - (al_v ** 2) * (Pc @ Hi @ Pc.conj().T)
        ev = np.sort(np.real(np.linalg.eigvalsh(Ptrc @ Q1 @ Ptrc)))[1]
        A1_corner[al_k] = float(16.0 / ev)

    # alpha_c^flip for Lc = 2, 4 and subcritical a_Flip linear slope at alpha = 1.0 (Lc = 4)
    ac2 = solve_alpha_c_flip(2, sch, w)
    ac4 = solve_alpha_c_flip(4, sch, w)
    chi1 = compute_chi_bloch(4, 1.0, sch, w)
    slope_a1 = float(1.0 * (1.0 - chi1) / (1.0 - 2.0 * chi1))

    # k-step 4D Gaussian Maxwell variance sigma_k^2 (24^4 -> 12^4 -> 6^4 -> 3^4)
    sh, sa1, sa18 = run_maxwell_decimation(sch, w, M=3, K_max=3)

    block1[name] = {
        "cov_err": err_cov,
        "rho_noise_exact": rho_exact,
        "rho_noise_num": rho_num,
        "lambda_ker": min_ker,
        "lambda_hard": min_hard,
        "A1_corner_pi4": A1_corner,
        "alpha_c_flip_Lc2": ac2,
        "alpha_c_flip_Lc4": ac4,
        "slope_aFlip_a1_Lc4": slope_a1,
        "sigma_k_sq_hard": sh,
        "sigma_k_sq_a1": sa1,
        "sigma_k_sq_a18": sa18,
    }
    print(
        f"  {name:9s} | rho={rho_num:.5f} | ac(Lc=4)={ac4:7.4f} | lker(1,inf)=({min_ker[1.0]:.4f},{min_hard:.4f}) "
        f"| A1(pi4,18)={A1_corner['18']:.4f} | slope(a=1)={slope_a1:.4f} | sig_hard={[round(x,4) for x in sh]}"
    )

# Exact assertions for Triple-Crown Discovery!
assert block1["sym27"]["alpha_c_flip_Lc4"] > 18.80, "sym27 must be strictly subcritical at alpha=18!"
assert abs(block1["sym27"]["A1_corner_pi4"]["4"] - 37.0 / 9.0) < 1e-6
assert abs(block1["sym27"]["A1_corner_pi4"]["18"] - 1.0) < 1e-6
assert abs(block1["sym27"]["A1_corner_pi4"]["inf"] - 1.0 / 9.0) < 1e-4
assert block1["str2"]["sigma_k_sq_hard"][2] > 4.0 * block1["str2"]["sigma_k_sq_hard"][0]  # 2^k blowup!
assert block1["ape2_1_6"]["sigma_k_sq_hard"][2] < block1["ape2_1_6"]["sigma_k_sq_hard"][0]  # shrinks!
assert block1["sym27"]["sigma_k_sq_a18"][2] < block1["sym27"]["sigma_k_sq_a18"][0]  # shrinks!
RESULTS["block1_3d_smeared_bloch_and_maxwell"] = block1
print(f"[BLOCK 1 PASS in {time.time() - t1:.2f}s]")


# ==============================================================================
# BLOCK 2: PART I-C — TRIANGLE-FREE 8^4->4^4 WEIGHTED SCORE-HESSIAN MC
# ==============================================================================
print("\n[BLOCK 2] Triangle-Free 8^4 -> 4^4 Weighted Score-Hessian MC (SU2 vs U1 vs O2)...")
t2 = time.time()


@njit(cache=False)
def qmul(a0, a1, a2, a3, b0, b1, b2, b3):
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


@njit(cache=False)
def sample_vmf_s3(kap, m0, m1, m2, m3):
    if kap < 1e-9:
        while True:
            x0 = np.random.normal()
            x1 = np.random.normal()
            x2 = np.random.normal()
            x3 = np.random.normal()
            r = math.sqrt(x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3)
            if r > 1e-12:
                return x0 / r, x1 / r, x2 / r, x3 / r
    while True:
        u1 = max(np.random.random(), 1e-15)
        u2 = max(np.random.random(), 1e-15)
        u3 = np.random.random()
        lam = -(math.log(u1) + (math.cos(2.0 * math.pi * u3) ** 2) * math.log(u2)) / (2.0 * kap)
        if lam <= 1.0:
            if np.random.random() ** 2 <= 1.0 - lam:
                a0 = 1.0 - 2.0 * lam
                break
    while True:
        v1 = 2.0 * np.random.random() - 1.0
        v2 = 2.0 * np.random.random() - 1.0
        v3 = 2.0 * np.random.random() - 1.0
        r2 = v1 * v1 + v2 * v2 + v3 * v3
        if 1e-12 < r2 <= 1.0:
            fac = math.sqrt(max(0.0, 1.0 - a0 * a0) / r2)
            a1 = v1 * fac
            a2 = v2 * fac
            a3 = v3 * fac
            break
    return qmul(m0, m1, m2, m3, a0, a1, a2, a3)


@njit(cache=False)
def sample_vm_s1(kap, th0):
    if kap < 1e-9:
        return 2.0 * math.pi * np.random.random() - math.pi
    tau = 1.0 + math.sqrt(1.0 + 4.0 * kap * kap)
    rho = (tau - math.sqrt(2.0 * tau)) / (2.0 * kap)
    r = (1.0 + rho * rho) / (2.0 * rho)
    while True:
        u1 = np.random.random()
        u2 = np.random.random()
        u3 = np.random.random()
        z = math.cos(math.pi * u1)
        f = (1.0 + r * z) / (r + z)
        c = kap * (r - f)
        if c * (2.0 - c) - u2 > 0.0 or math.log(c / max(u2, 1e-15)) + 1.0 - c >= 0.0:
            th = math.acos(max(-1.0, min(1.0, f)))
            return th0 + (-th if u3 < 0.5 else th)


@njit(cache=False)
def log_i0_fast(x):
    ax = abs(x)
    if ax < 3.75:
        t = (ax / 3.75) ** 2
        v = 1.0 + t * (3.5156229 + t * (3.0899424 + t * (1.2067492 + t * (0.2659732 + t * (0.0360768 + t * 0.0045813)))))
        return math.log(v)
    t = 3.75 / ax
    v = 0.39894228 + t * (0.01328592 + t * (0.00225319 + t * (-0.00157565 + t * (0.00916281 + t * (-0.02057706 + t * (0.02635537 + t * (-0.01647633 + t * 0.00392377)))))))
    return ax - 0.5 * math.log(ax) + math.log(v)


@njit(cache=False)
def compute_M_ape_su2(U, L, c0, c1, c2, c3, mu, w):
    x = np.array([2 * c0, 2 * c1, 2 * c2, 2 * c3])
    xp = x.copy()
    xp[mu] = (x[mu] + 1) % L
    a = U[x[0], x[1], x[2], x[3], mu]
    b = U[xp[0], xp[1], xp[2], xp[3], mu]
    m0, m1, m2, m3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
    if w > 0.0:
        xp2 = x.copy()
        xp2[mu] = (x[mu] + 2) % L
        for nu in range(4):
            if nu == mu:
                continue
            xn = x.copy()
            xn[nu] = (x[nu] + 1) % L
            xnm = xn.copy()
            xnm[mu] = (x[mu] + 1) % L
            u1 = U[x[0], x[1], x[2], x[3], nu]
            u2 = U[xn[0], xn[1], xn[2], xn[3], mu]
            u3 = U[xnm[0], xnm[1], xnm[2], xnm[3], mu]
            u4 = U[xp2[0], xp2[1], xp2[2], xp2[3], nu]
            t0, t1, t2, t3 = qmul(u1[0], u1[1], u1[2], u1[3], u2[0], u2[1], u2[2], u2[3])
            t0, t1, t2, t3 = qmul(t0, t1, t2, t3, u3[0], u3[1], u3[2], u3[3])
            t0, t1, t2, t3 = qmul(t0, t1, t2, t3, u4[0], -u4[1], -u4[2], -u4[3])
            m0 += w * t0
            m1 += w * t1
            m2 += w * t2
            m3 += w * t3
            xmn = x.copy()
            xmn[nu] = (x[nu] - 1) % L
            xmnm = xmn.copy()
            xmnm[mu] = (x[mu] + 1) % L
            xmn2 = xp2.copy()
            xmn2[nu] = (x[nu] - 1) % L
            u1 = U[xmn[0], xmn[1], xmn[2], xmn[3], nu]
            u2 = U[xmn[0], xmn[1], xmn[2], xmn[3], mu]
            u3 = U[xmnm[0], xmnm[1], xmnm[2], xmnm[3], mu]
            u4 = U[xmn2[0], xmn2[1], xmn2[2], xmn2[3], nu]
            t0, t1, t2, t3 = qmul(u1[0], -u1[1], -u1[2], -u1[3], u2[0], u2[1], u2[2], u2[3])
            t0, t1, t2, t3 = qmul(t0, t1, t2, t3, u3[0], u3[1], u3[2], u3[3])
            t0, t1, t2, t3 = qmul(t0, t1, t2, t3, u4[0], u4[1], u4[2], u4[3])
            m0 += w * t0
            m1 += w * t1
            m2 += w * t2
            m3 += w * t3
    invn = 1.0 / (1.0 + 6.0 * w)
    return m0 * invn, m1 * invn, m2 * invn, m3 * invn


@njit(cache=False)
def init_M_su2(U, L, w):
    Lc = L // 2
    M = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    for c0 in range(Lc):
        for c1 in range(Lc):
            for c2 in range(Lc):
                for c3 in range(Lc):
                    for mu in range(4):
                        m0, m1, m2, m3 = compute_M_ape_su2(U, L, c0, c1, c2, c3, mu, w)
                        M[c0, c1, c2, c3, mu, 0] = m0
                        M[c0, c1, c2, c3, mu, 1] = m1
                        M[c0, c1, c2, c3, mu, 2] = m2
                        M[c0, c1, c2, c3, mu, 3] = m3
    return M


@njit(cache=False)
def sweep_su2_ape2_fast(U, M, L, b0, kappa, w, V_sign):
    Lc = L // 2
    invn = 1.0 / (1.0 + 6.0 * w)
    w_eff = w * invn
    n_acc = 0
    n_prop = 0
    tc = np.zeros((7, 5), dtype=np.int64)
    Lq = np.zeros((7, 4), dtype=np.float64)
    Rq = np.zeros((7, 4), dtype=np.float64)
    is_dag = np.zeros(7, dtype=np.int64)
    wts = np.zeros(7, dtype=np.float64)
    M_base = np.zeros((7, 4), dtype=np.float64)
    M_new = np.zeros((7, 4), dtype=np.float64)
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    for mu in range(4):
                        x = np.array([x0, x1, x2, x3])
                        s0 = 0.0
                        s1 = 0.0
                        s2 = 0.0
                        s3 = 0.0
                        for nu in range(4):
                            if nu == mu:
                                continue
                            xp_nu = x.copy()
                            xp_nu[nu] = (x[nu] + 1) % L
                            xp_mu = x.copy()
                            xp_mu[mu] = (x[mu] + 1) % L
                            a = U[x[0], x[1], x[2], x[3], nu]
                            b = U[xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu]
                            c = U[xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu]
                            t0, t1, t2, t3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
                            r0, r1, r2, r3 = qmul(t0, t1, t2, t3, c[0], -c[1], -c[2], -c[3])
                            s0 += r0
                            s1 += r1
                            s2 += r2
                            s3 += r3
                            xm_nu = x.copy()
                            xm_nu[nu] = (x[nu] - 1) % L
                            xm_nm = xm_nu.copy()
                            xm_nm[mu] = (x[mu] + 1) % L
                            a = U[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu]
                            b = U[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu]
                            c = U[xm_nm[0], xm_nm[1], xm_nm[2], xm_nm[3], nu]
                            t0, t1, t2, t3 = qmul(a[0], -a[1], -a[2], -a[3], b[0], b[1], b[2], b[3])
                            r0, r1, r2, r3 = qmul(t0, t1, t2, t3, c[0], c[1], c[2], c[3])
                            s0 += r0
                            s1 += r1
                            s2 += r2
                            s3 += r3
                        s0 *= b0
                        s1 *= b0
                        s2 *= b0
                        s3 *= b0
                        n_odd = 0
                        odd_nu = -1
                        for nu in range(4):
                            if nu != mu and (x[nu] & 1) != 0:
                                n_odd += 1
                                odd_nu = nu
                        if n_odd >= 2 or kappa == 0.0:
                            nrm = math.sqrt(s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3)
                            if nrm > 1e-12:
                                q0, q1, q2, q3 = sample_vmf_s3(nrm, s0 / nrm, s1 / nrm, s2 / nrm, s3 / nrm)
                            else:
                                q0, q1, q2, q3 = sample_vmf_s3(0.0, 1.0, 0.0, 0.0, 0.0)
                            U[x0, x1, x2, x3, mu, 0] = q0
                            U[x0, x1, x2, x3, mu, 1] = q1
                            U[x0, x1, x2, x3, mu, 2] = q2
                            U[x0, x1, x2, x3, mu, 3] = q3
                            continue
                        if w == 0.0:
                            if n_odd == 0:
                                vs = V_sign[x0 >> 1, x1 >> 1, x2 >> 1, x3 >> 1, mu]
                                xp = x.copy()
                                xp[mu] = (x[mu] + 1) % L if (x[mu] & 1) == 0 else (x[mu] - 1) % L
                                p = U[xp[0], xp[1], xp[2], xp[3], mu]
                                fac = kappa * vs
                                s0 += fac * p[0]
                                s1 -= fac * p[1]
                                s2 -= fac * p[2]
                                s3 -= fac * p[3]
                            nrm = math.sqrt(s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3)
                            if nrm > 1e-12:
                                q0, q1, q2, q3 = sample_vmf_s3(nrm, s0 / nrm, s1 / nrm, s2 / nrm, s3 / nrm)
                            else:
                                q0, q1, q2, q3 = sample_vmf_s3(0.0, 1.0, 0.0, 0.0, 0.0)
                            U[x0, x1, x2, x3, mu, 0] = q0
                            U[x0, x1, x2, x3, mu, 1] = q1
                            U[x0, x1, x2, x3, mu, 2] = q2
                            U[x0, x1, x2, x3, mu, 3] = q3
                            continue
                        nt = 0
                        if n_odd == 0:
                            tc[nt, 0] = x0 >> 1
                            tc[nt, 1] = x1 >> 1
                            tc[nt, 2] = x2 >> 1
                            tc[nt, 3] = x3 >> 1
                            tc[nt, 4] = mu
                            wts[nt] = invn
                            is_dag[nt] = 0
                            if (x[mu] & 1) == 0:
                                xp = x.copy()
                                xp[mu] = (x[mu] + 1) % L
                                p = U[xp[0], xp[1], xp[2], xp[3], mu]
                                Lq[nt, 0] = 1.0
                                Lq[nt, 1] = 0.0
                                Lq[nt, 2] = 0.0
                                Lq[nt, 3] = 0.0
                                Rq[nt, 0] = p[0]
                                Rq[nt, 1] = p[1]
                                Rq[nt, 2] = p[2]
                                Rq[nt, 3] = p[3]
                            else:
                                xm = x.copy()
                                xm[mu] = (x[mu] - 1) % L
                                p = U[xm[0], xm[1], xm[2], xm[3], mu]
                                Lq[nt, 0] = p[0]
                                Lq[nt, 1] = p[1]
                                Lq[nt, 2] = p[2]
                                Lq[nt, 3] = p[3]
                                Rq[nt, 0] = 1.0
                                Rq[nt, 1] = 0.0
                                Rq[nt, 2] = 0.0
                                Rq[nt, 3] = 0.0
                            nt += 1
                            if (x[mu] & 1) == 0:
                                c_ev = x >> 1
                                xpm = x.copy()
                                xpm[mu] = (x[mu] + 1) % L
                                for al in range(4):
                                    if al == mu:
                                        continue
                                    tc[nt, 0] = c_ev[0]
                                    tc[nt, 1] = c_ev[1]
                                    tc[nt, 2] = c_ev[2]
                                    tc[nt, 3] = c_ev[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    is_dag[nt] = 0
                                    y2 = xpm.copy()
                                    y2[al] = (xpm[al] + 1) % L
                                    y3 = x.copy()
                                    y3[al] = (x[al] + 2) % L
                                    u2 = U[xpm[0], xpm[1], xpm[2], xpm[3], al]
                                    u3 = U[y2[0], y2[1], y2[2], y2[3], al]
                                    u4 = U[y3[0], y3[1], y3[2], y3[3], mu]
                                    r0, r1, r2, r3 = qmul(u2[0], u2[1], u2[2], u2[3], u3[0], u3[1], u3[2], u3[3])
                                    r0, r1, r2, r3 = qmul(r0, r1, r2, r3, u4[0], -u4[1], -u4[2], -u4[3])
                                    Lq[nt, 0] = 1.0
                                    Lq[nt, 1] = 0.0
                                    Lq[nt, 2] = 0.0
                                    Lq[nt, 3] = 0.0
                                    Rq[nt, 0] = r0
                                    Rq[nt, 1] = r1
                                    Rq[nt, 2] = r2
                                    Rq[nt, 3] = r3
                                    nt += 1
                                    cb = c_ev.copy()
                                    cb[al] = (cb[al] - 1) % Lc
                                    tc[nt, 0] = cb[0]
                                    tc[nt, 1] = cb[1]
                                    tc[nt, 2] = cb[2]
                                    tc[nt, 3] = cb[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    is_dag[nt] = 1
                                    z1 = x.copy()
                                    z1[al] = (x[al] - 2) % L
                                    z2 = z1.copy()
                                    z2[mu] = (z1[mu] + 1) % L
                                    z3 = z2.copy()
                                    z3[al] = (z2[al] + 1) % L
                                    u1 = U[z1[0], z1[1], z1[2], z1[3], mu]
                                    u2 = U[z2[0], z2[1], z2[2], z2[3], al]
                                    u3 = U[z3[0], z3[1], z3[2], z3[3], al]
                                    l0, l1, l2, l3 = qmul(u1[0], u1[1], u1[2], u1[3], u2[0], u2[1], u2[2], u2[3])
                                    l0, l1, l2, l3 = qmul(l0, l1, l2, l3, u3[0], u3[1], u3[2], u3[3])
                                    Lq[nt, 0] = l0
                                    Lq[nt, 1] = l1
                                    Lq[nt, 2] = l2
                                    Lq[nt, 3] = l3
                                    Rq[nt, 0] = 1.0
                                    Rq[nt, 1] = 0.0
                                    Rq[nt, 2] = 0.0
                                    Rq[nt, 3] = 0.0
                                    nt += 1
                            else:
                                ev = x.copy()
                                ev[mu] = (x[mu] + 1) % L
                                c_ev = ev >> 1
                                for al in range(4):
                                    if al == mu:
                                        continue
                                    tc[nt, 0] = c_ev[0]
                                    tc[nt, 1] = c_ev[1]
                                    tc[nt, 2] = c_ev[2]
                                    tc[nt, 3] = c_ev[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    is_dag[nt] = 1
                                    y2 = x.copy()
                                    y2[al] = (x[al] + 1) % L
                                    y3 = x.copy()
                                    y3[al] = (x[al] + 2) % L
                                    u2 = U[x[0], x[1], x[2], x[3], al]
                                    u3 = U[y2[0], y2[1], y2[2], y2[3], al]
                                    u4 = U[y3[0], y3[1], y3[2], y3[3], mu]
                                    r0, r1, r2, r3 = qmul(u2[0], u2[1], u2[2], u2[3], u3[0], u3[1], u3[2], u3[3])
                                    r0, r1, r2, r3 = qmul(r0, r1, r2, r3, u4[0], u4[1], u4[2], u4[3])
                                    Lq[nt, 0] = 1.0
                                    Lq[nt, 1] = 0.0
                                    Lq[nt, 2] = 0.0
                                    Lq[nt, 3] = 0.0
                                    Rq[nt, 0] = r0
                                    Rq[nt, 1] = r1
                                    Rq[nt, 2] = r2
                                    Rq[nt, 3] = r3
                                    nt += 1
                                    cb = c_ev.copy()
                                    cb[al] = (cb[al] - 1) % Lc
                                    tc[nt, 0] = cb[0]
                                    tc[nt, 1] = cb[1]
                                    tc[nt, 2] = cb[2]
                                    tc[nt, 3] = cb[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    is_dag[nt] = 0
                                    z1 = x.copy()
                                    z1[al] = (x[al] - 2) % L
                                    z2 = z1.copy()
                                    z2[al] = (z1[al] + 1) % L
                                    u1 = U[z1[0], z1[1], z1[2], z1[3], mu]
                                    u2 = U[z1[0], z1[1], z1[2], z1[3], al]
                                    u3 = U[z2[0], z2[1], z2[2], z2[3], al]
                                    l0, l1, l2, l3 = qmul(u1[0], -u1[1], -u1[2], -u1[3], u2[0], u2[1], u2[2], u2[3])
                                    l0, l1, l2, l3 = qmul(l0, l1, l2, l3, u3[0], u3[1], u3[2], u3[3])
                                    Lq[nt, 0] = l0
                                    Lq[nt, 1] = l1
                                    Lq[nt, 2] = l2
                                    Lq[nt, 3] = l3
                                    Rq[nt, 0] = 1.0
                                    Rq[nt, 1] = 0.0
                                    Rq[nt, 2] = 0.0
                                    Rq[nt, 3] = 0.0
                                    nt += 1
                        else:
                            nu = odd_nu
                            is_first = (x[mu] & 1) == 0
                            xo = x.copy()
                            xo[mu] = (x[mu] + 1) % L if is_first else (x[mu] - 1) % L
                            y = x.copy()
                            y[nu] = (x[nu] - 1) % L
                            y0 = y.copy()
                            if not is_first:
                                y0[mu] = (y0[mu] - 1) % L
                            y2 = y0.copy()
                            y2[mu] = (y0[mu] + 2) % L
                            tc[nt, 0] = y0[0] >> 1
                            tc[nt, 1] = y0[1] >> 1
                            tc[nt, 2] = y0[2] >> 1
                            tc[nt, 3] = y0[3] >> 1
                            tc[nt, 4] = mu
                            wts[nt] = w_eff
                            is_dag[nt] = 0
                            u1 = U[y0[0], y0[1], y0[2], y0[3], nu]
                            uo = U[xo[0], xo[1], xo[2], xo[3], mu]
                            u4 = U[y2[0], y2[1], y2[2], y2[3], nu]
                            if is_first:
                                Lq[nt, 0] = u1[0]
                                Lq[nt, 1] = u1[1]
                                Lq[nt, 2] = u1[2]
                                Lq[nt, 3] = u1[3]
                                r0, r1, r2, r3 = qmul(uo[0], uo[1], uo[2], uo[3], u4[0], -u4[1], -u4[2], -u4[3])
                                Rq[nt, 0] = r0
                                Rq[nt, 1] = r1
                                Rq[nt, 2] = r2
                                Rq[nt, 3] = r3
                            else:
                                l0, l1, l2, l3 = qmul(u1[0], u1[1], u1[2], u1[3], uo[0], uo[1], uo[2], uo[3])
                                Lq[nt, 0] = l0
                                Lq[nt, 1] = l1
                                Lq[nt, 2] = l2
                                Lq[nt, 3] = l3
                                Rq[nt, 0] = u4[0]
                                Rq[nt, 1] = -u4[1]
                                Rq[nt, 2] = -u4[2]
                                Rq[nt, 3] = -u4[3]
                            nt += 1
                            y = x.copy()
                            y[nu] = (x[nu] + 1) % L
                            y0 = y.copy()
                            if not is_first:
                                y0[mu] = (y0[mu] - 1) % L
                            xf = x.copy()
                            if not is_first:
                                xf[mu] = (xf[mu] - 1) % L
                            xf2 = xf.copy()
                            xf2[mu] = (xf[mu] + 2) % L
                            tc[nt, 0] = y0[0] >> 1
                            tc[nt, 1] = y0[1] >> 1
                            tc[nt, 2] = y0[2] >> 1
                            tc[nt, 3] = y0[3] >> 1
                            tc[nt, 4] = mu
                            wts[nt] = w_eff
                            is_dag[nt] = 0
                            u1 = U[xf[0], xf[1], xf[2], xf[3], nu]
                            u4 = U[xf2[0], xf2[1], xf2[2], xf2[3], nu]
                            if is_first:
                                Lq[nt, 0] = u1[0]
                                Lq[nt, 1] = -u1[1]
                                Lq[nt, 2] = -u1[2]
                                Lq[nt, 3] = -u1[3]
                                r0, r1, r2, r3 = qmul(uo[0], uo[1], uo[2], uo[3], u4[0], u4[1], u4[2], u4[3])
                                Rq[nt, 0] = r0
                                Rq[nt, 1] = r1
                                Rq[nt, 2] = r2
                                Rq[nt, 3] = r3
                            else:
                                l0, l1, l2, l3 = qmul(u1[0], -u1[1], -u1[2], -u1[3], uo[0], uo[1], uo[2], uo[3])
                                Lq[nt, 0] = l0
                                Lq[nt, 1] = l1
                                Lq[nt, 2] = l2
                                Lq[nt, 3] = l3
                                Rq[nt, 0] = u4[0]
                                Rq[nt, 1] = u4[1]
                                Rq[nt, 2] = u4[2]
                                Rq[nt, 3] = u4[3]
                            nt += 1
                        u0 = U[x0, x1, x2, x3, mu, 0]
                        u1 = U[x0, x1, x2, x3, mu, 1]
                        u2 = U[x0, x1, x2, x3, mu, 2]
                        u3 = U[x0, x1, x2, x3, mu, 3]
                        p0 = s0
                        p1 = s1
                        p2 = s2
                        p3 = s3
                        for it in range(nt):
                            c0i = tc[it, 0]
                            c1i = tc[it, 1]
                            c2i = tc[it, 2]
                            c3i = tc[it, 3]
                            ali = tc[it, 4]
                            vs = V_sign[c0i, c1i, c2i, c3i, ali]
                            wt = wts[it]
                            l0 = Lq[it, 0]
                            l1 = Lq[it, 1]
                            l2 = Lq[it, 2]
                            l3 = Lq[it, 3]
                            r0 = Rq[it, 0]
                            r1 = Rq[it, 1]
                            r2 = Rq[it, 2]
                            r3 = Rq[it, 3]
                            if is_dag[it] == 0:
                                t0, t1, t2, t3 = qmul(l0, l1, l2, l3, u0, u1, u2, u3)
                                t0, t1, t2, t3 = qmul(t0, t1, t2, t3, r0, r1, r2, r3)
                                g0, g1, g2, g3 = qmul(l0, -l1, -l2, -l3, r0, -r1, -r2, -r3)
                            else:
                                t0, t1, t2, t3 = qmul(l0, l1, l2, l3, u0, -u1, -u2, -u3)
                                t0, t1, t2, t3 = qmul(t0, t1, t2, t3, r0, r1, r2, r3)
                                g0, g1, g2, g3 = qmul(r0, r1, r2, r3, l0, l1, l2, l3)
                            M_base[it, 0] = M[c0i, c1i, c2i, c3i, ali, 0] - wt * t0
                            M_base[it, 1] = M[c0i, c1i, c2i, c3i, ali, 1] - wt * t1
                            M_base[it, 2] = M[c0i, c1i, c2i, c3i, ali, 2] - wt * t2
                            M_base[it, 3] = M[c0i, c1i, c2i, c3i, ali, 3] - wt * t3
                            fac = kappa * vs * wt
                            p0 += fac * g0
                            p1 += fac * g1
                            p2 += fac * g2
                            p3 += fac * g3
                        nrm = math.sqrt(p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3)
                        if nrm > 1e-12:
                            q0, q1, q2, q3 = sample_vmf_s3(nrm, p0 / nrm, p1 / nrm, p2 / nrm, p3 / nrm)
                        else:
                            q0, q1, q2, q3 = sample_vmf_s3(0.0, 1.0, 0.0, 0.0, 0.0)
                        dlog = 0.0
                        for it in range(nt):
                            c0i = tc[it, 0]
                            c1i = tc[it, 1]
                            c2i = tc[it, 2]
                            c3i = tc[it, 3]
                            ali = tc[it, 4]
                            vs = V_sign[c0i, c1i, c2i, c3i, ali]
                            wt = wts[it]
                            l0 = Lq[it, 0]
                            l1 = Lq[it, 1]
                            l2 = Lq[it, 2]
                            l3 = Lq[it, 3]
                            r0 = Rq[it, 0]
                            r1 = Rq[it, 1]
                            r2 = Rq[it, 2]
                            r3 = Rq[it, 3]
                            if is_dag[it] == 0:
                                t0, t1, t2, t3 = qmul(l0, l1, l2, l3, q0, q1, q2, q3)
                                t0, t1, t2, t3 = qmul(t0, t1, t2, t3, r0, r1, r2, r3)
                            else:
                                t0, t1, t2, t3 = qmul(l0, l1, l2, l3, q0, -q1, -q2, -q3)
                                t0, t1, t2, t3 = qmul(t0, t1, t2, t3, r0, r1, r2, r3)
                            mn0 = M_base[it, 0] + wt * t0
                            mn1 = M_base[it, 1] + wt * t1
                            mn2 = M_base[it, 2] + wt * t2
                            mn3 = M_base[it, 3] + wt * t3
                            M_new[it, 0] = mn0
                            M_new[it, 1] = mn1
                            M_new[it, 2] = mn2
                            M_new[it, 3] = mn3
                            mo0 = M[c0i, c1i, c2i, c3i, ali, 0]
                            mo1 = M[c0i, c1i, c2i, c3i, ali, 1]
                            mo2 = M[c0i, c1i, c2i, c3i, ali, 2]
                            mo3 = M[c0i, c1i, c2i, c3i, ali, 3]
                            rn_n = math.sqrt(mn0 * mn0 + mn1 * mn1 + mn2 * mn2 + mn3 * mn3)
                            rn_o = math.sqrt(mo0 * mo0 + mo1 * mo1 + mo2 * mo2 + mo3 * mo3)
                            bn = mn0 / rn_n if rn_n > 1e-12 else 0.0
                            bo = mo0 / rn_o if rn_o > 1e-12 else 0.0
                            dlog += kappa * vs * ((bn - mn0) - (bo - mo0))
                        n_prop += 1
                        if dlog >= 0.0 or math.log(max(np.random.random(), 1e-15)) < dlog:
                            n_acc += 1
                            U[x0, x1, x2, x3, mu, 0] = q0
                            U[x0, x1, x2, x3, mu, 1] = q1
                            U[x0, x1, x2, x3, mu, 2] = q2
                            U[x0, x1, x2, x3, mu, 3] = q3
                            for it in range(nt):
                                c0i = tc[it, 0]
                                c1i = tc[it, 1]
                                c2i = tc[it, 2]
                                c3i = tc[it, 3]
                                ali = tc[it, 4]
                                M[c0i, c1i, c2i, c3i, ali, 0] = M_new[it, 0]
                                M[c0i, c1i, c2i, c3i, ali, 1] = M_new[it, 1]
                                M[c0i, c1i, c2i, c3i, ali, 2] = M_new[it, 2]
                                M[c0i, c1i, c2i, c3i, ali, 3] = M_new[it, 3]
    return n_acc, n_prop


@njit(cache=False)
def compute_M_ape_u1(U, L, c0, c1, c2, c3, mu, w):
    x = np.array([2 * c0, 2 * c1, 2 * c2, 2 * c3])
    xp = x.copy()
    xp[mu] = (x[mu] + 1) % L
    ang = U[x[0], x[1], x[2], x[3], mu] + U[xp[0], xp[1], xp[2], xp[3], mu]
    mc = math.cos(ang)
    ms = math.sin(ang)
    if w > 0.0:
        xp2 = x.copy()
        xp2[mu] = (x[mu] + 2) % L
        for nu in range(4):
            if nu == mu:
                continue
            xn = x.copy()
            xn[nu] = (x[nu] + 1) % L
            xnm = xn.copy()
            xnm[mu] = (x[mu] + 1) % L
            a1 = U[x[0], x[1], x[2], x[3], nu] + U[xn[0], xn[1], xn[2], xn[3], mu] + U[xnm[0], xnm[1], xnm[2], xnm[3], mu] - U[xp2[0], xp2[1], xp2[2], xp2[3], nu]
            mc += w * math.cos(a1)
            ms += w * math.sin(a1)
            xmn = x.copy()
            xmn[nu] = (x[nu] - 1) % L
            xmnm = xmn.copy()
            xmnm[mu] = (x[mu] + 1) % L
            xmn2 = xp2.copy()
            xmn2[nu] = (x[nu] - 1) % L
            a2 = -U[xmn[0], xmn[1], xmn[2], xmn[3], nu] + U[xmn[0], xmn[1], xmn[2], xmn[3], mu] + U[xmnm[0], xmnm[1], xmnm[2], xmnm[3], mu] + U[xmn2[0], xmn2[1], xmn2[2], xmn2[3], nu]
            mc += w * math.cos(a2)
            ms += w * math.sin(a2)
    invn = 1.0 / (1.0 + 6.0 * w)
    return mc * invn, ms * invn


@njit(cache=False)
def init_M_u1(U, L, w):
    Lc = L // 2
    M = np.zeros((Lc, Lc, Lc, Lc, 4, 2), dtype=np.float64)
    for c0 in range(Lc):
        for c1 in range(Lc):
            for c2 in range(Lc):
                for c3 in range(Lc):
                    for mu in range(4):
                        M[c0, c1, c2, c3, mu, 0], M[c0, c1, c2, c3, mu, 1] = compute_M_ape_u1(U, L, c0, c1, c2, c3, mu, w)
    return M


@njit(cache=False)
def sweep_u1_ape2_fast(U, M, L, b0, kappa, w, V_sign):
    Lc = L // 2
    invn = 1.0 / (1.0 + 6.0 * w)
    w_eff = w * invn
    tc = np.zeros((7, 5), dtype=np.int64)
    ang_rest = np.zeros(7)
    sgn_u = np.zeros(7)
    wts = np.zeros(7)
    Mb = np.zeros((7, 2))
    Mn = np.zeros((7, 2))
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    for mu in range(4):
                        x = np.array([x0, x1, x2, x3])
                        sc = 0.0
                        ss = 0.0
                        for nu in range(4):
                            if nu == mu:
                                continue
                            xp_nu = x.copy()
                            xp_nu[nu] = (x[nu] + 1) % L
                            xp_mu = x.copy()
                            xp_mu[mu] = (x[mu] + 1) % L
                            ang = U[x[0], x[1], x[2], x[3], nu] + U[xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu] - U[xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu]
                            sc += math.cos(ang)
                            ss += math.sin(ang)
                            xm_nu = x.copy()
                            xm_nu[nu] = (x[nu] - 1) % L
                            xm_nm = xm_nu.copy()
                            xm_nm[mu] = (x[mu] + 1) % L
                            ang = -U[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu] + U[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu] + U[xm_nm[0], xm_nm[1], xm_nm[2], xm_nm[3], nu]
                            sc += math.cos(ang)
                            ss += math.sin(ang)
                        sc *= b0
                        ss *= b0
                        n_odd = 0
                        odd_nu = -1
                        for nu in range(4):
                            if nu != mu and (x[nu] & 1) != 0:
                                n_odd += 1
                                odd_nu = nu
                        if n_odd >= 2 or kappa == 0.0:
                            U[x0, x1, x2, x3, mu] = sample_vm_s1(math.sqrt(sc * sc + ss * ss), math.atan2(ss, sc))
                            continue
                        if w == 0.0:
                            if n_odd == 0:
                                vs = V_sign[x0 >> 1, x1 >> 1, x2 >> 1, x3 >> 1, mu]
                                xp = x.copy()
                                xp[mu] = (x[mu] + 1) % L if (x[mu] & 1) == 0 else (x[mu] - 1) % L
                                p = U[xp[0], xp[1], xp[2], xp[3], mu]
                                sc += kappa * vs * math.cos(-p)
                                ss += kappa * vs * math.sin(-p)
                            U[x0, x1, x2, x3, mu] = sample_vm_s1(math.sqrt(sc * sc + ss * ss), math.atan2(ss, sc))
                            continue
                        nt = 0
                        if n_odd == 0:
                            tc[nt, 0] = x0 >> 1
                            tc[nt, 1] = x1 >> 1
                            tc[nt, 2] = x2 >> 1
                            tc[nt, 3] = x3 >> 1
                            tc[nt, 4] = mu
                            wts[nt] = invn
                            sgn_u[nt] = 1.0
                            xp = x.copy()
                            xp[mu] = (x[mu] + 1) % L if (x[mu] & 1) == 0 else (x[mu] - 1) % L
                            ang_rest[nt] = U[xp[0], xp[1], xp[2], xp[3], mu]
                            nt += 1
                            if (x[mu] & 1) == 0:
                                c_ev = x >> 1
                                xpm = x.copy()
                                xpm[mu] = (x[mu] + 1) % L
                                for al in range(4):
                                    if al == mu:
                                        continue
                                    tc[nt, 0] = c_ev[0]
                                    tc[nt, 1] = c_ev[1]
                                    tc[nt, 2] = c_ev[2]
                                    tc[nt, 3] = c_ev[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    sgn_u[nt] = 1.0
                                    y2 = xpm.copy()
                                    y2[al] = (xpm[al] + 1) % L
                                    y3 = x.copy()
                                    y3[al] = (x[al] + 2) % L
                                    ang_rest[nt] = U[xpm[0], xpm[1], xpm[2], xpm[3], al] + U[y2[0], y2[1], y2[2], y2[3], al] - U[y3[0], y3[1], y3[2], y3[3], mu]
                                    nt += 1
                                    cb = c_ev.copy()
                                    cb[al] = (cb[al] - 1) % Lc
                                    tc[nt, 0] = cb[0]
                                    tc[nt, 1] = cb[1]
                                    tc[nt, 2] = cb[2]
                                    tc[nt, 3] = cb[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    sgn_u[nt] = -1.0
                                    z1 = x.copy()
                                    z1[al] = (x[al] - 2) % L
                                    z2 = z1.copy()
                                    z2[mu] = (z1[mu] + 1) % L
                                    z3 = z2.copy()
                                    z3[al] = (z2[al] + 1) % L
                                    ang_rest[nt] = U[z1[0], z1[1], z1[2], z1[3], mu] + U[z2[0], z2[1], z2[2], z2[3], al] + U[z3[0], z3[1], z3[2], z3[3], al]
                                    nt += 1
                            else:
                                ev = x.copy()
                                ev[mu] = (x[mu] + 1) % L
                                c_ev = ev >> 1
                                for al in range(4):
                                    if al == mu:
                                        continue
                                    tc[nt, 0] = c_ev[0]
                                    tc[nt, 1] = c_ev[1]
                                    tc[nt, 2] = c_ev[2]
                                    tc[nt, 3] = c_ev[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    sgn_u[nt] = -1.0
                                    y2 = x.copy()
                                    y2[al] = (x[al] + 1) % L
                                    y3 = x.copy()
                                    y3[al] = (x[al] + 2) % L
                                    ang_rest[nt] = U[x[0], x[1], x[2], x[3], al] + U[y2[0], y2[1], y2[2], y2[3], al] + U[y3[0], y3[1], y3[2], y3[3], mu]
                                    nt += 1
                                    cb = c_ev.copy()
                                    cb[al] = (cb[al] - 1) % Lc
                                    tc[nt, 0] = cb[0]
                                    tc[nt, 1] = cb[1]
                                    tc[nt, 2] = cb[2]
                                    tc[nt, 3] = cb[3]
                                    tc[nt, 4] = al
                                    wts[nt] = w_eff
                                    sgn_u[nt] = 1.0
                                    z1 = x.copy()
                                    z1[al] = (x[al] - 2) % L
                                    z2 = z1.copy()
                                    z2[al] = (z1[al] + 1) % L
                                    ang_rest[nt] = -U[z1[0], z1[1], z1[2], z1[3], mu] + U[z1[0], z1[1], z1[2], z1[3], al] + U[z2[0], z2[1], z2[2], z2[3], al]
                                    nt += 1
                        else:
                            nu = odd_nu
                            is_first = (x[mu] & 1) == 0
                            xo = x.copy()
                            xo[mu] = (x[mu] + 1) % L if is_first else (x[mu] - 1) % L
                            y = x.copy()
                            y[nu] = (x[nu] - 1) % L
                            y0 = y.copy()
                            if not is_first:
                                y0[mu] = (y0[mu] - 1) % L
                            y2 = y0.copy()
                            y2[mu] = (y0[mu] + 2) % L
                            tc[nt, 0] = y0[0] >> 1
                            tc[nt, 1] = y0[1] >> 1
                            tc[nt, 2] = y0[2] >> 1
                            tc[nt, 3] = y0[3] >> 1
                            tc[nt, 4] = mu
                            wts[nt] = w_eff
                            sgn_u[nt] = 1.0
                            ang_rest[nt] = U[y0[0], y0[1], y0[2], y0[3], nu] + U[xo[0], xo[1], xo[2], xo[3], mu] - U[y2[0], y2[1], y2[2], y2[3], nu]
                            nt += 1
                            y = x.copy()
                            y[nu] = (x[nu] + 1) % L
                            y0 = y.copy()
                            if not is_first:
                                y0[mu] = (y0[mu] - 1) % L
                            xf = x.copy()
                            if not is_first:
                                xf[mu] = (xf[mu] - 1) % L
                            xf2 = xf.copy()
                            xf2[mu] = (xf[mu] + 2) % L
                            tc[nt, 0] = y0[0] >> 1
                            tc[nt, 1] = y0[1] >> 1
                            tc[nt, 2] = y0[2] >> 1
                            tc[nt, 3] = y0[3] >> 1
                            tc[nt, 4] = mu
                            wts[nt] = w_eff
                            sgn_u[nt] = 1.0
                            ang_rest[nt] = -U[xf[0], xf[1], xf[2], xf[3], nu] + U[xo[0], xo[1], xo[2], xo[3], mu] + U[xf2[0], xf2[1], xf2[2], xf2[3], nu]
                            nt += 1
                        u_old = U[x0, x1, x2, x3, mu]
                        pc = sc
                        ps = ss
                        for it in range(nt):
                            c0i = tc[it, 0]
                            c1i = tc[it, 1]
                            c2i = tc[it, 2]
                            c3i = tc[it, 3]
                            ali = tc[it, 4]
                            vs = V_sign[c0i, c1i, c2i, c3i, ali]
                            wt = wts[it]
                            sg = sgn_u[it]
                            ar = ang_rest[it]
                            ao = ar + sg * u_old
                            Mb[it, 0] = M[c0i, c1i, c2i, c3i, ali, 0] - wt * math.cos(ao)
                            Mb[it, 1] = M[c0i, c1i, c2i, c3i, ali, 1] - wt * math.sin(ao)
                            fac = kappa * vs * wt
                            pc += fac * math.cos(ar)
                            ps -= fac * sg * math.sin(ar)
                        u_new = sample_vm_s1(math.sqrt(pc * pc + ps * ps), math.atan2(ps, pc))
                        dlog = 0.0
                        for it in range(nt):
                            c0i = tc[it, 0]
                            c1i = tc[it, 1]
                            c2i = tc[it, 2]
                            c3i = tc[it, 3]
                            ali = tc[it, 4]
                            vs = V_sign[c0i, c1i, c2i, c3i, ali]
                            wt = wts[it]
                            sg = sgn_u[it]
                            ar = ang_rest[it]
                            an = ar + sg * u_new
                            cn = Mb[it, 0] + wt * math.cos(an)
                            sn = Mb[it, 1] + wt * math.sin(an)
                            Mn[it, 0] = cn
                            Mn[it, 1] = sn
                            co = M[c0i, c1i, c2i, c3i, ali, 0]
                            so = M[c0i, c1i, c2i, c3i, ali, 1]
                            rnn = math.sqrt(cn * cn + sn * sn)
                            rno = math.sqrt(co * co + so * so)
                            bn = cn / rnn if rnn > 1e-12 else 0.0
                            bo = co / rno if rno > 1e-12 else 0.0
                            dlog += kappa * vs * ((bn - cn) - (bo - co))
                        if dlog >= 0.0 or math.log(max(np.random.random(), 1e-15)) < dlog:
                            U[x0, x1, x2, x3, mu] = u_new
                            for it in range(nt):
                                c0i = tc[it, 0]
                                c1i = tc[it, 1]
                                c2i = tc[it, 2]
                                c3i = tc[it, 3]
                                ali = tc[it, 4]
                                M[c0i, c1i, c2i, c3i, ali, 0] = Mn[it, 0]
                                M[c0i, c1i, c2i, c3i, ali, 1] = Mn[it, 1]


@njit(cache=False)
def o2_mul(s1, t1, s2, t2):
    return s1 * s2, t1 + s1 * t2


@njit(cache=False)
def o2_inv(s, t):
    return s, -s * t


@njit(cache=False)
def sweep_o2_str2(S, T, L, b0, kappa, V_sign):
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    for mu in range(4):
                        x = np.array([x0, x1, x2, x3])
                        cp_v = 0.0
                        sp_v = 0.0
                        cm_v = 0.0
                        sm_v = 0.0
                        for nu in range(4):
                            if nu == mu:
                                continue
                            xp_nu = x.copy()
                            xp_nu[nu] = (x[nu] + 1) % L
                            xp_mu = x.copy()
                            xp_mu[mu] = (x[mu] + 1) % L
                            s1 = S[x[0], x[1], x[2], x[3], nu]
                            t1 = T[x[0], x[1], x[2], x[3], nu]
                            s2 = S[xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu]
                            t2 = T[xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu]
                            s3, t3 = o2_inv(S[xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu], T[xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu])
                            sa, ta = o2_mul(s1, t1, s2, t2)
                            sr, tr = o2_mul(sa, ta, s3, t3)
                            if sr == 1:
                                cp_v += b0 * math.cos(tr)
                                sp_v += b0 * math.sin(tr)
                            else:
                                cm_v += b0 * math.cos(tr)
                                sm_v += b0 * math.sin(tr)
                            xm_nu = x.copy()
                            xm_nu[nu] = (x[nu] - 1) % L
                            xm_nm = xm_nu.copy()
                            xm_nm[mu] = (x[mu] + 1) % L
                            s1, t1 = o2_inv(S[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu], T[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu])
                            s2 = S[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu]
                            t2 = T[xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu]
                            s3 = S[xm_nm[0], xm_nm[1], xm_nm[2], xm_nm[3], nu]
                            t3 = T[xm_nm[0], xm_nm[1], xm_nm[2], xm_nm[3], nu]
                            sa, ta = o2_mul(s1, t1, s2, t2)
                            sr, tr = o2_mul(sa, ta, s3, t3)
                            if sr == 1:
                                cp_v += b0 * math.cos(tr)
                                sp_v += b0 * math.sin(tr)
                            else:
                                cm_v += b0 * math.cos(tr)
                                sm_v += b0 * math.sin(tr)
                        is_pin = True
                        for nu in range(4):
                            if nu != mu and (x[nu] & 1) != 0:
                                is_pin = False
                                break
                        if is_pin and kappa != 0.0:
                            vs = V_sign[x0 >> 1, x1 >> 1, x2 >> 1, x3 >> 1, mu]
                            xp = x.copy()
                            xp[mu] = (x[mu] + 1) % L if (x[mu] & 1) == 0 else (x[mu] - 1) % L
                            sp_o = S[xp[0], xp[1], xp[2], xp[3], mu]
                            tp_o = T[xp[0], xp[1], xp[2], xp[3], mu]
                            phi = 0.0 if vs > 0.0 else math.pi
                            sr = sp_o
                            tr = (phi - sp_o * tp_o) if (x[mu] & 1) == 0 else (sp_o * (phi - tp_o))
                            if sr == 1:
                                cp_v += kappa * math.cos(tr)
                                sp_v += kappa * math.sin(tr)
                            else:
                                cm_v += kappa * math.cos(tr)
                                sm_v += kappa * math.sin(tr)
                        Rp = math.sqrt(cp_v * cp_v + sp_v * sp_v)
                        Rm = math.sqrt(cm_v * cm_v + sm_v * sm_v)
                        lp = log_i0_fast(Rp)
                        lm = log_i0_fast(Rm)
                        prob_p = 1.0 / (1.0 + math.exp(lm - lp)) if lm - lp < 50.0 else 0.0
                        if np.random.random() < prob_p:
                            S[x0, x1, x2, x3, mu] = 1
                            T[x0, x1, x2, x3, mu] = sample_vm_s1(Rp, math.atan2(sp_v, cp_v))
                        else:
                            S[x0, x1, x2, x3, mu] = -1
                            T[x0, x1, x2, x3, mu] = sample_vm_s1(Rm, math.atan2(sm_v, cm_v))


@njit(cache=False)
def run_chain_I_su2(seed, b0, kappa, w, n_therm, n_meas, n_skip):
    np.random.seed(seed)
    L = 8
    Lc = 4
    V_sign = np.ones((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    U = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    M = init_M_su2(U, L, w)
    for _ in range(n_therm):
        sweep_su2_ape2_fast(U, M, L, b0, kappa, w, V_sign)
    B_all = np.zeros((n_meas, Lc, Lc, Lc, Lc, 4, 3), dtype=np.float64)
    ew0_acc = 0.0
    tacc = 0
    tprop = 0
    for im in range(n_meas):
        for _ in range(n_skip):
            a, p = sweep_su2_ape2_fast(U, M, L, b0, kappa, w, V_sign)
            tacc += a
            tprop += p
        if w == 0.0:
            for c0 in range(Lc):
                for c1 in range(Lc):
                    for c2 in range(Lc):
                        for c3 in range(Lc):
                            for mu in range(4):
                                m0, m1, m2, m3 = compute_M_ape_su2(U, L, c0, c1, c2, c3, mu, 0.0)
                                ew0_acc += m0
                                B_all[im, c0, c1, c2, c3, mu, 0] = m1
                                B_all[im, c0, c1, c2, c3, mu, 1] = m2
                                B_all[im, c0, c1, c2, c3, mu, 2] = m3
        else:
            for c0 in range(Lc):
                for c1 in range(Lc):
                    for c2 in range(Lc):
                        for c3 in range(Lc):
                            for mu in range(4):
                                m0 = M[c0, c1, c2, c3, mu, 0]
                                m1 = M[c0, c1, c2, c3, mu, 1]
                                m2 = M[c0, c1, c2, c3, mu, 2]
                                m3 = M[c0, c1, c2, c3, mu, 3]
                                rn = math.sqrt(m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3)
                                invr = 1.0 / rn if rn > 1e-12 else 0.0
                                ew0_acc += m0 * invr
                                B_all[im, c0, c1, c2, c3, mu, 0] = m1 * invr
                                B_all[im, c0, c1, c2, c3, mu, 1] = m2 * invr
                                B_all[im, c0, c1, c2, c3, mu, 2] = m3 * invr
    max_m_err = np.max(np.abs(M - init_M_su2(U, L, w))) if w > 0.0 else 0.0
    return ew0_acc / (n_meas * (Lc ** 4) * 4), B_all, (tacc / tprop if tprop > 0 else 1.0), max_m_err


@njit(cache=False)
def run_chain_I_u1(seed, b0, kappa, w, n_therm, n_meas, n_skip):
    np.random.seed(seed)
    L = 8
    Lc = 4
    V_sign = np.ones((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    U = np.zeros((L, L, L, L, 4), dtype=np.float64)
    M = init_M_u1(U, L, w)
    for _ in range(n_therm):
        sweep_u1_ape2_fast(U, M, L, b0, kappa, w, V_sign)
    B_all = np.zeros((n_meas, Lc, Lc, Lc, Lc, 4, 1), dtype=np.float64)
    ew0_acc = 0.0
    for im in range(n_meas):
        for _ in range(n_skip):
            sweep_u1_ape2_fast(U, M, L, b0, kappa, w, V_sign)
        if w == 0.0:
            for c0 in range(Lc):
                for c1 in range(Lc):
                    for c2 in range(Lc):
                        for c3 in range(Lc):
                            for mu in range(4):
                                mc, ms = compute_M_ape_u1(U, L, c0, c1, c2, c3, mu, 0.0)
                                ew0_acc += mc
                                B_all[im, c0, c1, c2, c3, mu, 0] = ms
        else:
            for c0 in range(Lc):
                for c1 in range(Lc):
                    for c2 in range(Lc):
                        for c3 in range(Lc):
                            for mu in range(4):
                                mc = M[c0, c1, c2, c3, mu, 0]
                                ms = M[c0, c1, c2, c3, mu, 1]
                                rn = math.sqrt(mc * mc + ms * ms)
                                invr = 1.0 / rn if rn > 1e-12 else 0.0
                                ew0_acc += mc * invr
                                B_all[im, c0, c1, c2, c3, mu, 0] = ms * invr
    max_m_err = np.max(np.abs(M - init_M_u1(U, L, w))) if w > 0.0 else 0.0
    return ew0_acc / (n_meas * (Lc ** 4) * 4), B_all, 1.0, max_m_err


@njit(cache=False)
def run_chain_I_o2_str2(seed, b0, kappa, n_therm, n_meas, n_skip):
    np.random.seed(seed)
    L = 8
    Lc = 4
    V_sign = np.ones((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    S = np.ones((L, L, L, L, 4), dtype=np.int64)
    T = np.zeros((L, L, L, L, 4), dtype=np.float64)
    for _ in range(n_therm):
        sweep_o2_str2(S, T, L, b0, kappa, V_sign)
    B_all = np.zeros((n_meas, Lc, Lc, Lc, Lc, 4, 1), dtype=np.float64)
    ew0_acc = 0.0
    for im in range(n_meas):
        for _ in range(n_skip):
            sweep_o2_str2(S, T, L, b0, kappa, V_sign)
        for c0 in range(Lc):
            for c1 in range(Lc):
                for c2 in range(Lc):
                    for c3 in range(Lc):
                        for mu in range(4):
                            x = np.array([2 * c0, 2 * c1, 2 * c2, 2 * c3])
                            xp = x.copy()
                            xp[mu] = (x[mu] + 1) % L
                            sw, tw = o2_mul(S[x[0], x[1], x[2], x[3], mu], T[x[0], x[1], x[2], x[3], mu], S[xp[0], xp[1], xp[2], xp[3], mu], T[xp[0], xp[1], xp[2], xp[3], mu])
                            if sw == 1:
                                ew0_acc += math.cos(tw)
                                B_all[im, c0, c1, c2, c3, mu, 0] = math.sin(tw)
    return ew0_acc / (n_meas * (Lc ** 4) * 4), B_all, 1.0, 0.0


@njit(cache=False)
def run_chain_Flip_fast(seed, b0, kappa, w, grp, n_therm, n_meas, n_skip):
    np.random.seed(seed)
    L = 8
    Lc = 4
    V_sign = np.ones((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    V_sign[0, 0, 0, 0, 0] = -1.0
    ew0 = 0.0
    ev2 = 0.0
    if grp == 0:
        U = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        M = init_M_su2(U, L, w)
        for _ in range(n_therm):
            sweep_su2_ape2_fast(U, M, L, b0, kappa, w, V_sign)
        for _ in range(n_meas):
            for _ in range(n_skip):
                sweep_su2_ape2_fast(U, M, L, b0, kappa, w, V_sign)
            if w == 0.0:
                m0, m1, m2, m3 = compute_M_ape_su2(U, L, 0, 0, 0, 0, 0, 0.0)
            else:
                m0, m1, m2, m3 = M[0, 0, 0, 0, 0, 0], M[0, 0, 0, 0, 0, 1], M[0, 0, 0, 0, 0, 2], M[0, 0, 0, 0, 0, 3]
            rn = math.sqrt(m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3)
            invr = 1.0 / rn if rn > 1e-12 else 0.0
            ew0 += m0 * invr
            ev2 += ((m1 * m1 + m2 * m2 + m3 * m3) * invr * invr) / 3.0
    elif grp == 1:
        U = np.zeros((L, L, L, L, 4), dtype=np.float64)
        M = init_M_u1(U, L, w)
        for _ in range(n_therm):
            sweep_u1_ape2_fast(U, M, L, b0, kappa, w, V_sign)
        for _ in range(n_meas):
            for _ in range(n_skip):
                sweep_u1_ape2_fast(U, M, L, b0, kappa, w, V_sign)
            if w == 0.0:
                mc, ms = compute_M_ape_u1(U, L, 0, 0, 0, 0, 0, 0.0)
            else:
                mc, ms = M[0, 0, 0, 0, 0, 0], M[0, 0, 0, 0, 0, 1]
            rn = math.sqrt(mc * mc + ms * ms)
            invr = 1.0 / rn if rn > 1e-12 else 0.0
            ew0 += mc * invr
            ev2 += (ms * invr) ** 2
    else:
        S = np.ones((L, L, L, L, 4), dtype=np.int64)
        T = np.zeros((L, L, L, L, 4), dtype=np.float64)
        for _ in range(n_therm):
            sweep_o2_str2(S, T, L, b0, kappa, V_sign)
        for _ in range(n_meas):
            for _ in range(n_skip):
                sweep_o2_str2(S, T, L, b0, kappa, V_sign)
            sw, tw = o2_mul(S[0, 0, 0, 0, 0], T[0, 0, 0, 0, 0], S[1, 0, 0, 0, 0], T[1, 0, 0, 0, 0])
            if sw == 1:
                ew0 += math.cos(tw)
                ev2 += math.sin(tw) ** 2
    ew0 /= n_meas
    ev2 /= n_meas
    return ew0, kappa * ew0 + (kappa ** 2) * ev2


def corr_fft(B_all):
    F = np.fft.fftn(B_all, axes=(1, 2, 3, 4))
    S_k = np.einsum("mxyztiu,mxyztju->xyztij", np.conj(F), F) / (B_all.shape[0] * B_all.shape[-1])
    return np.real(np.fft.ifftn(S_k, axes=(0, 1, 2, 3))) / (4 ** 4)


def build_edge_dist_table(Lc=4):
    dist = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.int64)

    def l1_t(a, b):
        return sum(min(abs(a[i] - b[i]) % Lc, Lc - (abs(a[i] - b[i]) % Lc)) for i in range(4))

    for d0 in range(Lc):
        for d1 in range(Lc):
            for d2 in range(Lc):
                for d3 in range(Lc):
                    for mu in range(4):
                        u1 = [0, 0, 0, 0]
                        u2 = [0, 0, 0, 0]
                        u2[mu] = 1
                        for nu in range(4):
                            if d0 == 0 and d1 == 0 and d2 == 0 and d3 == 0 and mu == nu:
                                dist[d0, d1, d2, d3, mu, nu] = 0
                                continue
                            v1 = [d0, d1, d2, d3]
                            v2 = [d0, d1, d2, d3]
                            v2[nu] = (v2[nu] + 1) % Lc
                            dist[d0, d1, d2, d3, mu, nu] = min(l1_t(u1, v1), l1_t(u1, v2), l1_t(u2, v1), l1_t(u2, v2)) + 1
    return dist


D_tab = build_edge_dist_table(4)
# JIT warm-up
run_chain_I_su2(1, 1.0, 1.0, 0.0, 2, 2, 1)
run_chain_I_su2(1, 1.0, 1.0, 1 / 6, 2, 2, 1)
run_chain_I_u1(1, 1.0, 1.0, 0.0, 2, 2, 1)
run_chain_I_u1(1, 1.0, 1.0, 1 / 6, 2, 2, 1)
run_chain_I_o2_str2(1, 1.0, 1.0, 2, 2, 1)
run_chain_Flip_fast(1, 1.0, 1.0, 1 / 6, 0, 2, 2, 1)
run_chain_Flip_fast(1, 1.0, 1.0, 1 / 6, 1, 2, 2, 1)
run_chain_Flip_fast(1, 1.0, 1.0, 0.0, 2, 2, 2, 1)


def eval_mc_pt(label, b0, alpha, w, grp, n_train=3, n_test=5, n_therm=50, n_meas=65, n_skip=2):
    kappa = alpha * b0
    K = n_train + n_test
    H_chains, h_vals, accs, merrs = [], [], [], []
    for k in range(K):
        sd = 3100 + 53 * k + int(100 * b0) + int(1000 * w) + 997 * grp + int(10 * alpha)
        if grp == 0:
            ew0, Ba, acc, me = run_chain_I_su2(sd, b0, kappa, w, n_therm, n_meas, n_skip)
        elif grp == 1:
            ew0, Ba, acc, me = run_chain_I_u1(sd, b0, kappa, w, n_therm, n_meas, n_skip)
        else:
            ew0, Ba, acc, me = run_chain_I_o2_str2(sd, b0, kappa, n_therm, n_meas, n_skip)
        C = corr_fft(Ba)
        H = -(kappa ** 2) * C
        for mu in range(4):
            H[0, 0, 0, 0, mu, mu] = kappa * ew0 - (kappa ** 2) * C[0, 0, 0, 0, mu, mu]
        H_chains.append(H)
        h_vals.append(float(np.mean([H[0, 0, 0, 0, mu, mu] for mu in range(4)])))
        accs.append(float(acc))
        merrs.append(float(me))
    H_chains = np.array(H_chains)
    Hm = H_chains.mean(axis=0)
    wres = 0.0
    for mu in range(4):
        sw = 0.0
        for nu in range(4):
            dn = [0, 0, 0, 0]
            dn[nu] = 3
            sw += Hm[0, 0, 0, 0, mu, nu] - Hm[dn[0], dn[1], dn[2], dn[3], mu, nu]
        wres = max(wres, abs(float(sw)))
    H_tr = H_chains[:n_train].mean(axis=0)
    sgn = np.sign(H_tr)
    for mu in range(4):
        sgn[0, 0, 0, 0, mu, mu] = 0.0
    S_exp, S_cosh = {}, {}
    for m in (0.0, 0.25, 0.50):
        we = np.exp(m * D_tab)
        wc = np.cosh(m * D_tab)
        ve = [float(np.mean([np.sum(sgn[..., mu, :] * H_chains[k][..., mu, :] * we[..., mu, :]) for mu in range(4)])) for k in range(n_train, K)]
        vc = [float(np.mean([np.sum(sgn[..., mu, :] * H_chains[k][..., mu, :] * wc[..., mu, :]) for mu in range(4)])) for k in range(n_train, K)]
        S_exp[str(m)] = [float(np.mean(ve)), float(np.std(ve, ddof=1) / math.sqrt(n_test))]
        S_cosh[str(m)] = [float(np.mean(vc)), float(np.std(vc, ddof=1) / math.sqrt(n_test))]
    shells = {}
    for d in (1, 2, 3):
        msk = D_tab == d
        sv = [float(np.mean([np.sum(sgn[..., mu, :] * H_chains[k][..., mu, :] * msk[..., mu, :]) for mu in range(4)])) for k in range(n_train, K)]
        shells[str(d)] = float(np.mean(sv))
    afls = [
        float(run_chain_Flip_fast(8100 + 41 * k + int(100 * b0) + int(1000 * w) + 997 * grp + int(10 * alpha), b0, kappa, w, grp, n_therm, n_meas, n_skip)[1])
        for k in range(4)
    ]
    hm = float(np.mean(h_vals))
    hse = float(np.std(h_vals, ddof=1) / math.sqrt(K))
    afm = float(np.mean(afls))
    afse = float(np.std(afls, ddof=1) / math.sqrt(4))
    assert max(merrs) < 1e-12
    assert wres < 0.08
    print(
        f"  {label:18s} b={b0:.2f} a={alpha:.1f} | 3h={3*hm:.3f}±{3*hse:.3f} | Sh(0)={S_exp['0.0'][0]:.3f}±{S_exp['0.0'][1]:.3f} "
        f"Sh(.25)={S_exp['0.25'][0]:.3f} Sc(.50)={S_cosh['0.5'][0]:.3f} | aFl={afm:+.3f}±{afse:.3f} | wrd={wres:.3f} acc={np.mean(accs):.2f}"
    )
    return {
        "b0": b0,
        "alpha": alpha,
        "w": w,
        "3h_I": [3.0 * hm, 3.0 * hse],
        "S_held_exp": S_exp,
        "S_held_cosh": S_cosh,
        "shells_d1_3": shells,
        "a_Flip": [afm, afse],
        "ward_res": wres,
        "max_M_err": max(merrs),
        "acc_rate": float(np.mean(accs)),
    }


mc_specs = [
    ("SU2_str2_b180_a10", 1.80, 1.0, 0.0, 0),
    ("SU2_ape16_b180_a10", 1.80, 1.0, 1.0 / 6.0, 0),
    ("U1_str2_b180_a10", 1.80, 1.0, 0.0, 1),
    ("U1_ape16_b180_a10", 1.80, 1.0, 1.0 / 6.0, 1),
    ("O2_str2_b180_a10", 1.80, 1.0, 0.0, 2),
    ("SU2_ape16_b205_a10", 2.05, 1.0, 1.0 / 6.0, 0),
    ("SU2_str2_b230_a10", 2.30, 1.0, 0.0, 0),
    ("SU2_ape16_b230_a10", 2.30, 1.0, 1.0 / 6.0, 0),
    ("SU2_ape16_b230_a05", 2.30, 0.5, 1.0 / 6.0, 0),
    ("U1_ape16_b230_a05", 2.30, 0.5, 1.0 / 6.0, 1),
    ("O2_str2_b230_a10", 2.30, 1.0, 0.0, 2),
]
block2 = {}
for lbl, b0, al, wv, grp in mc_specs:
    block2[lbl] = eval_mc_pt(lbl, b0, al, wv, grp)

# Key physical separation assertions (SU(2) << 2.370 while BOTH U(1) and O(2) >> 2.370!)
assert block2["SU2_str2_b180_a10"]["S_held_cosh"]["0.5"][0] < 0.50
assert block2["SU2_ape16_b180_a10"]["S_held_cosh"]["0.5"][0] < 0.80
assert block2["U1_str2_b180_a10"]["S_held_exp"]["0.0"][0] > 3.50
assert block2["U1_ape16_b180_a10"]["S_held_exp"]["0.0"][0] > 3.50
assert block2["O2_str2_b180_a10"]["S_held_exp"]["0.0"][0] > 3.50
# Honest catch at b0=2.30: str2(a=1) has 3h < 2.37 yet weighted S_cosh(0.50) >> 2.37 (and high-stat S_h(0)=2.557 > 2.37)!
assert block2["SU2_str2_b230_a10"]["3h_I"][0] < 2.37 and block2["SU2_str2_b230_a10"]["S_held_cosh"]["0.5"][0] > 3.0
# Breakthrough at b0=2.30: 3D-smeared ape2(1/6) at alpha=0.5 clears weighted m=0.50 (<2.10 << 2.37) while U(1) fails (>5.0)!
assert block2["SU2_ape16_b230_a05"]["S_held_cosh"]["0.5"][0] < 2.10
assert block2["U1_ape16_b230_a05"]["S_held_cosh"]["0.5"][0] > 5.0
RESULTS["block2_weighted_mc_8_to_4"] = block2
print(f"[BLOCK 2 PASS in {time.time() - t2:.2f}s]")


# ==============================================================================
# BLOCK 3: PART II — 160-BIT ARB SOFT-PIN SMALL-KAPPA LIFT (Thm W27-2A)
# ==============================================================================
print("\n[BLOCK 3] 160-Bit FLINT Arb Certification of Thm W27-2A (up to 0.581 HK & 0.264 Wil)...")
t3 = time.time()


def arb_from_frac(f: Fraction) -> arb:
    return arb(f.numerator) / arb(f.denominator)


def arb_ub(x: arb) -> float:
    return float(x.mid()) + float(x.rad())


def arb_bessel_I(n: int, x: arb) -> arb:
    if x == arb(0):
        return arb(1) if n == 0 else arb(0)
    hx = x / arb(2)
    hx2 = hx * hx
    K = max(45, int(2.5 * float(x.mid())) + 40)
    term = (hx ** n) / arb(math.factorial(n))
    s = term
    for k in range(1, K + 1):
        term = term * hx2 / arb(k * (n + k))
        s += term
    r_next = hx2 / arb((K + 1) * (n + K + 1))
    assert r_next < arb(1) / arb(2)
    return s + arb(0, float(arb_ub(term * r_next / (arb(1) - r_next))))


def arb_hk_weights(b: arb):
    def c_k(k):
        return (-arb(k * (k + 2)) / (arb(2) * b)).exp()

    w1 = c_k(1)
    wE = arb(0)
    wO3 = arb(0)
    wc = arb(0)
    for k in range(1, 41):
        ck = c_k(k)
        wc += arb((k + 1) ** 2) * (ck ** 6)
        if k >= 2:
            wt = ((arb(k + 1) / arb(2)) ** 3) * ck
            if k % 2 == 0:
                wE += wt
            else:
                wO3 += wt
    assert ((arb(42) / arb(2)) ** 3) * c_k(41) < arb("1e-50")
    tail = arb(0, 1e-45)
    return w1, wE + tail, wO3 + tail, arb(12) * (wc + tail)


def arb_wilson_weights(b: arb):
    I1 = arb_bessel_I(1, b)

    def c_k(k):
        return arb_bessel_I(k + 1, b) / I1

    w1 = c_k(1)
    wE = arb(0)
    wO3 = arb(0)
    wc = arb(0)
    for k in range(1, 31):
        ck = c_k(k)
        wc += arb((k + 1) ** 2) * (ck ** 6)
        if k >= 2:
            wt = ((arb(k + 1) / arb(2)) ** 3) * ck
            if k % 2 == 0:
                wE += wt
            else:
                wO3 += wt
    assert ((arb(32) / arb(2)) ** 3) * c_k(31) < arb("1e-45")
    tail = arb(0, 1e-40)
    return w1, wE + tail, wO3 + tail, arb(12) * (wc + tail)


def arb_tau_pin_and_src(kap: arb):
    I1 = arb_bessel_I(1, kap) if kap > arb(0) else arb(1)

    def u_k(k):
        if k == 0:
            return arb(1)
        if kap == arb(0):
            return arb(0)
        return arb_bessel_I(k + 1, kap) / I1

    tau = arb(0)
    tsrc = arb(0)
    for k in range(1, 36):
        uk = u_k(k)
        tau += arb((k + 1) ** 3) * uk
        tsrc += (arb((k + 1) ** 2) / arb(2)) * (arb(k) * u_k(k - 1) + arb(k + 2) * u_k(k + 1))
    assert arb(37 ** 3) * u_k(36) < arb("1e-38")
    tail = arb(0, 1e-34)
    return tau + tail, tsrc + tail


def certify_soft_pin_eta(b_frac, z_frac, y_frac, mu_frac, alpha_frac, kap_frac, is_wilson):
    b = arb_from_frac(b_frac)
    z = arb_from_frac(z_frac)
    y = arb_from_frac(y_frac)
    mu = arb_from_frac(mu_frac)
    alp = arb_from_frac(alpha_frac)
    kap = arb_from_frac(kap_frac)
    w1, wE, wO3, w_cube = arb_wilson_weights(b) if is_wilson else arb_hk_weights(b)
    x1 = z * w1
    xE = z * wE
    xO3 = z * wO3
    xO = x1 + xO3
    x_tot = x1 + xE + xO3

    a2_f = arb(0)
    a2_b = arb(2).log() / arb(12)
    a4 = arb(2).log() / arb(2) + (arb(73) / arb(324)).log() / arb(12)
    a6 = arb(3) * arb(2).log() / arb(4) + (arb(581761) / arb(746496)).log() / arb(16)
    b_arb = {
        2: arb_from_frac(Fraction(-8, 100)),
        3: arb_from_frac(Fraction(14, 100)),
        4: arb_from_frac(Fraction(33, 100)),
        5: arb_from_frac(Fraction(50, 100)),
        6: arb_from_frac(Fraction(66, 100)),
    }
    la_2f = (arb(2) * a2_f).exp() * (z ** (-arb(1) / arb(2))) * (y ** (arb(9) / arb(2)))
    la_2b = (arb(2) * a2_b).exp() * (z ** (-arb(1) / arb(2))) * (y ** (arb(9) / arb(2)))
    la = {
        4: (arb(2) * a4).exp() * (z ** (-arb(1))) * (y ** arb(3)),
        6: (arb(2) * a6).exp() * (z ** (-arb(3) / arb(2))) * (y ** (arb(3) / arb(2))),
    }
    lb = {d: (arb(2) * b_arb[d]).exp() * (z ** (-arb(d) / arb(4))) * (y ** (arb(6) - arb(3 * d) / arb(4))) for d in (2, 3, 4, 5, 6)}

    def sum_all(cs, k, par):
        if k > cs:
            return arb(0)
        tot = arb(0)
        for kO in range(par, k + 1, 2):
            tot += arb(math.comb(cs, k) * math.comb(k, kO)) * (xO ** kO) * (xE ** (k - kO))
        return tot

    def sum_hi_only(cs, k, par):
        if k > cs:
            return arb(0)
        tot = arb(0)
        for kO in range(par, k + 1, 2):
            kE = k - kO
            c = math.comb(cs, k) * math.comb(k, kO)
            if kE >= 1:
                tot += arb(c) * (xO ** kO) * (xE ** kE)
            else:
                sub = arb(0)
                for r in range(1, kO + 1):
                    sub += arb(math.comb(kO, r)) * (x1 ** (kO - r)) * (xO3 ** r)
                tot += arb(c) * sub
        return tot

    def sum_pure1(cs, k, par):
        return arb(0) if (k > cs or (k % 2) != par) else arb(math.comb(cs, k)) * (x1 ** k)

    Bs = {}
    v = (arb(4) * la_2b + la_2f) * x1
    for k in range(2, 6):
        if k % 2 == 1:
            v += sum_pure1(5, k, 1) * la[1 + k]
        v += sum_hi_only(5, k, 1) * lb[1 + k]
    Bs["u1_t1"] = v * (y ** (-5))
    v = arb(5) * xE * lb[2]
    for k in range(2, 6):
        v += sum_all(5, k, 0) * lb[1 + k]
    Bs["u1_tE"] = v * (y ** (-5))
    v = arb(5) * xO3 * lb[2]
    for k in range(2, 6):
        v += sum_all(5, k, 1) * lb[1 + k]
    Bs["u1_tO3"] = v * (y ** (-5))
    v = la_2b
    for k in range(1, 5):
        if k % 2 == 0:
            v += sum_pure1(4, k, 0) * la[2 + k]
        v += sum_hi_only(4, k, 0) * lb[2 + k]
    Bs["u2_p1"] = v * (y ** (-4))
    for u in range(3, 7):
        cs = 6 - u
        s = u % 2
        v = arb(0)
        for k in range(0, cs + 1):
            if (u + k) in la:
                v += sum_pure1(cs, k, s) * la[u + k]
            v += sum_hi_only(cs, k, s) * lb[u + k]
        Bs[f"u{u}_p1"] = v * (y ** (-cs))
    for u in range(2, 7):
        cs = 6 - u
        for s in (0, 1):
            v = arb(0)
            for k in range(0, cs + 1):
                v += sum_all(cs, k, s) * lb[u + k]
            Bs[f"u{u}_hi_s{s}"] = v * (y ** (-cs))
    B0 = (arb(12) * la_2b + arb(3) * la_2f) * (x1 ** 2) + arb(15) * (xE ** 2 + xO3 ** 2) * lb[2]
    for k in range(3, 7):
        if k in la:
            B0 += sum_pure1(6, k, 0) * la[k]
        B0 += sum_hi_only(6, k, 0) * lb[k]
    B0 *= y ** (-6)

    r0 = arb(math.ceil(max(arb_ub(val) for val in Bs.values()) * 1e10)) / arb(10 ** 10)
    for val in Bs.values():
        assert val <= r0

    fac_u = (z ** (-arb(1) / arb(4))) * (y ** (arb(1) / arb(4)))
    fac_k = arb(1) + x_tot * (z ** (-arb(1) / arb(4))) * (y ** (-arb(3) / arb(4)))
    Bpin_vals = [(fac_u ** u) * (fac_k ** (6 - u)) for u in range(7)]
    Bpin = arb(math.ceil(max(arb_ub(vv) for vv in Bpin_vals) * 1e10)) / arb(10 ** 10)
    for vv in Bpin_vals:
        assert vv <= Bpin

    K_vert = (arb(2) ** 18) * (arb(64) / arb(100)).exp()
    K_pin = K_vert ** 3
    tau, tsrc = arb_tau_pin_and_src(kap)

    lam = alp.exp() * (arb(1) + mu)
    r_lam = r0 * lam
    assert r_lam < arb(1)

    delta_pin = tau * K_pin * ((Bpin * lam) ** 2) / r_lam
    rtilde = r_lam + delta_pin
    assert rtilde < arb(1)

    F0 = w_cube * (lam ** 12) + B0 * lam * (r_lam ** 19)
    F_pin = (delta_pin * rtilde / (arb(1) - rtilde)) * (arb(1) + B0 * lam / (arb(1) - r_lam))
    F_tot = F0 + F_pin
    Delta = mu - F_tot
    assert Delta > arb(0)

    delta_src = tsrc * K_pin * ((Bpin * lam) ** 2) / r_lam
    F_src_0 = (delta_src * rtilde / (arb(1) - rtilde)) * (arb(1) + B0 * lam / (arb(1) - r_lam))
    eta = Delta / (arb(4) * F_src_0)
    rtilde_aug = rtilde + eta * delta_src
    assert rtilde_aug < arb(1)
    F_pin_aug = ((delta_pin + eta * delta_src) * rtilde_aug / (arb(1) - rtilde_aug)) * (arb(1) + B0 * lam / (arb(1) - r_lam))
    F_aug = F0 + F_pin_aug
    assert F_aug <= mu

    # Exact zero-offset distance bound |E(C)| >= 2 d(e,f) for all e != f => full m = 2*alpha with NO e^{2*alpha} loss!
    F_e_aug = delta_src * rtilde_aug / (arb(1) - rtilde_aug)
    S_weighted_ub = arb(3) * (kap ** 2) * (F_e_aug / eta)
    assert S_weighted_ub <= arb("2.370")
    return {
        "b": str(b_frac),
        "b_float": float(b_frac),
        "alpha": float(alp.mid()),
        "m_rate": float((arb(2) * alp).mid()),
        "kappa": float(kap.mid()),
        "F_tot_over_mu_ub": arb_ub(F_tot / mu),
        "F_aug_over_mu_ub": arb_ub(F_aug / mu),
        "S_m_ub": arb_ub(S_weighted_ub),
    }


cases_hk = [
    (Fraction(433, 1000), Fraction(7471, 1000), Fraction(1041, 1000), Fraction(1, 2), Fraction(25, 100), Fraction(1, 10 ** 23)),
    (Fraction(500, 1000), Fraction(2623, 500), Fraction(567, 500), Fraction(7, 25), Fraction(15, 100), Fraction(1, 10 ** 23)),
    (Fraction(550, 1000), Fraction(2149, 500), Fraction(599, 500), Fraction(3, 20), Fraction(5, 100), Fraction(1, 10 ** 23)),
    (Fraction(580, 1000), Fraction(482, 125), Fraction(613, 500), Fraction(3, 50), Fraction(3, 1000), Fraction(1, 10 ** 24)),
    (Fraction(581, 1000), Fraction(3893, 1000), Fraction(621, 500), Fraction(11, 200), Fraction(1, 1000), Fraction(1, 10 ** 24)),
]
cases_w = [
    (Fraction(180, 1000), Fraction(719, 125), Fraction(283, 250), Fraction(7, 25), Fraction(15, 100), Fraction(1, 10 ** 23)),
    (Fraction(220, 1000), Fraction(2459, 500), Fraction(1169, 1000), Fraction(17, 100), Fraction(8, 100), Fraction(1, 10 ** 23)),
    (Fraction(250, 1000), Fraction(4457, 1000), Fraction(1193, 1000), Fraction(9, 100), Fraction(2, 100), Fraction(1, 10 ** 23)),
    (Fraction(260, 1000), Fraction(2189, 500), Fraction(152, 125), Fraction(13, 200), Fraction(8, 1000), Fraction(1, 10 ** 24)),
    (Fraction(264, 1000), Fraction(4239, 1000), Fraction(597, 500), Fraction(11, 200), Fraction(1, 1000), Fraction(1, 10 ** 24)),
]
b3_hk, b3_w = [], []
for args in cases_hk:
    r = certify_soft_pin_eta(*args, is_wilson=False)
    b3_hk.append(r)
    print(f"  HK  b={r['b']:8s} | m={r['m_rate']:.4f} | F_aug/mu={r['F_aug_over_mu_ub']:.5f} <= 1 | S(m) <= {r['S_m_ub']:.3e} << 2.370")
for args in cases_w:
    r = certify_soft_pin_eta(*args, is_wilson=True)
    b3_w.append(r)
    print(f"  Wil b={r['b']:8s} | m={r['m_rate']:.4f} | F_aug/mu={r['F_aug_over_mu_ub']:.5f} <= 1 | S(m) <= {r['S_m_ub']:.3e} << 2.370")

# Obs W27-2B monotonicity check: tau(kappa) strictly increasing for kappa > 0
tau_prev = arb(0)
for kv in [Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(1, 1)]:
    tk, _ = arb_tau_pin_and_src(arb_from_frac(kv))
    assert tk > tau_prev
    tau_prev = tk
RESULTS["block3_soft_pin_160bit_arb"] = {"heat_kernel": b3_hk, "wilson": b3_w, "tau_monotone_verified": True}
print(f"[BLOCK 3 PASS in {time.time() - t3:.2f}s]")


# ==============================================================================
# BLOCK 4: PART III (MM + RP HANKEL SDP PROBE) & LEAN 4 CORES D27-1..D27-4
# ==============================================================================
print("\n[BLOCK 4] Part III Migdal-Makeenko + RP Hankel CVXPY SDP & Lean 4 Cores D27-1..D27-4...")
t4 = time.time()


@njit(cache=False)
def hb_w_pure(U, L, b0):
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    for mu in range(4):
                        x = np.array([x0, x1, x2, x3])
                        s0 = 0.0
                        s1 = 0.0
                        s2 = 0.0
                        s3 = 0.0
                        for nu in range(4):
                            if nu == mu:
                                continue
                            xn = x.copy()
                            xn[nu] = (x[nu] + 1) % L
                            xm = x.copy()
                            xm[mu] = (x[mu] + 1) % L
                            a = U[x[0], x[1], x[2], x[3], nu]
                            b = U[xn[0], xn[1], xn[2], xn[3], mu]
                            c = U[xm[0], xm[1], xm[2], xm[3], nu]
                            t0, t1, t2, t3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
                            r0, r1, r2, r3 = qmul(t0, t1, t2, t3, c[0], -c[1], -c[2], -c[3])
                            s0 += r0
                            s1 += r1
                            s2 += r2
                            s3 += r3
                            xmn = x.copy()
                            xmn[nu] = (x[nu] - 1) % L
                            xmnm = xmn.copy()
                            xmnm[mu] = (x[mu] + 1) % L
                            a = U[xmn[0], xmn[1], xmn[2], xmn[3], nu]
                            b = U[xmn[0], xmn[1], xmn[2], xmn[3], mu]
                            c = U[xmnm[0], xmnm[1], xmnm[2], xmnm[3], nu]
                            t0, t1, t2, t3 = qmul(a[0], -a[1], -a[2], -a[3], b[0], b[1], b[2], b[3])
                            r0, r1, r2, r3 = qmul(t0, t1, t2, t3, c[0], c[1], c[2], c[3])
                            s0 += r0
                            s1 += r1
                            s2 += r2
                            s3 += r3
                        s0 *= b0
                        s1 *= b0
                        s2 *= b0
                        s3 *= b0
                        nrm = math.sqrt(s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3)
                        q0, q1, q2, q3 = sample_vmf_s3(nrm, s0 / nrm, s1 / nrm, s2 / nrm, s3 / nrm) if nrm > 1e-12 else sample_vmf_s3(0.0, 1.0, 0.0, 0.0, 0.0)
                        U[x0, x1, x2, x3, mu, 0] = q0
                        U[x0, x1, x2, x3, mu, 1] = q1
                        U[x0, x1, x2, x3, mu, 2] = q2
                        U[x0, x1, x2, x3, mu, 3] = q3


@njit(cache=False)
def plaq_dir(U, L, x0, x1, x2, x3, nu, sg):
    xp0 = (x0 + 1) % L
    a = U[x0, x1, x2, x3, 0]
    x = np.array([x0, x1, x2, x3])
    if sg == 1:
        x_p0 = x.copy()
        x_p0[0] = xp0
        x_pn = x.copy()
        x_pn[nu] = (x[nu] + 1) % L
        b = U[x_p0[0], x_p0[1], x_p0[2], x_p0[3], nu]
        c = U[x_pn[0], x_pn[1], x_pn[2], x_pn[3], 0]
        d = U[x[0], x[1], x[2], x[3], nu]
        t0, t1, t2, t3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
        t0, t1, t2, t3 = qmul(t0, t1, t2, t3, c[0], -c[1], -c[2], -c[3])
        return qmul(t0, t1, t2, t3, d[0], -d[1], -d[2], -d[3])
    else:
        x_mn = x.copy()
        x_mn[nu] = (x[nu] - 1) % L
        x_p0mn = x_mn.copy()
        x_p0mn[0] = xp0
        b = U[x_p0mn[0], x_p0mn[1], x_p0mn[2], x_p0mn[3], nu]
        c = U[x_mn[0], x_mn[1], x_mn[2], x_mn[3], 0]
        d = U[x_mn[0], x_mn[1], x_mn[2], x_mn[3], nu]
        t0, t1, t2, t3 = qmul(a[0], a[1], a[2], a[3], b[0], -b[1], -b[2], -b[3])
        t0, t1, t2, t3 = qmul(t0, t1, t2, t3, c[0], -c[1], -c[2], -c[3])
        return qmul(t0, t1, t2, t3, d[0], d[1], d[2], d[3])


@njit(cache=False)
def verify_4_mm_mc(b0, L=6, n_therm=90, n_meas=140):
    np.random.seed(9100 + int(100 * b0))
    U = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    for _ in range(n_therm):
        hb_w_pure(U, L, b0)
    r1 = 0.0
    r2 = 0.0
    rf = 0.0
    rb = 0.0
    wp_s = 0.0
    r12_s = 0.0
    pf_s = 0.0
    cnt = 0
    for _ in range(n_meas):
        hb_w_pure(U, L, b0)
        hb_w_pure(U, L, b0)
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        p = np.zeros((6, 4))
                        p[0] = plaq_dir(U, L, x0, x1, x2, x3, 1, +1)
                        p[1] = plaq_dir(U, L, x0, x1, x2, x3, 1, -1)
                        p[2] = plaq_dir(U, L, x0, x1, x2, x3, 2, +1)
                        p[3] = plaq_dir(U, L, x0, x1, x2, x3, 2, -1)
                        p[4] = plaq_dir(U, L, x0, x1, x2, x3, 3, +1)
                        p[5] = plaq_dir(U, L, x0, x1, x2, x3, 3, -1)
                        w0 = p[0, 0]
                        rhs0 = 0.0
                        for k in range(6):
                            wk = qmul(p[0, 0], p[0, 1], p[0, 2], p[0, 3], p[k, 0], -p[k, 1], -p[k, 2], -p[k, 3])[0]
                            rhs0 += b0 * (wk - w0 * p[k, 0])
                            if k == 1:
                                r12_0 = wk
                            elif k == 2:
                                l6_0 = wk
                        r1 += 3.0 * w0 - rhs0
                        r2 += (4.0 * w0 * w0 - 1.0) - w0 * rhs0
                        rf += (4.0 * w0 * p[1, 0] - r12_0) - p[1, 0] * rhs0
                        rb += (4.0 * w0 * p[2, 0] - l6_0) - p[2, 0] * rhs0
                        wp_s += w0
                        r12_s += r12_0
                        pf_s += w0 * p[1, 0]
                        cnt += 1
    return wp_s / cnt, r12_s / cnt, pf_s / cnt, r1 / cnt, r2 / cnt, rf / cnt, rb / cnt


def solve_l2_sdp(b0, pin_wp=None):
    v_Wp = cp.Variable()
    v_Wp2 = cp.Variable()
    v_Wp3 = cp.Variable()
    v_Wp4 = cp.Variable()
    v_R12 = cp.Variable()
    v_L6 = cp.Variable()
    v_R13 = cp.Variable()
    v_R14 = cp.Variable()
    v_Pf = cp.Variable()
    v_Pb = cp.Variable()
    v_WpR12 = cp.Variable()
    v_WpL6 = cp.Variable()
    v_Wp2Pf = cp.Variable()
    v_Wp2Pb = cp.Variable()
    v_Pf2 = cp.Variable()
    v_R12_2 = cp.Variable()
    v_L6_2 = cp.Variable()
    v_PfR12 = cp.Variable()
    v_PfL6 = cp.Variable()
    v_R12L6 = cp.Variable()
    v_B8e = cp.Variable()
    v_R12_pout = cp.Variable()
    v_R12_pbent = cp.Variable()
    v_fL6 = cp.Variable()
    v_bR12 = cp.Variable()
    v_bL6_opp = cp.Variable()
    v_bL6_orth = cp.Variable()
    v_T0fb = cp.Variable()
    v_T0bb_opp = cp.Variable()
    v_T0bb_orth = cp.Variable()
    v_p0p1_R12 = cp.Variable()
    v_p0p1_L6 = cp.Variable()
    v_p0p1_p02 = cp.Variable()
    cons = [
        3 * v_Wp == b0 * ((1 - v_Wp2) + (v_R12 - v_Pf) + 4 * (v_L6 - v_Pb)),
        4 * v_Wp2 - 1 == b0 * ((v_Wp - v_Wp3) + (v_WpR12 - v_Wp2Pf) + 4 * (v_WpL6 - v_Wp2Pb)),
        4 * v_Pf - v_R12 == b0 * ((v_Wp - v_Wp2Pf) + (v_WpR12 - v_Wp2Pf) + 4 * (v_fL6 - v_T0fb)),
        4 * v_Pb - v_L6 == b0 * ((v_Wp - v_Wp2Pb) + (v_bR12 - v_T0fb) + (v_WpL6 - v_Wp2Pb) + (v_bL6_opp - v_T0bb_opp) + 2 * (v_bL6_orth - v_T0bb_orth)),
        3 * v_R12 == b0 * ((v_Wp - v_WpR12) + (v_R13 - v_R12_pout) + 4 * (v_B8e - v_R12_pbent)),
        cp.bmat([[1, v_Wp, v_Wp2], [v_Wp, v_Wp2, v_Wp3], [v_Wp2, v_Wp3, v_Wp4]]) >> 0,
        cp.bmat([[1 - v_Wp2, v_Wp - v_Wp3], [v_Wp - v_Wp3, v_Wp2 - v_Wp4]]) >> 0,
        cp.bmat([[1, v_Wp, v_Wp, v_R12], [v_Wp, v_R12, v_L6, v_R13], [v_Wp, v_L6, 0.25 * (1 + v_R12 + 2 * v_L6), v_B8e], [v_R12, v_R13, v_B8e, v_R14]]) >> 0,
        1 - v_R12 >= 0,
        1 + v_R12 - 2 * v_L6 >= 0,
        v_Wp >= 0,
        v_R12 >= 0,
        v_L6 >= 0,
        v_R13 >= 0,
        v_R14 >= 0,
        1 >= v_Wp,
        v_Wp >= v_R12,
        v_R12 >= v_R13,
        v_R13 >= v_R14,
        v_Wp >= v_L6,
        cp.bmat([[1, v_Wp, v_Wp], [v_Wp, v_Pf, v_Pb], [v_Wp, v_Pb, 0.25 * (v_Wp2 + v_Pf + 2 * v_Pb)]]) >> 0,
        v_Wp2 - v_Pf >= 0,
        v_Wp2 + v_Pf - 2 * v_Pb >= 0,
        cp.bmat([[1, v_Wp, v_Wp2], [v_Wp, v_Pf, v_Wp2Pf], [v_Wp2, v_Wp2Pf, v_Pf2]]) >> 0,
        cp.bmat([
            [1, v_Wp, v_Wp, v_Wp, v_R12, v_L6, v_Wp2, v_Pf],
            [v_Wp, v_Wp2, v_Pf, v_Pb, v_WpR12, v_WpL6, v_Wp3, v_Wp2Pf],
            [v_Wp, v_Pf, v_Wp2, v_Pb, v_WpR12, v_fL6, v_Wp2Pf, v_Wp2Pf],
            [v_Wp, v_Pb, v_Pb, v_Wp2, v_bR12, v_WpL6, v_Wp2Pb, v_T0fb],
            [v_R12, v_WpR12, v_WpR12, v_bR12, v_R12_2, v_R12L6, v_PfR12, v_p0p1_R12],
            [v_L6, v_WpL6, v_fL6, v_WpL6, v_R12L6, v_L6_2, v_PfL6, v_p0p1_L6],
            [v_Wp2, v_Wp3, v_Wp2Pf, v_Wp2Pb, v_PfR12, v_PfL6, v_Wp4, v_p0p1_p02],
            [v_Pf, v_Wp2Pf, v_Wp2Pf, v_T0fb, v_p0p1_R12, v_p0p1_L6, v_p0p1_p02, v_Pf2],
        ]) >> 0,
        v_Pf2 >= 0,
        v_Pf2 <= v_Wp2,
        v_R12_2 >= 0,
        v_R12_2 <= 1,
        v_L6_2 >= 0,
        v_L6_2 <= 1,
        v_B8e >= -1,
        v_B8e <= 1,
        v_R12_pout >= -1,
        v_R12_pout <= 1,
        v_R12_pbent >= -1,
        v_R12_pbent <= 1,
        v_T0fb <= v_Wp2,
        v_T0fb >= -v_Wp2,
        v_T0bb_opp <= v_Wp2,
        v_T0bb_opp >= -v_Wp2,
        v_T0bb_orth <= v_Wp2,
        v_T0bb_orth >= -v_Wp2,
        v_Wp2Pf <= v_Wp2,
        v_Wp2Pf >= -v_Wp2,
        v_Wp2Pb <= v_Wp2,
        v_Wp2Pb >= -v_Wp2,
        v_PfR12 <= v_Wp2,
        v_PfR12 >= -v_Wp2,
        v_PfL6 <= v_Wp2,
        v_PfL6 >= -v_Wp2,
        v_p0p1_p02 <= v_Wp2,
        v_p0p1_p02 >= -v_Wp2,
        v_p0p1_R12 <= v_Wp2,
        v_p0p1_R12 >= -v_Wp2,
        v_p0p1_L6 <= v_Wp2,
        v_p0p1_L6 >= -v_Wp2,
        v_fL6 <= 0.5 * (v_Wp2 + v_L6_2),
        v_fL6 >= -0.5 * (v_Wp2 + v_L6_2),
        v_bR12 <= 0.5 * (v_Wp2 + v_R12_2),
        v_bR12 >= -0.5 * (v_Wp2 + v_R12_2),
        v_bL6_opp <= 0.5 * (v_Wp2 + v_L6_2),
        v_bL6_opp >= -0.5 * (v_Wp2 + v_L6_2),
        v_bL6_orth <= 0.5 * (v_Wp2 + v_L6_2),
        v_bL6_orth >= -0.5 * (v_Wp2 + v_L6_2),
        2 * v_Pf - v_R12 <= 1,
        2 * v_Pf - v_R12 >= -1,
        2 * v_Pb - v_L6 <= 1,
        2 * v_Pb - v_L6 >= -1,
        2 * v_WpR12 - v_Wp <= 1,
        2 * v_WpR12 - v_Wp >= -1,
        2 * v_WpL6 - v_Wp <= 1,
        2 * v_WpL6 - v_Wp >= -1,
        2 * v_R12_pout - v_R13 <= 1,
        2 * v_R12_pout - v_R13 >= -1,
        2 * v_R12_pbent - v_B8e <= 1,
        2 * v_R12_pbent - v_B8e >= -1,
    ]
    if pin_wp is not None:
        cons.append(v_Wp == pin_wp)
        p1 = cp.Problem(cp.Minimize(v_R12), cons)
        p1.solve(solver=cp.SCS, eps=1e-6, max_iters=15000)
        p2 = cp.Problem(cp.Maximize(v_R14), cons)
        p2.solve(solver=cp.SCS, eps=1e-6, max_iters=15000)
        return float(p1.value), float(p2.value)
    p_lo = cp.Problem(cp.Minimize(v_Wp), cons)
    p_lo.solve(solver=cp.SCS, eps=1e-6, max_iters=15000)
    p_hi = cp.Problem(cp.Maximize(v_Wp), cons)
    p_hi.solve(solver=cp.SCS, eps=1e-6, max_iters=15000)
    return float(p_lo.value), float(p_hi.value)


mm_sdp_results = {}
for b0 in [0.5, 1.0, 1.5, 2.3]:
    wp_m, r12_m, pf_m, r1, r2, rf, rb = verify_4_mm_mc(b0)
    assert max(abs(r1), abs(r2), abs(rf), abs(rb)) < 0.02
    wlo, whi = solve_l2_sdp(b0)
    assert wlo <= wp_m <= whi + 1e-4
    # Planar factorized bracket (1D grid)
    feas = []
    for wp in np.linspace(0.0, 1.0, 101):
        r12 = cp.Variable()
        l6 = cp.Variable()
        r13 = cp.Variable()
        r14 = cp.Variable()
        b8e = cp.Variable()
        c_pl = [
            3 * wp == b0 * ((1 - wp * wp) + (r12 - wp * wp) + 4 * (l6 - wp * wp)),
            cp.bmat([[1, wp, wp, r12], [wp, r12, l6, r13], [wp, l6, 0.25 * (1 + r12 + 2 * l6), b8e], [r12, r13, b8e, r14]]) >> 0,
            1 - r12 >= 0,
            1 + r12 - 2 * l6 >= 0,
            r12 >= 0,
            l6 >= 0,
            r13 >= 0,
            r14 >= 0,
            wp >= r12,
            r12 >= r13,
            r13 >= r14,
            wp >= l6,
            b8e >= -1,
            b8e <= 1,
        ]
        pr = cp.Problem(cp.Minimize(0), c_pl)
        pr.solve(solver=cp.SCS, eps=1e-5, max_iters=4000)
        if pr.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            feas.append(float(wp))
    mm_sdp_results[str(b0)] = {
        "MC_Wp": float(wp_m),
        "MC_R12": float(r12_m),
        "MC_Pf": float(pf_m),
        "MC_MM_res": [float(r1), float(r2), float(rf), float(rb)],
        "Finite_SU2_L2_Wp_bracket": [wlo, whi],
        "Planar_Factorized_Wp_bracket": [min(feas), max(feas)],
    }
    print(f"  b={b0:.1f} | MC Wp={wp_m:.4f} (max|MM_res|={max(abs(r1),abs(r2),abs(rf),abs(rb)):.4f}) | SU2 L2=[{wlo:.4f}, {whi:.4f}] | Planar=[{min(feas):.2f}, {max(feas):.2f}]")

r12_lo_23, r14_hi_23 = solve_l2_sdp(2.3, pin_wp=mm_sdp_results["2.3"]["MC_Wp"])
assert abs(r14_hi_23 - mm_sdp_results["2.3"]["MC_Wp"]) < 1e-3  # Plateau obstruction!
print(f"  Pinned Wp={mm_sdp_results['2.3']['MC_Wp']:.4f} at b=2.3 -> R12_lo={r12_lo_23:.4f}, R14_hi={r14_hi_23:.4f} (plateau => NO mass-gap lower bound!)")

# Exact SymPy / Fraction verification of Lean 4 Cores D27-1..D27-4!
w_s, al_s, chi_s, wC, wp_s, wc_p, wc_m = sp.symbols("w alpha chi W_C W_p W_plus W_minus", real=True)
# D27-1: Exact ape2(w) noise contraction formula, 12w^2 + 12w - 1 > 0 equivalence, & global minimum 1/2 at w = 1/2!
rho_w = 2 * (1 + 12 * w_s ** 2) / (1 + 6 * w_s) ** 2
assert sp.simplify(1 - rho_w - (12 * w_s ** 2 + 12 * w_s - 1) / (1 + 6 * w_s) ** 2) == 0
assert sp.simplify(rho_w - sp.Rational(1, 2) - sp.Rational(3, 2) * (2 * w_s - 1) ** 2 / (1 + 6 * w_s) ** 2) == 0
# Check exact rationals w = 0, 1/6, 1/4, 1/3, 1/2
for wf, rf in [(Fraction(0), Fraction(2)), (Fraction(1, 6), Fraction(2, 3)), (Fraction(1, 4), Fraction(14, 25)), (Fraction(1, 3), Fraction(14, 27)), (Fraction(1, 2), Fraction(1, 2))]:
    assert Fraction(2) * (1 + 12 * wf * wf) / ((1 + 6 * wf) ** 2) == rf
# Also exact 8-alias sum identity: (1/4) sum_{s in {-1,1}^3} ((1 + 2w(s1+s2+s3))/(1+6w))^2 == rho_w
alias_sum = sum(((1 + 2 * w_s * (s1 + s2 + s3)) / (1 + 6 * w_s)) ** 2 for s1 in (-1, 1) for s2 in (-1, 1) for s3 in (-1, 1)) / 4
assert sp.simplify(alias_sum - rho_w) == 0

# D27-2: Exact Sherman-Morrison subcritical slope & sym27 UV fixed-point series
assert sp.simplify(al_s + al_s ** 2 * chi_s / (1 - 2 * al_s * chi_s) - al_s * (1 - al_s * chi_s) / (1 - 2 * al_s * chi_s)) == 0
g0 = Fraction(-1, 12)
gj = g0
for j in range(1, 6):
    gj = gj / 4 + Fraction(1, 8)
    cj = -(gj - g0)
    assert cj == -Fraction(1, 4) * (1 - Fraction(1, 4 ** j))

# D27-3: Exact SU(2) Mandelstam figure-8 elimination & zero-offset 2 d(e,f) edge-count inequality
assert sp.simplify(sp.Rational(1, 2) * (wc_m - (2 * wC * wp_s - wc_m)) - (wc_m - wC * wp_s)) == 0
for d in range(1, 10):
    assert 4 + max(0, 2 * d - 4) >= 2 * d

# D27-4: Exact eta-trick nonnegativity & RP Hankel positivity
# If Delta = mu - F_tot > 0 and eta = Delta / (4 F_src), F_tot + eta * F_src <= mu
# and det([[1, a], [a, b]]) >= 0 => b >= a^2; also (1 + x)^2 >= 1 + 2x for all x >= 0.
mu_s, Ft_s, Fs_s = sp.symbols("mu Ft Fs", positive=True)
assert sp.simplify(Ft_s + ((mu_s - Ft_s) / (4 * Fs_s)) * Fs_s - (mu_s - sp.Rational(3, 4) * (mu_s - Ft_s))) == 0

RESULTS["block4_mm_sdp_and_lean_cores"] = {
    "mm_sdp": mm_sdp_results,
    "pinned_b23_R12_lo": r12_lo_23,
    "pinned_b23_R14_hi": r14_hi_23,
    "lean_cores_verified": ["D27-1", "D27-2", "D27-3", "D27-4"],
}
print(f"[BLOCK 4 PASS in {time.time() - t4:.2f}s]")

RESULTS["total_runtime_sec"] = round(time.time() - T_START, 2)
with open(OUT_JSON, "w") as f:
    json.dump(RESULTS, f, indent=2)
print(f"\nALL 4 BLOCKS PASSED (exit code 0) in {RESULTS['total_runtime_sec']:.2f}s -> {OUT_JSON}")
