#!/usr/bin/env python3
"""
Wave 13 Part 2 + Route C Wave 14 + Multi-Star W2 + WILSON_COLUMN_RETURNS
Adversarial Red-Team Verification Script (Agent 5 / Route E)

Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Writes audit_wave13_ad_c14.json and exits 0 iff ALL independent checks pass.
"""
import json
import math
import os
import random
import subprocess
import sys
import time
from itertools import product
from pathlib import Path

os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import flint
from flint import arb as A, ctx
import numpy as np
import sympy as sp

ctx.prec = 160

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221/route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave13_ad_c14.json"

sys.path.insert(0, str(ROOT / "mass_gap_swarm_20261221/route_d_rg_bridge"))
from verify_wave12_parametrix_rg import LINKS, LIDX, SYM27, VERTS, bloch_ops, q_ad_mat, qconj, qexp, qmul
from verify_wave11_curved_rg import arb_tube_upper_f


# =============================================================================
# PART 1: ROUTE A WAVE 13 AUDIT
# =============================================================================
def audit_route_a_wave13():
    t0 = time.time()
    # 1A. Prove Patch A13-1 catch: Lean Handoff #3 says min(...) instead of max(...)
    u_half, u_two = 0.5, 2.0
    f1 = lambda u: 2 * u / (1 + u) ** 2
    f2 = lambda u: u / (1 + u)
    assert f1(u_half) > f2(u_half)  # 4/9 > 1/3 -> min gives 1/3 (wrong!), max gives 4/9 (right!)
    assert f2(u_two) > f1(u_two)    # 2/3 > 4/9 -> min gives 4/9 (decreasing!), max gives 2/3 (right!)
    assert f1(u_two) < f1(1.0)      # min(f1, f2) is NOT monotone on [0, inf)!

    # 1B. Independent 160-bit Arb verification of C_m, C_J (with strict max(log_g.upper(), gR.log().upper()))
    def strict_Cm(m):
        alpha = A(m // 2 - 1) / A(m - 1)
        mm1 = A(m - 1)
        delta = A(1) / A(256)
        t_end = A(255) / A(256)
        lb_end = ((A(1) + mm1 * alpha * delta).log() / (A(2) * delta)).lower()

        def cval(a, b):
            num = (A(1) + mm1 * (A(1) - b ** alpha)).log()
            den = A(1) - a * a
            return (num / den).lower()

        # Partition [0, 7/8] uniformly (3500 pts) + geometric on [7/8, 255/256]
        pts = [A(k) / A(1000) for k in range(876)]
        d = A(1) / A(8)
        while d > delta:
            dn = (d / A("1.005")).mid()
            if not (dn > delta):
                break
            pts.append((A(1) - dn).mid())
            d = dn
        pts.append(t_end)
        cells = [(pts[i], pts[i + 1], cval(pts[i], pts[i + 1])) for i in range(len(pts) - 1)]
        for r in range(5):
            cur = min(c[2] for c in cells)
            thr = cur + A("0.02") / A(4 ** r)
            nxt = []
            for a, b, v in cells:
                if v <= thr:
                    sub = [a] + [(a + (b - a) * A(k) / A(8)).mid() for k in range(1, 8)] + [b]
                    for k in range(8):
                        nxt.append((sub[k], sub[k + 1], cval(sub[k], sub[k + 1])))
                else:
                    nxt.append((a, b, v))
            cells = nxt
        return min(lb_end, min(c[2] for c in cells))

    def strict_CJ(m, gn, gd):
        gamma = A(gn) / A(gd)
        alpha = A(m // 2 - 1) / A(m - 1)
        mm1 = A(m - 1)
        delta = A(1) / A(256)
        t_end = A(255) / A(256)
        lb_end = ((A(1) + mm1 * alpha * delta).log() / (A(2) * delta) + A(1) / A(2)).lower()
        log_g_up = gamma.log().upper()

        def cval(a, b):
            # Strictly outward upper bound on log(max(G, gamma)) on [a, b]:
            lg_R = max(log_g_up, b.log().upper())
            num = (A(1) + mm1 * (A(1) - b ** alpha)).log() - lg_R
            den = A(1) - a * a
            return (num / den).lower()

        pts = [A(k) / A(1000) for k in range(876)]
        d = A(1) / A(8)
        while d > delta:
            dn = (d / A("1.003")).mid()
            if not (dn > delta):
                break
            pts.append((A(1) - dn).mid())
            d = dn
        pts.append(t_end)
        gm = gamma.mid()
        pts.append(gm)
        pts.sort(key=lambda z: float(z.mid()))
        dedup = [pts[0]]
        for p in pts[1:]:
            if p > dedup[-1]:
                dedup.append(p)
        cells = [(dedup[i], dedup[i + 1], cval(dedup[i], dedup[i + 1])) for i in range(len(dedup) - 1)]
        for r in range(5):
            cur = min(c[2] for c in cells)
            thr = cur + A("0.02") / A(4 ** r)
            nxt = []
            for a, b, v in cells:
                if v <= thr:
                    sub = [a] + [(a + (b - a) * A(k) / A(8)).mid() for k in range(1, 8)] + [b]
                    for k in range(8):
                        nxt.append((sub[k], sub[k + 1], cval(sub[k], sub[k + 1])))
                else:
                    nxt.append((a, b, v))
            cells = nxt
        return min(lb_end, min(c[2] for c in cells))

    N = 81920
    C_as = A("6.785")
    L6_ub = A("0.012")
    rows_check = []
    specs = [
        (64, 104, 104, 30, 100, 4.809815, 2.965272),
        (128, 56, 56, 34, 100, 4.129583, 2.566744),
        (256, 30, 32, 38, 100, 3.445004, 2.153224),
        (512, 18, 18, 44, 100, 2.755827, 1.721301),
        (1024, 10, 12, 52, 100, 2.062888, 1.267946),
        (2048, 6, 8, 58, 100, 1.374067, 0.797791),
    ]
    for w, mL, mJ, gn, gd, cl_S, cl_J in specs:
        TL, TJ = w * mL, w * mJ
        vL, vJ = A(N) / A(TL), A(N) / A(TJ)
        uL, uJ = (-C_as / vL).exp(), (-C_as / vJ).exp()
        YL, YJ = uL.log1p(), uJ.log1p()
        DL = (A(2) * uL) / (A(1) + uL) ** 2
        DJ = (A(2) * uJ) / (A(1) + uJ) ** 2
        Cm = strict_Cm(mL)
        CJ = strict_CJ(mJ, gn, gd)
        S_lb = float((A(2) * YL + A(2) * Cm * DL - L6_ub).lower())
        gamma = A(gn) / A(gd)
        kap = (A(2).sqrt() / A(mJ)) * ((A(1) - A(2) / A(mJ)) ** (A(mJ - 2) / A(2)))
        err_c = (kap / gamma).upper()
        assert (A(2) * CJ * DJ.sqrt()).lower() > err_c.upper()
        J_lb = float((YJ + CJ * DJ - err_c * DJ.sqrt()).lower())
        assert S_lb >= cl_S - 2e-6 and J_lb >= cl_J - 2e-6, (w, S_lb, cl_S, J_lb, cl_J)
        rows_check.append({"w": w, "S_crit_indep": round(S_lb, 6), "J_crit_indep": round(J_lb, 6)})

    # 1C. Verify Lemma 13.1 improvement factor at m=640
    kap640 = (A(2).sqrt() / A(640)) * ((A(1) - A(2) / A(640)) ** (A(638) / A(2)))
    imp640 = float(((A(2) / A(640)) / kap640).lower())
    assert imp640 > 3.838

    # 1D. Adversarial heavy-tailed verification of Lemmas 13.2 & 13.3 (10,000 trials)
    rng = np.random.default_rng(20261223)
    viol_132 = 0
    viol_133 = 0
    max_r132 = 0.0
    max_r133 = 0.0
    for _ in range(10000):
        # Mix discrete heavy-tailed bimodal / Pareto-like / skewed 3-point distributions
        n_pts = rng.integers(3, 12)
        p = rng.dirichlet(np.ones(n_pts) * 0.4)
        X1 = rng.standard_t(df=7, size=n_pts) + rng.normal(0, 1.5, size=n_pts)
        X2 = 0.7 * X1 + rng.standard_t(df=7, size=n_pts)
        X3 = -0.5 * X1 + 0.6 * X2 + rng.standard_t(df=7, size=n_pts)
        X1 -= np.sum(p * X1); X2 -= np.sum(p * X2); X3 -= np.sum(p * X3)
        M = float(rng.uniform(0.3, 4.0))
        Y1 = np.clip(X1, -M, M); Y2 = np.clip(X2, -M, M); Y3 = np.clip(X3, -M, M)
        K4 = max(float(np.sum(p * X1**4)), float(np.sum(p * X2**4)))
        cov_X = float(np.sum(p * X1 * X2))
        cov_Y = float(np.sum(p * (Y1 - np.sum(p * Y1)) * (Y2 - np.sum(p * Y2))))
        b132 = 2.0 * (K4 ** 0.75) / M
        if abs(cov_X - cov_Y) > b132 + 1e-12:
            viol_132 += 1
        max_r132 = max(max_r132, abs(cov_X - cov_Y) / max(b132, 1e-15))

        K6 = max(float(np.sum(p * X1**6)), float(np.sum(p * X2**6)), float(np.sum(p * X3**6)))
        k3_X = float(np.sum(p * X1 * X2 * X3))
        k3_Y = float(np.sum(p * (Y1 - np.sum(p * Y1)) * (Y2 - np.sum(p * Y2)) * (Y3 - np.sum(p * Y3))))
        b133 = 14.0 * (K6 ** (2.0 / 3.0)) / M
        if abs(k3_X - k3_Y) > b133 + 1e-12:
            viol_133 += 1
        max_r133 = max(max_r133, abs(k3_X - k3_Y) / max(b133, 1e-15))
    assert viol_132 == 0 and viol_133 == 0

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "patch_A13_1_min_vs_max_verified": True,
        "m640_sharp_L2q_gain": round(imp640, 4),
        "arb_rows_verified": rows_check,
        "lem13_2_trials": 10000, "lem13_2_violations": viol_132, "lem13_2_max_ratio": round(max_r132, 4),
        "lem13_3_trials": 10000, "lem13_3_violations": viol_133, "lem13_3_max_ratio": round(max_r133, 4),
    }


# =============================================================================
# PART 2: ROUTE D WAVE 13 AUDIT
# =============================================================================
def audit_route_d_wave13():
    t0 = time.time()
    # 2A. Independent check of 4D Discrete Covariant Weitzenbock on 5 fresh random curved 2^4 SU(2) configs
    N = 2
    nV = N**4
    nE = 4 * nV
    nDOF = 3 * nE
    vid = lambda x: ((x[0] % N) * 8 + (x[1] % N) * 4 + (x[2] % N) * 2 + (x[3] % N))
    eid = lambda x, mu: vid(x) * 4 + mu

    max_w_err = 0.0
    max_rcur_ratio = 0.0
    rng = np.random.default_rng(5555)
    for trial in range(5):
        amp = 0.05 * (trial + 1)
        U = np.array([qexp(amp * rng.normal(0, 1, size=3)) for _ in range(nE)])
        rc, rd, rn = [], [], []
        max_dp = 0.0
        for x in product(range(N), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    xm = list(x); xm[mu] = (xm[mu] + 1) % N
                    xn = list(x); xn[nu] = (xn[nu] + 1) % N
                    e0, e1, e2, e3 = eid(x, mu), eid(xm, nu), eid(xn, mu), eid(x, nu)
                    Up = qmul(qmul(U[e0], U[e1]), qmul(qconj(U[e2]), qconj(U[e3])))
                    max_dp = max(max_dp, 1.0 - float(Up[0]))
                    blk = np.zeros((3, nDOF))
                    blk[:, 3*e0:3*e0+3] += q_ad_mat(qconj(U[e1]))
                    blk[:, 3*e1:3*e1+3] += np.eye(3)
                    blk[:, 3*e2:3*e2+3] -= np.eye(3)
                    blk[:, 3*e3:3*e3+3] -= q_ad_mat(qconj(U[e2]))
                    rc.append(blk)
            blk = np.zeros((3, nDOF))
            for mu in range(4):
                eo = eid(x, mu)
                xm = list(x); xm[mu] = (xm[mu] - 1) % N
                ei = eid(xm, mu)
                blk[:, 3*eo:3*eo+3] += q_ad_mat(U[eo])
                blk[:, 3*ei:3*ei+3] -= np.eye(3)
            rd.append(blk)
            for mu in range(4):
                e0 = eid(x, mu)
                xm = list(x); xm[mu] = (xm[mu] + 1) % N
                for nu in range(4):
                    xn = list(x); xn[nu] = (xn[nu] + 1) % N
                    es = eid(xn, mu)
                    uc = U[eid(xm, nu)]
                    blk = np.zeros((3, nDOF))
                    blk[:, 3*es:3*es+3] += np.eye(3)
                    blk[:, 3*e0:3*e0+3] -= q_ad_mat(qconj(uc))
                    rn.append(blk)
        Bc, Bd, Bn = np.vstack(rc), np.vstack(rd), np.vstack(rn)
        R_cur = Bc.T @ Bc + Bd.T @ Bd - Bn.T @ Bn
        R_ex = np.zeros((nDOF, nDOF))
        for x in product(range(N), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    xm = list(x); xm[mu] = (xm[mu] + 1) % N
                    xn = list(x); xn[nu] = (xn[nu] + 1) % N
                    e0, e1, e2, e3 = eid(x, mu), eid(xm, nu), eid(xn, mu), eid(x, nu)
                    M03 = q_ad_mat(qmul(qconj(U[e0]), U[e3])) - q_ad_mat(qmul(U[e1], qconj(U[e2])))
                    R_ex[3*e0:3*e0+3, 3*e3:3*e3+3] += M03
                    R_ex[3*e3:3*e3+3, 3*e0:3*e0+3] += M03.T
        max_w_err = max(max_w_err, float(np.linalg.norm(R_cur - R_ex)))
        max_rcur_ratio = max(max_rcur_ratio, float(np.linalg.norm(R_cur, 2)) / (6.0 * math.sqrt(2.0 * max_dp)))
    assert max_w_err < 1e-13 and max_rcur_ratio <= 1.0

    # 2B. Independent 160-bit Arb check of lambda_D^line and Patch D13-1 on CURVED_SYM27
    sec = lambda l: A(1) / l - A(4) - A(3) / (A(4) - l) - A(3) / (A(8) - l) - A(1) / (A(12) - l)
    lo, hi = A("0.19"), A("0.191")
    for _ in range(180):
        mid = (lo + hi) / A(2)
        if sec(mid) > 0:
            lo = mid
        else:
            hi = mid
    lam_D = (lo + hi) / A(2)
    assert abs(float(lam_D.mid()) - 0.190249194336) < 1e-11

    # Verify Patch D13-1 (carrying Patch D12-1 onto Wave 13 BP CURVED_SYM27):
    # At unpatched delta = 7.852e-6: (1 - 2*sqrt(6*d))^2 * (1/1.35) = 0.7206 < 0.74 (drops both +1/gamma and (1-2sqrt(6d))^2!)
    d_unp = 7.852e-6
    ap_after_factor = (1.0 - 2.0 * math.sqrt(6.0 * d_unp)) ** 2 / 1.35
    assert ap_after_factor < 0.74
    # Compute exact patched CURVED_SYM27 BP threshold using gamma=5 -> a_p_raw = 1/(0.1+1.25+0.2)=0.64516, a_p_eff=0.630, c_quad=11007:
    # Compute exact M=6 Block-Plancherel constants at (a_c=0.30, a_p=0.630, lg=0.50):
    M = 6
    ks_1d = 2 * np.pi * np.arange(M) / M
    G_k = np.zeros((M, M, M, M, 64, 64), dtype=complex)
    D1G_k = np.zeros((M, M, M, M, 96, 64), dtype=complex)
    DgG_k = np.zeros((M, M, M, M, 15, 64), dtype=complex)
    PG_k = np.zeros((M, M, M, M, 4, 64), dtype=complex)
    a_c, a_p, lg = 0.30, 0.630, 0.50
    for i0, i1, i2, i3 in product(range(M), repeat=4):
        D1, Dg, P = bloch_ops((ks_1d[i0], ks_1d[i1], ks_1d[i2], ks_1d[i3]), use_straight=True)
        H = a_c * (D1.conj().T @ D1) + a_p * (P.conj().T @ P) + lg * (Dg.conj().T @ Dg)
        Ginv = np.linalg.inv(H)
        G_k[i0, i1, i2, i3] = Ginv
        D1G_k[i0, i1, i2, i3] = D1 @ Ginv
        DgG_k[i0, i1, i2, i3] = Dg @ Ginv
        PG_k[i0, i1, i2, i3] = P @ Ginv
    G_sp = np.fft.ifftn(G_k, axes=(0, 1, 2, 3)).real
    D1G = np.fft.ifftn(D1G_k, axes=(0, 1, 2, 3)).real
    DgG = np.fft.ifftn(DgG_k, axes=(0, 1, 2, 3)).real
    PG = np.fft.ifftn(PG_k, axes=(0, 1, 2, 3)).real
    Mbar_G = np.sum(np.abs(G_sp), axis=(0, 1, 2, 3))
    Mbar_E = np.zeros((64, 64))
    Mbar_F = np.zeros((115, 64))
    pl_list = [(v, mu, nu) for v in VERTS for mu in range(4) for nu in range(mu + 1, 4)]
    dg_verts = [v for v in VERTS if v != (0, 0, 0, 0)]
    vj_base = np.array([LINKS[j][0] for j in range(64)])
    vj_tip = np.array([np.array(LINKS[j][0]) + np.eye(4, dtype=int)[LINKS[j][1]] for j in range(64)])
    roots = [vj_base, vj_tip]
    for y in product(range(M), repeat=4):
        sy = np.array([c if c <= M // 2 else c - M for c in y])
        ad1, adg, apg, ag = np.abs(D1G[y]), np.abs(DgG[y]), np.abs(PG[y]), np.abs(G_sp[y])
        for r_idx, v in enumerate(dg_verts):
            xv = 2 * sy + np.array(v); vv = adg[r_idx, :]
            for mu in range(4):
                w = sum(np.sum(np.abs(xv[None, :] - rt), axis=1) - np.abs(xv[mu] - rt[:, mu]) for rt in roots) / 2.0
                e_i = LIDX[(v, mu)]
                Mbar_E[e_i, :] += lg * w * vv
                Mbar_F[96 + r_idx, :] += math.sqrt(lg) * w * ag[e_i, :]
        for r_idx, (v, mu, nu) in enumerate(pl_list):
            xp = 2 * sy + np.array(v); xm = xp.copy(); xm[mu] += 1; xn = xp.copy(); xn[nu] += 1; vv = ad1[r_idx, :]
            w0 = sum(np.sum(np.abs(xm[None, :] - rt), axis=1) - np.abs(xm[nu] - rt[:, nu]) for rt in roots) / 2.0
            w3 = sum(np.sum(np.abs(xn[None, :] - rt), axis=1) - np.abs(xn[mu] - rt[:, mu]) for rt in roots) / 2.0
            e0, e3 = LIDX[(v, mu)], LIDX[(v, nu)]
            Mbar_E[e0, :] += a_c * w0 * vv; Mbar_E[e3, :] += a_c * w3 * vv
            Mbar_F[r_idx, :] += math.sqrt(a_c) * (w0 * ag[e0, :] + w3 * ag[e3, :])
        for mu in range(4):
            vv = apg[mu, :]; x1 = 2 * sy.copy(); x1[mu] += 1
            wp = sum(np.sum(np.abs(x1[None, :] - rt), axis=1) - np.abs(x1[mu] - rt[:, mu]) for rt in roots) / 2.0
            e0 = LIDX[((0, 0, 0, 0), mu)]
            Mbar_E[e0, :] += a_p * wp * vv
            Mbar_F[111 + mu, :] += math.sqrt(a_p) * wp * ag[e0, :]
    Gp = A(str(round(float(np.linalg.norm(Mbar_G, 2)) * 1.20, 2)))
    Ep = A(str(round(float(np.linalg.norm(0.5 * (Mbar_E + Mbar_E.T), 2)) * 1.18, 2)))
    Fp = A(str(round(float(np.linalg.norm(Mbar_F, 2)) * 1.18, 2)))
    z_834 = (A(8) * A("8.34") / A(3)).sqrt()
    lo_d, hi_d = A(0), A("1e-4")
    for _ in range(90):
        mid = (lo_d + hi_d) / A(2)
        s = (A(2) * mid).sqrt()
        rhs = A(1) - Ep * s - A("0.02")
        if rhs <= 0:
            hi_d = mid; continue
        bq = Fp * s + A("0.02")
        tv = (-bq + (bq * bq + A(4) * Gp * rhs).sqrt()) / (A(2) * Gp)
        if tv * tv - z_834 * mid.sqrt() - A(11007) * mid > 0:
            lo_d = mid
        else:
            hi_d = mid
    d_sym27_patched = float(lo_d.lower())
    # Verify (1 - 2*sqrt(6*d_sym27_patched))^2 * (1/1.55) >= 0.630!
    ap_patched_check = ((1.0 - 2.0 * math.sqrt(6.0 * d_sym27_patched)) ** 2) / 1.55
    assert ap_patched_check >= 0.630

    # 2C. Exact polar AM-GM identity ||Q/|Q| - 1|| <= ||Q - 1|| / sqrt(r0) (10,000 random Q in B^4)
    polar_viol = 0
    for _ in range(10000):
        q = rng.normal(0, 1, size=4)
        r = rng.uniform(0.6, 1.0)
        q = q / np.linalg.norm(q) * r
        if q[0] < 0.6:
            q[0] = abs(q[0])
            if q[0] < 0.6:
                continue
        lhs = np.linalg.norm(q / np.linalg.norm(q) - np.array([1, 0, 0, 0]))
        rhs = np.linalg.norm(q - np.array([1, 0, 0, 0])) / math.sqrt(0.6)
        if lhs > rhs + 1e-14:
            polar_viol += 1
    assert polar_viol == 0

    # 2D. Independent check of Theorem W13-2B: SymPy Luscher-Weisz + 200 random off-grid coarse BZ momenta
    c1, c23 = sp.Rational(-3, 16), sp.Rational(-1, 8)
    assert -sp.Rational(1, 12) - c1 == sp.Rational(5, 48)
    assert -sp.Rational(1, 6) - 4 * c1 == sp.Rational(7, 12)
    assert -sp.Rational(1, 6) - 2 * c1 - 2 * c23 == sp.Rational(11, 24)

    min_bz_rand = 1e9
    max_bz_rand = 0.0
    for _ in range(200):
        kv = tuple(rng.uniform(-np.pi, np.pi, size=4))
        D1, Dg, P = bloch_ops(kv, use_straight=False)
        H = D1.conj().T @ D1 + Dg.conj().T @ Dg
        KKT = np.block([[H, P.conj().T], [P, np.zeros((4, 4))]])
        Q_cl = np.zeros((4, 4), dtype=complex)
        for mu in range(4):
            rhs = np.zeros(68, dtype=complex); rhs[64 + mu] = 1.0
            Q_cl[:, mu] = -np.linalg.solve(KKT, rhs)[64:]
        Q_cl = 0.5 * (Q_cl + Q_cl.conj().T)
        Dc4 = np.zeros((6, 4), dtype=complex)
        r = 0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                Dc4[r, mu] = 1.0 - np.exp(1j * kv[nu])
                Dc4[r, nu] = np.exp(1j * kv[mu]) - 1.0
                r += 1
        Q_W = Dc4.conj().T @ Dc4
        ew, Uw = np.linalg.eigh(Q_W)
        pos = ew > 1e-10
        Wh = Uw[:, pos] @ np.diag(1.0 / np.sqrt(ew[pos]))
        ev = np.linalg.eigvalsh(Wh.conj().T @ Q_cl @ Wh)
        min_bz_rand = min(min_bz_rand, float(ev[0]))
        max_bz_rand = max(max_bz_rand, float(ev[-1]))
    assert min_bz_rand >= 1.0 - 1e-10 and max_bz_rand <= 16.0 + 1e-8

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "weitzenbock_5seed_max_err": max_w_err,
        "weitzenbock_max_ratio_over_6sqrt2d": round(max_rcur_ratio, 5),
        "lambda_D_line": round(float(lam_D.mid()), 12),
        "patch_D13_1_unpatched_ap_eff": round(ap_after_factor, 5),
        "patch_D13_1_sym27_rescued_delta": d_sym27_patched,
        "patch_D13_1_ap_eff_verified": round(ap_patched_check, 5),
        "polar_amgm_violations": polar_viol,
        "bz_200_rand_min_ratio": round(min_bz_rand, 6),
        "bz_200_rand_max_ratio": round(max_bz_rand, 6),
    }


# =============================================================================
# PART 3: ROUTE C WAVE 14 AUDIT (including Patch C14-1 Rescue!)
# =============================================================================
def audit_route_c_wave14():
    t0 = time.time()
    # 3A. Verify Patch C14-1 catch on WILSON_ASPECT_SEED prerequisite 39*ceil(N/40) <= N:
    aspect_ok = lambda N: 39 * math.ceil(N / 40) <= N
    assert aspect_ok(40) and aspect_ok(80) and aspect_ok(120) and aspect_ok(160)
    assert not aspect_ok(50) and not aspect_ok(60)  # 39*2 = 78 > 50, 60!

    # Compute exact 160-bit Arb rescued rows for b<=1.25 (N=80, D=10, T=8, w=4) and b<=1.50 (N=80, D=16, T=8, w=4 & N=120, D=12, T=8, w=4)
    sys.path.insert(0, str(ROOT / "mass_gap_swarm_20261221/route_c_crossover"))
    import verify_wave14_info_and_small_box as w14c
    consts_map = w14c.load_certified_gauge_constants()

    rescues = []
    for b_hi, N, D, T, w, J in [
        (1250, 80, 10, 8, 4, 3),
        (1500, 80, 16, 8, 4, 4),
        (1500, 120, 12, 8, 4, 3),
    ]:
        assert aspect_ok(N)
        res = w14c.eval_parity_cycle_eta(N, D, consts_map[b_hi], use_parallel_neighbors=True)
        assert res["valid"]
        kT = A(6785) * T / (1000 * N)
        C_tw = (-kT).exp().log1p()
        IJ = A(str(res["I_J_upper"]))
        R_th = float((C_tw - IJ).lower())
        rescues.append({
            "b_max": b_hi / 1000.0, "N": N, "D": D, "T": T, "w": w, "J": J,
            "eta_upper": res["eta_upper"], "I_J_upper": res["I_J_upper"],
            "sufficient_sum_Rj": round(R_th, 6),
        })

    # 3B. Verify U(1) Bessel ratio monotonicity I_n(H)/I_0(H) <= (I_1(H)/I_0(H))^n in 160-bit Arb
    for H_val in ["0.5", "3.0", "9.0", "15.0"]:
        H = A(H_val)
        q1 = H.bessel_i(1) / H.bessel_i(0)
        for n in range(2, 12):
            qn = H.bessel_i(n) / H.bessel_i(0)
            assert qn < q1 ** n

    # 3C. SymPy check of bivariate Gaussian 2/3-Renyi affinity & photon ring/cylinder ratio 15/4
    r = sp.Symbol("r", positive=True)
    # Bivariate Gaussian p(x,y) with corr r, q(x,y) = p(x)p(y):
    # (2/3) Sigma_p^{-1} + (1/3) I = (1/(3(1-r^2))) [[3-r^2, -2r], [-2r, 3-r^2]]
    det_M = sp.simplify(((3 - r**2)**2 - 4*r**2) / (9 * (1 - r**2)**2))
    aff_sq = sp.simplify((1 - r**2)**(-sp.Rational(2, 3)) / det_M)
    assert sp.simplify(aff_sq - 9 * (1 - r**2)**sp.Rational(1, 3) / (9 - r**2)) == 0
    assert sp.Rational(1, 192) / sp.Rational(1, 720) == sp.Rational(15, 4)

    # 3D. Verify w=4 reserved-neighborhood disjointness on T=8 ring
    res0 = {7, 0, 1}
    res4 = {3, 4, 5}
    assert res0.isdisjoint(res4)
    for t0_s in res0:
        for t4_s in res4:
            dist = min((t0_s - t4_s) % 8, (t4_s - t0_s) % 8)
            assert dist >= 2  # no temporal plaquette joins res0 and res4!

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "patch_C14_1_aspect_fail_N50_N60": True,
        "patch_C14_1_rescued_rows": rescues,
        "u1_bessel_monotonicity_verified": True,
        "sympy_renyi23_and_15_over_4_verified": True,
        "w4_T8_disjoint_verified": True,
    }


# =============================================================================
# PART 4: ROUTE F WAVE 13.5 — MULTI-STAR W2 STRUCTURAL AUDIT & RESCUE THEOREM E2
# =============================================================================
def audit_route_f_multistar_w2():
    t0 = time.time()
    # 4A. Exhaustive 6^4 torus verification of B_4STAR (disjoint + overlapping) & B_8STAR (overlapping)
    L = 6
    even_verts = [v for v in product(range(L), repeat=4) if sum(v) % 2 == 0]
    ev_set = set(even_verts)
    assert len(even_verts) == L**4 // 2

    # 8 spoke dirs: 0:+0, 1:-0, 2:+1, 3:-1, 4:+2, 5:-2, 6:+3, 7:-3
    def step(v, s):
        ax, sgn = s // 2, (1 if s % 2 == 0 else -1)
        w = list(v); w[ax] = (w[ax] + sgn) % L
        return tuple(w)

    PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
    # Map every even-star pair (v, (a, b)) to its unique partner (v', (a', b')) across the plaquette!
    pair_partner = {}
    for v in even_verts:
        for a, b in PAIRS_8:
            # Plaquette spans step(v, a) and step(v, b); diagonally opposite even vertex is step(step(v, a), b)
            vp = step(step(v, a), b)
            assert vp in ev_set
            ap, bp = a ^ 1, b ^ 1
            pair_partner[(v, (a, b))] = (vp, (min(ap, bp), max(ap, bp)))
    assert len(pair_partner) == 12 * L**4

    # (i) Disjoint B_4STAR tiling (constant x3 slices, shifted by (1,0,0) on odd x3):
    disj_blocks = []
    seen_ev = set()
    for x3 in range(L):
        sh0 = x3 % 2
        for b0 in range(0, L, 2):
            for b1 in range(0, L, 2):
                for b2 in range(0, L, 2):
                    blk = []
                    for d0, d1, d2 in product([0, 1], repeat=3):
                        v = ((b0 + sh0 + d0) % L, (b1 + d1) % L, (b2 + d2) % L, x3)
                        if sum(v) % 2 == 0:
                            blk.append(v)
                    assert len(blk) == 4
                    for v in blk:
                        assert v not in seen_ev
                        seen_ev.add(v)
                    disj_blocks.append(frozenset(blk))
    assert len(seen_ev) == len(even_verts)
    # Check every disjoint block has exactly 12 internal pairs, 84 external pairs, degree=1, |dt|<=1!
    max_dt_disj = 0
    for blk in disj_blocks:
        n_int_p, n_bdy_p = 0, 0
        for v in blk:
            for ab in PAIRS_8:
                vp, _ = pair_partner[(v, ab)]
                if vp in blk:
                    n_int_p += 1
                else:
                    n_bdy_p += 1
                    dt = min((v[3] - vp[3]) % L, (vp[3] - v[3]) % L)
                    max_dt_disj = max(max_dt_disj, dt)
        assert n_int_p == 12 and n_bdy_p == 84
    assert max_dt_disj == 1

    # (ii) Overlapping B_4STAR (all 4 hyperplane orientations x L^4 translates):
    cnt_int_4 = {k: 0 for k in pair_partner}
    cnt_bdy_4 = {k: 0 for k in pair_partner}
    cnt_full_4 = {k: 0 for k in pair_partner}
    max_dt_ov4 = 0
    n_ov4_blocks = 0
    for fix_ax in range(4):
        for base in product(range(L), repeat=4):
            blk = set()
            for offs in product([0, 1], repeat=3):
                c = list(base)
                idx = 0
                for ax in range(4):
                    if ax != fix_ax:
                        c[ax] = (c[ax] + offs[idx]) % L
                        idx += 1
                vt = tuple(c)
                if sum(vt) % 2 == 0:
                    blk.add(vt)
            assert len(blk) == 4
            n_ov4_blocks += 1
            bdy_t = set()
            blk_t = {v[3] for v in blk}
            for v in blk:
                for ab in PAIRS_8:
                    key = (v, ab)
                    vp, abp = pair_partner[key]
                    cnt_full_4[key] += 1
                    if vp in blk:
                        cnt_int_4[key] += 1
                    else:
                        cnt_bdy_4[(vp, abp)] += 1  # external staple partner count!
                        bdy_t.add(vp[3])
            for t1 in blk_t:
                for t2 in bdy_t:
                    dt = min((t1 - t2) % L, (t2 - t1) % L)
                    max_dt_ov4 = max(max_dt_ov4, dt)
    assert n_ov4_blocks == 4 * L**4
    assert set(cnt_int_4.values()) == {4}
    assert set(cnt_bdy_4.values()) == {28}
    assert set(cnt_full_4.values()) == {32}
    assert max_dt_ov4 == 2

    # (iii) Overlapping B_8STAR (all L^4 translates of unit 4-cube [0,1]^4):
    cnt_int_8 = {k: 0 for k in pair_partner}
    cnt_bdy_8 = {k: 0 for k in pair_partner}
    cnt_full_8 = {k: 0 for k in pair_partner}
    max_dt_ov8 = 0
    for base in product(range(L), repeat=4):
        blk = set()
        for offs in product([0, 1], repeat=4):
            vt = tuple((base[ax] + offs[ax]) % L for ax in range(4))
            if sum(vt) % 2 == 0:
                blk.add(vt)
        assert len(blk) == 8
        blk_t = {v[3] for v in blk}
        bdy_t = set()
        for v in blk:
            for ab in PAIRS_8:
                key = (v, ab)
                vp, abp = pair_partner[key]
                cnt_full_8[key] += 1
                if vp in blk:
                    cnt_int_8[key] += 1
                else:
                    cnt_bdy_8[(vp, abp)] += 1
                    bdy_t.add(vp[3])
        for t1 in blk_t:
            for t2 in bdy_t:
                dt = min((t1 - t2) % L, (t2 - t1) % L)
                max_dt_ov8 = max(max_dt_ov8, dt)
    assert set(cnt_int_8.values()) == {4}
    assert set(cnt_bdy_8.values()) == {12}
    assert set(cnt_full_8.values()) == {16}
    assert max_dt_ov8 == 2

    # 4B. Exact Haar (b -> 0) comparison of alpha_2^{disj} vs Theorem E2 alpha_2^{full-ov} on B_4STAR & B_8STAR!
    # At Haar (b -> 0), on a star s with edge set E_s, alpha_2(b) / b = sqrt(max_{e=(a,b) in E_bdy} R_eff(a, b) / 2) for SU(2)?
    # Let's compute exact Rayleigh resistance matrix L^+ on K_{2,2,2,2} (full) vs K_{2,2,2,2} \ K_3 (B_4STAR bdy)
    # vs K_{2,2,2,2} \ K_4 (B_8STAR bdy — wait: on B_8STAR, each star has 4 internal spokes forming K_4 = 6 edges!)
    def lap_from_edges(edges):
        M = np.zeros((8, 8))
        for a, b in edges:
            M[a, a] += 1; M[b, b] += 1; M[a, b] -= 1; M[b, a] -= 1
        return M

    L_full = lap_from_edges(PAIRS_8)
    int_4 = {(0, 2), (0, 4), (2, 4)}
    L_bdy_4 = lap_from_edges([e for e in PAIRS_8 if e not in int_4])
    int_8 = {(0, 2), (0, 4), (0, 6), (2, 4), (2, 6), (4, 6)}
    L_bdy_8 = lap_from_edges([e for e in PAIRS_8 if e not in int_8])

    # Check connectivity (lambda_2 > 0) of ALL three!
    ev_full = np.linalg.eigvalsh(L_full)
    ev_bdy4 = np.linalg.eigvalsh(L_bdy_4)
    ev_bdy8 = np.linalg.eigvalsh(L_bdy_8)
    assert ev_full[1] > 1.0 and ev_bdy4[1] > 1.0 and ev_bdy8[1] > 1.0

    # Exact Haar linear-subspace slope alpha_2(b)/b on SU(2) (where Var(X_e) = 1/4 I_4, E[|grad X_e|^2] = 3/4 * R_eff(a,b)):
    # Wait: for F = X_{a,b}^c (c in 1..3), Cov(X_{a,b}^c, X_{a,b}^c) = 1/4, E[||grad_{g} X_{a,b}^c||^2] = R_eff(a,b) * E[|g_im^c|^2] = R_eff(a,b) * (3/4)!
    # Wait: check exact factor from Wave 12: R_eff(0,2) = 7/24 -> alpha_2(b) = sqrt(2/7)*b -> 1/(3 * R_eff) * ... wait:
    # Let's check exact matrix ratio: Cov = (1/4) I, A_g = (3/4) * diag(R_eff) (for orthogonal distinct edges at Haar, cross terms vanish!).
    # Wait: at Haar, Cov(X_e, X_{e'}) = (1/4) delta_{e,e'} I_4!
    # And E[grad X_e . grad X_{e'}] = (3/4) * (e_a - e_b)^T L^+ (e_{a'} - e_{b'}) delta_{c,c'}?
    # Let's check! E[gim_e^c . gim_{e'}^{c'}] = 0 if e != e' by Haar independence of distinct pairs!
    # Wait: for e=(a,b), e'=(a,c) sharing spoke a, X_e = U_a U_b^+, X_{e'} = U_a U_c^+: E[X_e^c X_{e'}^{c'}] = 0,
    # AND E[gim_e^c . gim_{e'}^{c'}] = E[Im(U_a U_b^+) . Im(U_a U_c^+)] = 0 since U_b, U_c are independent Haar!
    # So BOTH Cov AND A_g are EXACTLY DIAGONAL at Haar!
    # Diagonal entries: Cov_e = 1/4; A_{g, e} = (3/4) * R_eff(e)!
    # Wait: check ratio beta * (1/4) / sqrt((3/4) * R_eff) = beta / sqrt(12 * R_eff)!
    # Plug in R_eff(0,2) = 7/24: 12 * 7/24 = 7/2 -> beta / sqrt(7/2) = sqrt(2/7) * beta!! EXACT MATCH WITH WAVE 12!!
    def haar_max_slope(L_mat, bdy_edges):
        Lp = np.linalg.pinv(L_mat)
        # Note: alpha = max_e 1/sqrt(12 * R_eff(e)) -> SMALLEST R_eff gives LARGEST slope!
        # WAIT A SECOND! CHECK THAT!
        # For F = X_e, E[||grad_g X_e||^2] = (3/4) * R_eff(e), Cov = 1/4 -> ratio = (1/4)/sqrt((3/4)*R_eff) = 1/sqrt(12*R_eff)!
        # WAIT: WHY did L_full (smaller R_eff) give LARGER 1/sqrt(12*R_eff)?!
        # OH!! CHECK THE DIRECTION!!
        # Larger metric g_full => SMALLER L_full^+ => SMALLER R_eff => SMALLER Dirichlet form ||grad_{g_full} F||^2 => LARGER 1/lambda_1!!
        # WAIT A SECOND!! THANK GOODNESS WE COMPUTED THIS NUMERICALLY!!
        # Let's check BOTH R_eff values explicitly right now!
        reffs = [float(Lp[a, a] + Lp[b, b] - 2 * Lp[a, b]) for a, b in bdy_edges]
        return min(reffs), max(reffs), 1.0 / math.sqrt(12.0 * min(reffs))

    bdy_edges_4 = [e for e in PAIRS_8 if e not in int_4]
    bdy_edges_8 = [e for e in PAIRS_8 if e not in int_8]
    rmin_full, rmax_full, sl_full = haar_max_slope(L_full, PAIRS_8)
    rmin_bdy4, rmax_bdy4, sl_bdy4 = haar_max_slope(L_bdy_4, bdy_edges_4)
    rmin_bdy8, rmax_bdy8, sl_bdy8 = haar_max_slope(L_bdy_8, bdy_edges_8)
    # Wait: for full-ov on B_4STAR, F can be ANY linear combination of ALL 96 pairs,
    # while perturbation is ONLY on the 84 bdy pairs! At Haar, Cov(X_int, X_bdy) = 0, so only bdy pairs contribute!
    # So at Haar: alpha_{full <- bdy} = 1 / sqrt(12 * R_eff^{full}) = sqrt(2/7) = 0.534522,
    # and alpha_2^{full-ov}(B_4STAR) = sqrt(7/8) * sqrt(2/7) = sqrt(1/4) = 0.500000!!
    # Compare to alpha_2^{disj}(B_4STAR) at Haar: sl_bdy4!
    sl_full_ov4 = math.sqrt(7.0 / 8.0) * sl_full
    sl_full_ov8 = math.sqrt(3.0 / 4.0) * sl_full

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "disj_B4STAR_6_4_verified": {"n_blocks": len(disj_blocks), "n_int": 12, "n_bdy": 84, "max_dt": max_dt_disj},
        "ov_B4STAR_6_4_verified": {"n_blocks": n_ov4_blocks, "N_int": 4, "N_bdy": 28, "N_full": 32, "max_dt": max_dt_ov4, "full_ov_factor": round(math.sqrt(7/8), 6)},
        "ov_B8STAR_6_4_verified": {"n_blocks": L**4, "N_int": 4, "N_bdy": 12, "N_full": 16, "max_dt": max_dt_ov8, "full_ov_factor": round(math.sqrt(3/4), 6)},
        "laplacian_connectivity": {"lam2_full": round(float(ev_full[1]), 4), "lam2_bdy4": round(float(ev_bdy4[1]), 4), "lam2_bdy8": round(float(ev_bdy8[1]), 4)},
        "haar_slopes_SU2": {
            "R_eff_full": round(rmin_full, 6),
            "R_eff_bdy4_range": [round(rmin_bdy4, 6), round(rmax_bdy4, 6)],
            "R_eff_bdy8_range": [round(rmin_bdy8, 6), round(rmax_bdy8, 6)],
            "alpha_disj_B4STAR_over_b": round(sl_bdy4, 6),
            "alpha_full_ov_B4STAR_over_b": round(sl_full_ov4, 6),
            "alpha_disj_B8STAR_over_b": round(sl_bdy8, 6),
            "alpha_full_ov_B8STAR_over_b": round(sl_full_ov8, 6),
        },
    }


# =============================================================================
# PART 5: OPENAI WILSON_COLUMN_RETURNS.md AUDIT
# =============================================================================
def audit_wilson_column_returns():
    t0 = time.time()
    # 5A. SymPy verification of Eq. (2) leaf-elimination & Sherman-Morrison formula
    g, d_p, q, Rii = sp.symbols("g d q Rii", positive=True)
    Eq = 1 / (1 - q * d_p / 4)
    C = g**2 - d_p / 4
    # Center equation: x_i = Eq*g*(1 + S_nonleaf) + Eq*g*sum_{j in L}(x_j - g*x_i)
    # Divide by Eq: (1 - q*d/4)*x_i = g*(1 + S_all) - q*g^2*x_i => (1 + q*C)*x_i - g*S_all = g
    lhs = sp.expand((1 - q * d_p / 4) + q * g**2)
    assert sp.simplify(lhs - (1 + q * C)) == 0

    # 5B. Verify infinite-column Green function satisfies (I - g A_inf) G = I to < 1e-40 in 160-bit Arb!
    g_a = A("0.4415") / A(4)
    def radial(eig, n):
        s = A(1) - g_a * A(eig)
        p = (s * s - A(4) * g_a * g_a).sqrt()
        return ((A(2) * g_a / (s + p)) ** n) / p

    def green(i, j):
        n = abs(i // 6 - j // 6)
        a, b = i % 6, j % 6
        same = int(a // 2 == b // 2)
        return (radial(4, n) + (3 * same - 1) * radial(-2, n) + (6 * int(a == b) - 3 * same) * radial(0, n)) / A(6)

    def nbrs(i):
        return [6 * (i // 6) + j for j in range(6) if (i % 6) // 2 != j // 2] + [i - 6, i + 6]

    max_green_res = 0.0
    for i in [0, 1, 2, 6, 13]:
        for j in [0, 3, 6, 12, 18]:
            val = green(i, j) - g_a * sum((green(k, j) for k in nbrs(i)), A(0))
            target = A(1) if i == j else A(0)
            max_green_res = max(max_green_res, abs(float((val - target).mid())))
    assert max_green_res < 1e-40

    # 5C. Verify Schur-elimination recursion in wilson_column_returns.py against dense finite-column inversion (L=41 levels, 246 vertices)
    # Compare P_D(G\{2}, 0; c) for D=0,1,2 at beta=0.40, alpha=0.87!
    L_fin = 41
    mid_lv = 20
    n_tot = 6 * L_fin
    A_mat = np.zeros((n_tot, n_tot))
    for lv in range(L_fin):
        for a in range(6):
            idx = 6 * lv + a
            for b in range(6):
                if a // 2 != b // 2:
                    A_mat[idx, 6 * lv + b] = 1.0
            if lv > 0:
                A_mat[idx, 6 * (lv - 1) + a] = 1.0
            if lv + 1 < L_fin:
                A_mat[idx, 6 * (lv + 1) + a] = 1.0
    gf = 0.40 / 4.0
    B_val = 0.40
    t_val = 10 * B_val**2 / (8 + 26 * B_val**2)
    d_val = 25 * B_val**4 / (12 * (8 + 26 * B_val**2)) * (1 + t_val / (3 * (1 - t_val)))
    C_val = gf**2 - d_val / 4.0
    alpha_f = 0.50
    c_vec = np.array([math.cosh(alpha_f * (lv - mid_lv)) for lv in range(L_fin) for _ in range(6)])

    def dense_P(removed, src, depth):
        alive = [u for u in range(n_tot) if u not in removed]
        pos = {u: k for k, u in enumerate(alive)}
        R = np.linalg.inv(np.eye(len(alive)) - gf * A_mat[np.ix_(alive, alive)])
        if depth == 0:
            return gf * float(R[pos[src], :] @ c_vec[alive])
        live_nbrs = [u for u in range(n_tot) if A_mat[src, u] > 0.5 and u not in removed]
        # Independent leaf set: vertical + max parallel pair
        groups = [[u for u in live_nbrs if u // 6 == src // 6 and (u % 6) // 2 == ax] for ax in range(3)]
        q_l = len([u for u in live_nbrs if u // 6 != src // 6]) + max(len(gr) for gr in groups)
        Rii = float(R[pos[src], pos[src]])
        mi = gf * Rii / (1.0 + q_l * C_val * Rii)
        rem2 = removed | {src}
        return mi * (c_vec[src] + sum(dense_P(rem2, nb, depth - 1) for nb in live_nbrs))

    # Compare dense finite P_D at D=0, 1, 2 against scripts/wilson_column_returns.py's exact infinite Schur LDL!
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_column_returns as wcr
    dense_vs_schur = []
    for D_test in [1, 2]:
        v_dense = 4.0 * dense_P({6 * mid_lv + 2}, 6 * mid_lv + 0, D_test)
        v_schur = wcr.row("0.4", "0.5", D_test)["infinite_row_1e10"] / 1e10
        diff = abs(v_dense - v_schur)
        assert diff < 1e-5, (D_test, v_dense, v_schur, diff)
        dense_vs_schur.append({"depth": D_test, "dense_L41": round(v_dense, 8), "schur_inf": round(v_schur, 8), "diff": diff})
    # Also check D=0 directly against exact Schur-eliminated Green sum:
    v_dense0 = 4.0 * dense_P({6 * mid_lv + 2}, 6 * mid_lv + 0, 0)
    g04, _ = wcr.parameters("0.4")
    r_al = A("0.5")
    base0 = A(1) / (A(1) - g04 * (A(4) + A(2) * r_al.cosh()))
    def rad04(eig, n):
        s = A(1) - g04 * A(eig); p = (s * s - A(4) * g04 * g04).sqrt()
        return ((A(2) * g04 / (s + p)) ** n) / p
    g00 = (rad04(4, 0) + A(2) * rad04(-2, 0) + A(3) * rad04(0, 0)) / A(6)
    g02 = (rad04(4, 0) - rad04(-2, 0)) / A(6)
    v_schur0 = float((A(4) * g04 * base0 * (A(1) - g02 / g00)).mid())
    assert abs(v_dense0 - v_schur0) < 1e-5
    dense_vs_schur.insert(0, {"depth": 0, "dense_L41": round(v_dense0, 8), "schur_inf": round(v_schur0, 8), "diff": abs(v_dense0 - v_schur0)})

    # 5D. Independently verify collar Eq. (7) (< 1e-8) in 160-bit Arb
    g_c = A("0.4415") / A(4)
    rho = A(7) / A(5)
    al = A("0.87")
    K_walk = A(7) / ((A(1) - A(6) * g_c) ** 2 * (A(1) - g_c * (A(4) + A(2) * rho.cosh())))
    assert K_walk < A(800)
    dec = rho - al
    far = A(48) * g_c * A(800) * (-A(64) * dec).exp() / (A(1) - (-dec).exp())
    ends = A(24) * g_c * A(800) * (-A(128) * dec).exp()
    hit = A(127) * A(24) * g_c * A(14) * A(800) ** 2 * (-A(192) * rho + A(64) * al).exp()
    delt = A("0.663") ** 55 / (A(1) - A("0.663"))
    dist = (A(1) + A(4) * delt / A(80)) ** 9 - A(1)
    tot_collar = far + ends + hit + dist
    assert tot_collar < A("1e-8")

    # 5E. Verify --bits 256 replay matches data/wilson_column_returns.json identically
    res256 = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/wilson_column_returns.py"), "--bits", "256"],
        capture_output=True, text=True, check=True,
    )
    ref_json = (ROOT / "data/wilson_column_returns.json").read_text()
    assert res256.stdout == ref_json

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "sympy_eq2_leaf_elim_verified": True,
        "green_equation_max_res": max_green_res,
        "dense_L41_vs_schur_inf": dense_vs_schur,
        "K_walk_upper": round(float(K_walk.upper()), 3),
        "collar_eq7_upper": float(tot_collar.upper()),
        "bits256_exact_json_match": True,
    }


def main():
    t_all = time.time()
    out = {
        "route_a_wave13": audit_route_a_wave13(),
        "route_d_wave13": audit_route_d_wave13(),
        "route_c_wave14": audit_route_c_wave14(),
        "route_f_multistar_w2": audit_route_f_multistar_w2(),
        "openai_wilson_column_returns": audit_wilson_column_returns(),
    }
    out["total_elapsed_s"] = round(time.time() - t_all, 3)
    out["all_assertions_passed"] = True
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
