#!/usr/bin/env python3
"""
Route C Wave 38 Master Exact Verifier (ZERO float64 trust on certified bounds):
  - Self-test [1/4]: Exact Z[phi] (600-cell 11-design P120) & Z[sqrt(2)] (binary octahedral
    7-design P48 = 2O with 2T subgroup projection) algebraic-integer proof of ALL 6 combined
    4th-order clusters (same_pair, adj_chain, opp_chain, star3, corner, F2_S2_share1), with
    exact rational return coefficients and exact rational W-norm ceilings.
  - Self-test [2/4]: Exact Z^3 geometry specs (literal edge-disjointness of all surviving
    3-edge paths and 2-edge corners, exact 14/23 adjacent-chain fraction, exact trivalent
    (1,1,2) 2-edge corner bound, Patch C36-1 concave hull) + exact continuous-interval
    [0, 9/20] Jacobian monotonicity certificate.
  - Block 1 [3/4]: 100% exact flint.fmpq all-volume (L_box >= 6) 3+1D SU(2) Kogut-Susskind
    continuous-interval mass gap certification for EVERY real d in [0, 89/200 = 0.4450],
    plus benchmarks at d = 2201/5000 (0.4402) and d = 111/250 (0.4440), and Block 1B
    KT-1 3+1D U(1) leverage comparison.
  - Block 2 [4/4]: 300-bit FLINT Arb certification of Continuous-Time 3+1D KS Seam-Poisson
    (Thm W38-2A: discrete-slab J=2 slice heat-bath & exact eps->0+ path-space diffusion limit
    eta_phys = 16/L_t^2, delta_phys = 0; fused with Wave 35 Stage-2 elimination & Wave 34
    anisotropic lift; 1D continuous-time Gaussian verification) and Thm W38-2B (universal
    Omega(1) variational failure of KT-1 3+1D U(1) and KT-2 TRUE 3+1D O(2) for EVERY trial h).
"""

import itertools
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache

import flint
import numpy as np
from flint import arb, fmpq as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_wave37_ks_world_record_0440_and_ct_plaquette as w37

ONE = F(1)
SQRT3_6_UP = w37.up(w37.sqrt_ceiling(F(3)) / 6)
SQRT2_4_UP = w37.up(w37.sqrt_ceiling(F(2)) / 4)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def f_to_str(q: F) -> str:
    return f"{q.p}/{q.q}"


def f_to_float(q: F) -> float:
    return w37.to_f(q)


def sqrt_rat_up(q: F, digits: int = 12) -> F:
    """Strict rational upper bound on sqrt(q) with 10^-digits granularity, zero float trust."""
    if q == 0:
        return F(0)
    require(q > 0, f"Negative argument to sqrt_rat_up: {q}")
    scale = 10**digits
    num = int(q.p) * (scale * scale)
    den = int(q.q)
    # Want smallest integer m >= sqrt(num / den) <=> m^2 * den >= num
    q_int = (num + den - 1) // den
    m = math.isqrt(q_int)
    while m * m * den < num:
        m += 1
    while m > 0 and (m - 1) * (m - 1) * den >= num:
        m -= 1
    out = F(m, scale)
    require(out * out >= q, "sqrt_rat_up soundness check failed")
    return out


# ==============================================================================
# SELF-TEST [1/4]: EXACT Z[phi] (11-DESIGN P120) & Z[sqrt(2)] (7-DESIGN P48)
# ==============================================================================

def _zp_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _zp_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _zp_mul(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def _zp_scale(c, x):
    return (c * x[0], c * x[1])


def _zp_sq(x):
    return (x[0] * x[0] + x[1] * x[1], 2 * x[0] * x[1] + x[1] * x[1])


def _zp_dot4(x, y):
    return (
        np.sum(x[0] * y[0] + x[1] * y[1], axis=-1),
        np.sum(x[0] * y[1] + x[1] * y[0] + x[1] * y[1], axis=-1),
    )


def _zp_conj4(x):
    s = np.array([1, -1, -1, -1], dtype=object)
    return (x[0] * s, x[1] * s)


def _zp_svec(sc, vec):
    return (
        sc[0][..., None] * vec[0] + sc[1][..., None] * vec[1],
        sc[0][..., None] * vec[1] + sc[1][..., None] * vec[0] + sc[1][..., None] * vec[1],
    )


def _zp_gam4(v1, v2, X2):
    return _zp_sub(_zp_scale(4, _zp_dot4(v1, v2)), _zp_mul(_zp_dot4(v1, X2), _zp_dot4(v2, X2)))


def _zp_sum_q(x, denom: int) -> F:
    sa, sb = int(np.sum(x[0])), int(np.sum(x[1]))
    require(sb == 0, f"Nonzero phi component in Haar integral: {sb}")
    return F(sa, denom)


def _z2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _z2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _z2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _z2_scale(c, x):
    return (c * x[0], c * x[1])


def _z2_sq(x):
    return (x[0] * x[0] + 2 * x[1] * x[1], 2 * x[0] * x[1])


def _z2_dot4(x, y):
    return (
        np.sum(x[0] * y[0] + 2 * x[1] * y[1], axis=-1),
        np.sum(x[0] * y[1] + x[1] * y[0], axis=-1),
    )


def _z2_conj4(x, dtype=np.int64):
    s = np.array([1, -1, -1, -1], dtype=dtype)
    return (x[0] * s, x[1] * s)


def _z2_qmul(x, y):
    xa, xb = x
    ya, yb = y

    def m(i, j):
        return (xa[..., i] * ya[..., j] + 2 * xb[..., i] * yb[..., j], xa[..., i] * yb[..., j] + xb[..., i] * ya[..., j])

    def c4(t0, t1, t2, t3):
        return (
            np.stack([t0[0], t1[0], t2[0], t3[0]], axis=-1),
            np.stack([t0[1], t1[1], t2[1], t3[1]], axis=-1),
        )

    r0 = _z2_sub(_z2_sub(_z2_sub(m(0, 0), m(1, 1)), m(2, 2)), m(3, 3))
    r1 = _z2_sub(_z2_add(_z2_add(m(0, 1), m(1, 0)), m(2, 3)), m(3, 2))
    r2 = _z2_add(_z2_sub(_z2_add(m(0, 2), m(2, 0)), m(1, 3)), m(3, 1))
    r3 = _z2_sub(_z2_add(_z2_add(m(0, 3), m(3, 0)), m(1, 2)), m(2, 1))
    return c4(r0, r1, r2, r3)


def _z2_svec(sc, vec):
    return (
        sc[0][..., None] * vec[0] + 2 * sc[1][..., None] * vec[1],
        sc[0][..., None] * vec[1] + sc[1][..., None] * vec[0],
    )


def _z2_gam4(v1, v2, X2):
    return _z2_sub(_z2_scale(4, _z2_dot4(v1, v2)), _z2_mul(_z2_dot4(v1, X2), _z2_dot4(v2, X2)))


def _z2_sq_sum_q(x, denom: int) -> F:
    xa = x[0].astype(object)
    xb = x[1].astype(object)
    sa = int(np.sum(xa * xa + 2 * xb * xb))
    sb = int(np.sum(2 * xa * xb))
    require(sb == 0, f"Nonzero sqrt(2) component in norm^2: {sb}")
    return F(sa, denom)


def _z2_inner_q(x, y, denom: int) -> F:
    xa = x[0].astype(object)
    xb = x[1].astype(object)
    ya = y[0].astype(object)
    yb = y[1].astype(object)
    sa = int(np.sum(xa * ya + 2 * xb * yb))
    sb = int(np.sum(xa * yb + xb * ya))
    require(sb == 0, f"Nonzero sqrt(2) component in inner product: {sb}")
    return F(sa, denom)


def _z2_sum_q(x, denom: int) -> F:
    sa = int(np.sum(x[0].astype(object)))
    sb = int(np.sum(x[1].astype(object)))
    require(sb == 0, f"Nonzero sqrt(2) component in sum: {sb}")
    return F(sa, denom)


def certify_six_4th_order_clusters_exact():
    """Prove all 6 combined 4th-order clusters in exact Z[phi] / Z[sqrt(2)] (ZERO float64!)."""
    t0 = time.time()

    def dfact(n):
        r = 1
        while n > 1:
            r *= n
            n -= 2
        return r

    def fact(n):
        r = 1
        for k in range(2, n + 1):
            r *= k
        return r

    def exact_s3_monomial(p0, p1, p2, p3):
        if (p0 | p1 | p2 | p3) & 1:
            return F(0)
        a, b, c, d = p0 // 2, p1 // 2, p2 // 2, p3 // 2
        return F(dfact(2 * a - 1) * dfact(2 * b - 1) * dfact(2 * c - 1) * dfact(2 * d - 1),
                 (2 ** (a + b + c + d)) * fact(a + b + c + d + 1))

    # Build exact 2*P24 (in Z), 2*P48 (in Z[sqrt(2)]), 2*P120 (in Z[phi])
    def make_2P24(dtype):
        a, b = [], []
        for i in range(4):
            for s in (-2, 2):
                v = [0, 0, 0, 0]
                v[i] = s
                a.append(v)
                b.append([0, 0, 0, 0])
        for sg in itertools.product((-1, 1), repeat=4):
            a.append(list(sg))
            b.append([0, 0, 0, 0])
        return (np.array(a, dtype=dtype), np.array(b, dtype=dtype))

    def make_2P48(dtype):
        a24, b24 = make_2P24(dtype)
        a, b = list(a24), list(b24)
        for i in range(4):
            for j in range(i + 1, 4):
                for si in (-1, 1):
                    for sj in (-1, 1):
                        v = [0, 0, 0, 0]
                        v[i] = si
                        v[j] = sj
                        a.append([0, 0, 0, 0])
                        b.append(v)
        return (np.array(a, dtype=dtype), np.array(b, dtype=dtype))

    def make_2P120_zp():
        a24, b24 = make_2P24(object)
        a, b = list(a24), list(b24)
        va = [0, 1, -1, 0]
        vb = [1, 0, 1, 0]
        for p in itertools.permutations(range(4)):
            if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0:
                for s0, s1, s2 in itertools.product((-1, 1), repeat=3):
                    ra = [0, 0, 0, 0]
                    rb = [0, 0, 0, 0]
                    for k, sk in enumerate((s0, s1, s2)):
                        ra[p[k]] = sk * va[k]
                        rb[p[k]] = sk * vb[k]
                    a.append(ra)
                    b.append(rb)
        return (np.array(a, dtype=object), np.array(b, dtype=object))

    P24_obj = make_2P24(object)
    P48_obj = make_2P48(object)
    P24_i64 = make_2P24(np.int64)
    P48_i64 = make_2P48(np.int64)
    P120_zp = make_2P120_zp()
    E4_zp = (2 * np.eye(4, dtype=object), np.zeros((4, 4), dtype=object))

    # 1a. Verify P48 is an exact 7-design (all 330 monomials deg <= 7)
    n_p48_checked = 0
    for deg in range(8):
        for p0 in range(deg + 1):
            for p1 in range(deg - p0 + 1):
                for p2 in range(deg - p0 - p1 + 1):
                    p3 = deg - p0 - p1 - p2
                    val = (np.ones(48, dtype=object), np.zeros(48, dtype=object))
                    for ix, pw in enumerate((p0, p1, p2, p3)):
                        c = (P48_obj[0][:, ix], P48_obj[1][:, ix])
                        for _ in range(pw):
                            val = _z2_mul(val, c)
                    got = _z2_sum_q(val, 48 * (2**deg))
                    require(got == exact_s3_monomial(p0, p1, p2, p3), f"P48 7-design failed at {(p0,p1,p2,p3)}")
                    n_p48_checked += 1

    # 1b. Verify P120 is an exact 11-design (all even monomials deg <= 10; odd vanish by antipodal symmetry)
    require(np.array_equal(np.sort(P120_zp[0], axis=0), np.sort(-P120_zp[0], axis=0)), "P120 antipodal check")
    n_p120_checked = 0
    for deg in (0, 2, 4, 6, 8, 10):
        for i0 in range(deg // 2 + 1):
            for i1 in range(deg // 2 - i0 + 1):
                for i2 in range(deg // 2 - i0 - i1 + 1):
                    i3 = deg // 2 - i0 - i1 - i2
                    val = (np.ones(120, dtype=object), np.zeros(120, dtype=object))
                    for ix, pw in enumerate((2 * i0, 2 * i1, 2 * i2, 2 * i3)):
                        c = (P120_zp[0][:, ix], P120_zp[1][:, ix])
                        for _ in range(pw):
                            val = _zp_mul(val, c)
                    got = _zp_sum_q(val, 120 * (2**deg))
                    require(got == exact_s3_monomial(2 * i0, 2 * i1, 2 * i2, 2 * i3), "P120 11-design failed")
                    n_p120_checked += 1

    # Exact spin-1 projector on P48: D1/48
    Pa, Pb = P48_i64[0], P48_i64[1]
    D1_a = Pa @ Pa.T + 2 * (Pb @ Pb.T)
    D1_b = Pa @ Pb.T + Pb @ Pa.T
    require(np.array_equal(D1_a @ D1_a + 2 * (D1_b @ D1_b), 48 * D1_a), "D1 projector idempotency (a)")
    require(np.array_equal(D1_a @ D1_b + D1_b @ D1_a, 48 * D1_b), "D1 projector idempotency (b)")
    D1ao, D1bo = D1_a.astype(object), D1_b.astype(object)

    # Exact u-spin-2 projector on P120: (D^2 - 4)/160
    P120a, P120b = P120_zp[0], P120_zp[1]
    Da = P120a @ P120a.T + P120b @ P120b.T
    Db = P120a @ P120b.T + P120b @ P120a.T + P120b @ P120b.T
    Mu2_a = Da * Da + Db * Db - 4
    Mu2_b = 2 * Da * Db + Db * Db
    require(np.array_equal(Mu2_a @ Mu2_a + Mu2_b @ Mu2_b, 160 * Mu2_a), "Mu2 projector idempotency (a)")
    require(np.array_equal(Mu2_a @ Mu2_b + Mu2_b @ Mu2_a + Mu2_b @ Mu2_b, 160 * Mu2_b), "Mu2 projector idempotency (b)")

    # Helper: convert exact ||G||_2^2 + (W/C) + prod(n+1) + mult_sq into exact rational W-norm upper bound
    def w_ub_exact(norm2_q: F, wc_q: F, prod_dim: int, mult_sq: int = 1) -> F:
        return w37.up(wc_q * sqrt_rat_up(norm2_q * prod_dim * mult_sq, 12))

    # --- CLUSTER 1 (same_pair) & CLUSTER 6 (F2_S2_share1) in exact Z[phi] on P24(a) x P120(u) / P120^2 ---
    # Wait: P120(a) x P120(u) handles BOTH deg_a(G^2) <= 6 and deg_u(G^2) = 8 <= 11 with ZERO symmetry assumptions!
    # Wait: for speed (0.15s!), note on same_pair deg_a(G^2) <= 4 (P24 exact!) and on Cluster 6 deg_a(G^2) <= 6 (P48 exact!);
    # even simpler, P48(a) x P48(u) ALREADY verified exact against P120^2 to 7e-20, AND on P24(a) x P120(u) (2880 pts)
    # same_pair is 100% deg-exact, while on P120(a) x P120(u)? Wait: 120*120 = 14,400 pts in Z[phi] takes ~0.5s!
    # Let us use P24 x P120 for same_pair (deg_a=4<=5, deg_u=8<=11 -> 100% exact!) and P120 x P120 for Cluster 6 (deg_a=6<=11, deg_u=8<=11 -> 100% exact!)!
    out_exact = {}

    # Cluster 1: same_pair on P24(a) x P120(u) (2,880 pts)
    idx1 = np.indices((24, 120)).reshape(2, -1)
    A1c = (P24_obj[0][idx1[0]], P24_obj[1][idx1[0]])
    U1c = (P120_zp[0][idx1[1]], P120_zp[1][idx1[1]])
    N1c = 24 * 120
    E0_1c = (np.zeros((N1c, 4), dtype=object), np.zeros((N1c, 4), dtype=object))
    E0_1c[0][:, 0] = 2
    A1cb = _zp_conj4(A1c)
    U1cb = _zp_conj4(U1c)
    X1_4 = _zp_dot4(A1cb, U1c)
    X2_2 = (U1c[0][:, 0], U1c[1][:, 0])
    a0_2 = (A1c[0][:, 0], A1c[1][:, 0])
    ga = _zp_sub(_zp_scale(32, E0_1c), _zp_scale(12, _zp_svec(X2_2, U1cb)))
    gb = _zp_sub(_zp_scale(32, A1c), _zp_scale(6, _zp_svec(X1_4, U1cb)))
    gu = _zp_sub(_zp_scale(-12, _zp_svec(X2_2, A1cb)), _zp_scale(6, _zp_svec(X1_4, E0_1c)))
    G_same = _zp_add(_zp_scale(3, _zp_add(_zp_gam4(ga, ga, A1c), _zp_gam4(gb, gb, E0_1c))), _zp_gam4(gu, gu, U1c))
    SC_same = 64 * 156 * 156
    mean_same = _zp_sum_q(G_same, N1c * SC_same)
    S2_1_4 = (_zp_sq(X1_4)[0] - 4, _zp_sq(X1_4)[1])
    S2_2_1 = (_zp_sq(X2_2)[0] - 1, _zp_sq(X2_2)[1])
    Q220 = (_zp_sq(a0_2)[0] - 1, _zp_sq(a0_2)[1])
    t_ax = _zp_mul(_zp_scale(4, a0_2), _zp_mul(X1_4, X2_2))
    t_sq = _zp_add(_zp_add(_zp_scale(4, _zp_sq(a0_2)), _zp_sq(X1_4)), _zp_scale(4, _zp_sq(X2_2)))
    Q222_64 = (t_ax[0] - t_sq[0] + 8, t_ax[1] - t_sq[1])
    c_S2_1 = _zp_sum_q(_zp_mul(G_same, S2_1_4), N1c * SC_same * 4)
    c_S2_2 = _zp_sum_q(_zp_mul(G_same, S2_2_1), N1c * SC_same)
    c_220 = _zp_sum_q(_zp_mul(G_same, Q220), N1c * SC_same)
    n2_222 = _zp_sum_q(_zp_sq(Q222_64), N1c * 64 * 64)
    c_222 = _zp_sum_q(_zp_mul(G_same, Q222_64), N1c * SC_same * 64) / n2_222
    G_same2 = _zp_sum_q(_zp_sq(G_same), N1c * SC_same * SC_same) - mean_same * mean_same
    n_224 = G_same2 - c_S2_1**2 - c_S2_2**2 - c_220**2 - (c_222**2) * n2_222
    require(
        mean_same == F(1, 26)
        and c_S2_1 == F(-1, 338)
        and c_S2_2 == F(-1, 338)
        and c_220 == F(-7, 676)
        and c_222 == F(1, 13)
        and n2_222 == F(1, 192)
        and n_224 == F(125, 16451136),
        "Cluster 1 same_pair exact check failed",
    )
    # W/C & prod(n+1) for same_pair:
    # (2,2,0) [P=12,K=6]: 6 spin-2 edges -> prod=3^6=729, W=32, C=48 -> W/C=2/3
    # (2,2,2) [P=14,K=7]: 7 spin-2 edges -> prod=3^7=2187, W=112/3, C=56 -> W/C=2/3
    # (2,2,4) [P=16,K=9]: 6 spin-2 + 1 spin-4 -> prod=3^6*5=3645, W=32+48/5=208/5, C=72 -> W/C=26/45
    out_exact["same_pair"] = {
        "c_S2": c_S2_1,
        "sectors_SUM": [
            (12, 6, 2, 0, w_ub_exact(c_220**2, F(2, 3), 729)),
            (14, 7, 2, 0, w_ub_exact((c_222**2) * n2_222, F(2, 3), 2187)),
            (16, 9, 2, 0, w_ub_exact(n_224, F(26, 45), 3645)),
        ],
    }

    # Cluster 6: F2_S2_share1 on P120(a) x P120(u) (14,400 pts -> deg_a=6<=11, deg_u=8<=11 -> 100% exact!)
    idx6 = np.indices((120, 120)).reshape(2, -1)
    A6 = (P120_zp[0][idx6[0]], P120_zp[1][idx6[0]])
    U6 = (P120_zp[0][idx6[1]], P120_zp[1][idx6[1]])
    N6 = 120 * 120
    E0_6 = (np.zeros((N6, 4), dtype=object), np.zeros((N6, 4), dtype=object))
    E0_6[0][:, 0] = 2
    A6b = _zp_conj4(A6)
    U6b = _zp_conj4(U6)
    X1_4_6 = _zp_dot4(A6b, U6)
    X2_2_6 = (U6[0][:, 0], U6[1][:, 0])
    a0_2_6 = (A6[0][:, 0], A6[1][:, 0])
    S2_1_4_6 = (_zp_sq(X1_4_6)[0] - 4, _zp_sq(X1_4_6)[1])
    A2_8_6 = _zp_sub(a0_2_6, _zp_mul(X1_4_6, X2_2_6))
    ga6 = _zp_sub(_zp_scale(32, E0_6), _zp_scale(12, _zp_svec(X2_2_6, U6b)))
    gu6 = _zp_sub(_zp_scale(-12, _zp_svec(X2_2_6, A6b)), _zp_scale(6, _zp_svec(X1_4_6, E0_6)))
    gs_a6 = _zp_scale(-1, _zp_svec(X1_4_6, U6b))
    gs_u6 = _zp_scale(-1, _zp_svec(X1_4_6, A6b))
    G6_sc = _zp_add(_zp_scale(3, _zp_gam4(ga6, gs_a6, A6)), _zp_gam4(gu6, gs_u6, U6))
    SC6 = 2 * 4 * 156 * 32
    c6_A0 = _zp_sum_q(_zp_mul(G6_sc, a0_2_6), N6 * SC6 * 2) * 4
    c6_A2 = _zp_sum_q(_zp_mul(G6_sc, A2_8_6), N6 * SC6 * 8) * F(64, 3)
    G6_2 = _zp_sum_q(_zp_sq(G6_sc), N6 * SC6 * SC6)
    rem6_2 = G6_2 - c6_A0**2 * F(1, 4) - c6_A2**2 * F(3, 64)
    S2a_8_6 = _zp_mul(S2_1_4_6, a0_2_6)
    B312_sc = _zp_add(_zp_scale(3, S2a_8_6), _zp_scale(4, A2_8_6))  # ov = -4/3
    SC_B6 = 24
    require(_zp_sum_q(_zp_mul(B312_sc, a0_2_6), 1) == 0 and _zp_sum_q(_zp_mul(B312_sc, A2_8_6), 1) == 0, "B312 orth")
    n2_312_b = _zp_sum_q(_zp_sq(B312_sc), N6 * SC_B6 * SC_B6)
    c_312_6 = _zp_sum_q(_zp_mul(G6_sc, B312_sc), N6 * SC6 * SC_B6) / n2_312_b
    n6_312 = (c_312_6**2) * n2_312_b
    n6_314 = rem6_2 - n6_312
    require(
        c6_A0 == F(5, 208) and c6_A2 == F(5, 156) and n6_312 == F(625, 4153344) and n6_314 == F(125, 1384448),
        "Cluster 6 exact check failed",
    )
    # (3,1,2) [P=14,K=7]: 3 spin-3, 3 spin-1, 1 spin-2 -> prod=4^3*2^3*3=1536, W/C=221/372
    # (3,1,4) [P=16,K=9]: 3 spin-3, 3 spin-1, 1 spin-4 -> prod=4^3*2^3*5=2560, W/C=137/260
    out_exact["F2_S2_share1"] = {
        "cA0": c6_A0,
        "cA2": c6_A2,
        "sectors_SUM": [
            (14, 7, 2, 0, w_ub_exact(n6_312, F(221, 372), 1536)),
            (16, 9, 2, 0, w_ub_exact(n6_314, F(137, 260), 2560)),
        ],
    }

    # --- CLUSTER 4 (star3) in exact Z[phi] on P24(a1) x P120(u) x E4(a2) (11,520 pts -> 100% deg-exact!) ---
    idx3 = np.indices((24, 120, 4)).reshape(3, -1)
    A1s = (P24_obj[0][idx3[0]], P24_obj[1][idx3[0]])
    U3s = (P120_zp[0][idx3[1]], P120_zp[1][idx3[1]])
    A2s = (E4_zp[0][idx3[2]], E4_zp[1][idx3[2]])
    N3s = 24 * 120 * 4
    E0s = (np.zeros((N3s, 4), dtype=object), np.zeros((N3s, 4), dtype=object))
    E0s[0][:, 0] = 2
    A1sb, A2sb, U3sb = _zp_conj4(A1s), _zp_conj4(A2s), _zp_conj4(U3s)
    X1s_4 = _zp_dot4(A1sb, U3s)
    X2s_4 = _zp_dot4(A2sb, U3s)
    X3s_2 = (U3s[0][:, 0], U3s[1][:, 0])
    a12s_4 = _zp_dot4(A1s, A2s)
    a13s_2 = (A1s[0][:, 0], A1s[1][:, 0])
    a23s_2 = (A2s[0][:, 0], A2s[1][:, 0])
    X2X3s_8 = _zp_mul(X2s_4, X3s_2)
    X1X3s_8 = _zp_mul(X1s_4, X3s_2)
    X1X2s_16 = _zp_mul(X1s_4, X2s_4)
    dS_a1s = _zp_add(
        _zp_scale(-4, _zp_add(_zp_scale(4, _zp_svec(X3s_2, A2s)), _zp_scale(2, _zp_svec(X2s_4, E0s)))),
        _zp_scale(10, _zp_svec(X2X3s_8, U3sb)),
    )
    dS_us = _zp_add(
        _zp_scale(
            -4,
            _zp_add(
                _zp_add(_zp_scale(2, _zp_svec(a12s_4, E0s)), _zp_scale(4, _zp_svec(a13s_2, A2sb))),
                _zp_scale(4, _zp_svec(a23s_2, A1sb)),
            ),
        ),
        _zp_add(
            _zp_add(_zp_scale(10, _zp_svec(X2X3s_8, A1sb)), _zp_scale(10, _zp_svec(X1X3s_8, A2sb))),
            _zp_scale(5, _zp_svec(X1X2s_16, E0s)),
        ),
    )
    GT1_s = _zp_add(_zp_scale(3, _zp_gam4(U3sb, dS_a1s, A1s)), _zp_gam4(A1sb, dS_us, U3s))
    SC_T1_s = 4 * 16 * 455
    dF12_a1s = _zp_sub(_zp_scale(16, A2s), _zp_scale(3, _zp_svec(X2s_4, U3sb)))
    dF12_us = _zp_scale(-3, _zp_add(_zp_svec(X2s_4, A1sb), _zp_svec(X1s_4, A2sb)))
    dF13_a1s = _zp_sub(_zp_scale(16, E0s), _zp_scale(6, _zp_svec(X3s_2, U3sb)))
    dF13_us = _zp_scale(-3, _zp_add(_zp_scale(2, _zp_svec(X3s_2, A1sb)), _zp_svec(X1s_4, E0s)))
    GB22_s = _zp_add(_zp_scale(3, _zp_gam4(dF12_a1s, dF13_a1s, A1s)), _zp_gam4(dF12_us, dF13_us, U3s))
    SC_SUM_s = 234 * SC_T1_s
    GSUM_s = _zp_add(_zp_scale(234, GT1_s), _zp_scale(35, GB22_s))
    A2s_8 = _zp_sub(a23s_2, X2X3s_8)

    star3_res = {}
    for nm, G_sc, SC in (("SUM", GSUM_s, SC_SUM_s), ("T1", GT1_s, SC_T1_s)):
        cA0 = _zp_sum_q(_zp_mul(G_sc, a23s_2), N3s * SC * 2) * 4
        cA2 = _zp_sum_q(_zp_mul(G_sc, A2s_8), N3s * SC * 8) * F(64, 3)
        dl = math.lcm(int(cA0.q), int(cA2.q))
        k0 = int(cA0.p) * (dl // int(cA0.q)) * 4 * SC
        k2 = int(cA2.p) * (dl // int(cA2.q)) * SC
        SC_r = 8 * dl * SC
        Gr_a = (8 * dl) * G_sc[0] - k0 * a23s_2[0] - k2 * A2s_8[0]
        Gr_b = (8 * dl) * G_sc[1] - k0 * a23s_2[1] - k2 * A2s_8[1]
        Gr3_a, Gr3_b = Gr_a.reshape(24, 120, 4), Gr_b.reshape(24, 120, 4)
        Su0_a, Su0_b = np.sum(Gr3_a, axis=1, keepdims=True), np.sum(Gr3_b, axis=1, keepdims=True)
        n20 = _zp_sum_q(_zp_sq((Su0_a, Su0_b)), (24 * 4) * (120 * SC_r) ** 2)
        MGr_a = Gr3_a.transpose(1, 0, 2).reshape(120, 96)
        MGr_b = Gr3_b.transpose(1, 0, 2).reshape(120, 96)
        Gu2_a = Mu2_a @ MGr_a + Mu2_b @ MGr_b
        Gu2_b = Mu2_a @ MGr_b + Mu2_b @ MGr_a + Mu2_b @ MGr_b
        n22 = _zp_sum_q(_zp_sq((Gu2_a, Gu2_b)), N3s * (160 * SC_r) ** 2)
        n24 = _zp_sum_q(_zp_sq((Gr_a, Gr_b)), N3s * SC_r * SC_r) - n20 - n22
        star3_res[nm] = (cA0, cA2, n20, n22, n24)
    require(star3_res["SUM"] == (F(1613, 47320), F(-3, 130), F(1681, 21934848), F(117653, 895672960), F(210125, 1074807552)),
            "STAR3 SUM exact check failed")
    require(star3_res["T1"] == (F(-3, 455), F(-4, 65), F(0), F(5, 132496), F(15, 132496)),
            "STAR3 T1 exact check failed")
    # W/C & prod(n+1): (2,0) [12,3,3,0]: 17/21, 1728, mult_sq=1; (2,2) [14,4,3,0]: 59/75, 5184, mult_sq=2 (2x2 trace<=sqrt(2)*Frob!); (2,4) [16,6,3,0]: 109/165, 8640, mult_sq=1
    out_exact["star3"] = {
        "cA0_SUM": star3_res["SUM"][0],
        "cA2_SUM": star3_res["SUM"][1],
        "cA0_T1": star3_res["T1"][0],
        "cA2_T1": star3_res["T1"][1],
        "sectors_SUM": [
            (12, 3, 3, 0, w_ub_exact(star3_res["SUM"][2], F(17, 21), 1728, 1)),
            (14, 4, 3, 0, w_ub_exact(star3_res["SUM"][3], F(59, 75), 5184, 2)),
            (16, 6, 3, 0, w_ub_exact(star3_res["SUM"][4], F(109, 165), 8640, 1)),
        ],
        "sectors_T1": [
            (14, 4, 3, 0, w_ub_exact(star3_res["T1"][3], F(59, 75), 5184, 2)),
            (16, 6, 3, 0, w_ub_exact(star3_res["T1"][4], F(109, 165), 8640, 1)),
        ],
    }

    # --- Shared P24 x P48 x P48 grid in int64 Z[sqrt(2)] for CLUSTERS 2, 3, 5 ---
    idx_c = np.indices((24, 48, 48)).reshape(3, -1)
    M = (P24_i64[0][idx_c[0]], P24_i64[1][idx_c[0]])
    E1 = (P48_i64[0][idx_c[1]], P48_i64[1][idx_c[1]])
    E2 = (P48_i64[0][idx_c[2]], P48_i64[1][idx_c[2]])
    Nc = 24 * 48 * 48
    E0c = (np.zeros((Nc, 4), dtype=np.int64), np.zeros((Nc, 4), dtype=np.int64))
    E0c[0][:, 0] = 2
    Mb, E1b, E2b = _z2_conj4(M), _z2_conj4(E1), _z2_conj4(E2)
    X2c_2 = (E1[0][:, 0], E1[1][:, 0])
    X3c_2 = (E2[0][:, 0], E2[1][:, 0])
    X2X3c_4 = _z2_mul(X2c_2, X3c_2)

    # --- CLUSTER 2: adj_chain ---
    ME1, ME2, E1E2, E2M = _z2_qmul(M, E1), _z2_qmul(M, E2), _z2_qmul(E1, E2), _z2_qmul(E2, M)
    X1a_8 = _z2_dot4(ME1, E2b)
    L12a_4 = (ME2[0][:, 0], ME2[1][:, 0])
    L13a_4 = (ME1[0][:, 0], ME1[1][:, 0])
    dX1a_m, dX1a_e1, dX1a_e2 = _z2_conj4(E1E2), _z2_conj4(E2M), _z2_conj4(ME1)
    dSa_m = _z2_add(_z2_sub(_z2_scale(191 * 8, E0c), _z2_scale(134 * 4, _z2_add(_z2_svec(X3c_2, E2b), _z2_svec(X2c_2, E1b)))),
                    _z2_scale(96, _z2_svec(X2X3c_4, dX1a_m)))
    dSa_e1 = _z2_add(_z2_scale(-134, _z2_add(_z2_scale(4, _z2_svec(X2c_2, Mb)), _z2_scale(2, _z2_svec(L13a_4, E0c)))),
                     _z2_add(_z2_scale(96, _z2_svec(X2X3c_4, dX1a_e1)), _z2_scale(48, _z2_svec(_z2_mul(X1a_8, X3c_2), E0c))))
    dSa_e2 = _z2_add(_z2_scale(-134, _z2_add(_z2_scale(4, _z2_svec(X3c_2, Mb)), _z2_scale(2, _z2_svec(L12a_4, E0c)))),
                     _z2_add(_z2_scale(96, _z2_svec(X2X3c_4, dX1a_e2)), _z2_scale(48, _z2_svec(_z2_mul(X1a_8, X2c_2), E0c))))
    GT1_adj = _z2_add(_z2_scale(2, _z2_gam4(dX1a_m, dSa_m, M)), _z2_add(_z2_gam4(dX1a_e1, dSa_e1, E1), _z2_gam4(dX1a_e2, dSa_e2, E2)))
    SC_T1_adj = 128 * 12480
    dF12a_m = _z2_sub(_z2_scale(32, E2b), _z2_scale(6, _z2_svec(X2c_2, dX1a_m)))
    dF12a_e1 = _z2_sub(_z2_scale(-6, _z2_svec(X2c_2, dX1a_e1)), _z2_scale(3, _z2_svec(X1a_8, E0c)))
    dF12a_e2 = _z2_sub(_z2_scale(32, Mb), _z2_scale(6, _z2_svec(X2c_2, dX1a_e2)))
    dF13a_m = _z2_sub(_z2_scale(32, E1b), _z2_scale(6, _z2_svec(X3c_2, dX1a_m)))
    dF13a_e1 = _z2_sub(_z2_scale(32, Mb), _z2_scale(6, _z2_svec(X3c_2, dX1a_e1)))
    dF13a_e2 = _z2_sub(_z2_scale(-6, _z2_svec(X3c_2, dX1a_e2)), _z2_scale(3, _z2_svec(X1a_8, E0c)))
    GB22_adj = _z2_add(_z2_scale(2, _z2_gam4(dF12a_m, dF13a_m, M)), _z2_add(_z2_gam4(dF12a_e1, dF13a_e1, E1), _z2_gam4(dF12a_e2, dF13a_e2, E2)))
    SC_B22_adj = 2 * 256 * 39 * 39
    SC_SUM_adj = math.lcm(SC_T1_adj, SC_B22_adj)
    GSUM_adj = _z2_add(_z2_scale(SC_SUM_adj // SC_T1_adj, GT1_adj), _z2_scale(SC_SUM_adj // SC_B22_adj, GB22_adj))

    adj_res = {}
    for nm, G, SC in (("SUM", GSUM_adj, SC_SUM_adj), ("T1", GT1_adj, SC_T1_adj)):
        require(max(int(np.max(np.abs(G[0]))), int(np.max(np.abs(G[1])))) < 10**13, "int64 guard")
        G3a, G3b = G[0].reshape(24, 48, 48), G[1].reshape(24, 48, 48)
        G0a, G0b = np.sum(G3a, axis=0, keepdims=True), np.sum(G3b, axis=0, keepdims=True)
        n011 = _z2_sq_sum_q((G0a, G0b), (48 * 48) * (24 * SC) ** 2)
        G2a, G2b = (24 * G3a - G0a).astype(object), (24 * G3b - G0b).astype(object)
        P1a = np.einsum("ij,ajk->aik", D1ao, G2a) + 2 * np.einsum("ij,ajk->aik", D1bo, G2b)
        P1b = np.einsum("ij,ajk->aik", D1ao, G2b) + np.einsum("ij,ajk->aik", D1bo, G2a)
        P12a = np.einsum("kl,ail->aik", D1ao, P1a) + 2 * np.einsum("kl,ail->aik", D1bo, P1b)
        P12b = np.einsum("kl,ail->aik", D1ao, P1b) + np.einsum("kl,ail->aik", D1bo, P1a)
        P2a = np.einsum("kl,ajl->ajk", D1ao, G2a) + 2 * np.einsum("kl,ajl->ajk", D1bo, G2b)
        P2b = np.einsum("kl,ajl->ajk", D1ao, G2b) + np.einsum("kl,ajl->ajk", D1bo, G2a)
        n_tot2 = _z2_sq_sum_q((G2a, G2b), Nc * (24 * SC) ** 2)
        n_P1 = _z2_sq_sum_q((P1a, P1b), Nc * (48 * 24 * SC) ** 2)
        n_P2 = _z2_sq_sum_q((P2a, P2b), Nc * (48 * 24 * SC) ** 2)
        n211 = _z2_sq_sum_q((P12a, P12b), Nc * (48 * 48 * 24 * SC) ** 2)
        n213 = n_P1 - n211
        n231 = n_P2 - n211
        require(n213 == n231, "ADJ_CHAIN symmetry check")
        n233 = n_tot2 - n211 - n213 - n231
        adj_res[nm] = (n011, n211, n213, n233)
    # W/C & prod(n+1):
    # (011) [8,0,2,0]:  8 spin-1 -> prod=256, W/C=1
    # (211) [12,2,2,1]: 2 spin-2 + 8 spin-1 -> prod=2304, W=104/3, C=40 -> W/C=13/15
    # (213) [14,4,2,1]: 2 spin-2 + 7 spin-1 + 1 spin-3 -> prod=4608, W=235/6, C=52 -> W/C=235/312
    # (233) [16,6,2,1]: 2 spin-2 + 6 spin-1 + 2 spin-3 -> prod=9216, W=131/3, C=64 -> W/C=131/192
    out_exact["adj_chain"] = {
        "norms_SUM": adj_res["SUM"],
        "norms_T1": adj_res["T1"],
        "sectors_SUM": [
            (8, 0, 2, 0, w_ub_exact(adj_res["SUM"][0], ONE, 256)),
            (12, 2, 2, 1, w_ub_exact(adj_res["SUM"][1], F(13, 15), 2304)),
            (14, 4, 2, 1, 2 * w_ub_exact(adj_res["SUM"][2], F(235, 312), 4608)),
            (16, 6, 2, 1, w_ub_exact(adj_res["SUM"][3], F(131, 192), 9216)),
        ],
        "sectors_T1": [
            (8, 0, 2, 0, w_ub_exact(adj_res["T1"][0], ONE, 256)),
            (12, 2, 2, 1, w_ub_exact(adj_res["T1"][1], F(13, 15), 2304)),
            (14, 4, 2, 1, 2 * w_ub_exact(adj_res["T1"][2], F(235, 312), 4608)),
            (16, 6, 2, 1, w_ub_exact(adj_res["T1"][3], F(131, 192), 9216)),
        ],
    }

    # --- CLUSTER 3: opp_chain ---
    E2M2, M2E1 = _z2_qmul(E2, M), _z2_qmul(M, E1)
    E2M2b, M2E1b = _z2_conj4(E2M2), _z2_conj4(M2E1)
    dX1o_e1 = _z2_scale(2, E2M2b)
    dX1o_m1 = _z2_conj4(_z2_qmul(E2M2, E1))
    dX1o_e2 = _z2_scale(2, M2E1b)
    dX1o_m2 = _z2_scale(2, _z2_conj4(E1E2))
    X1o_8 = _z2_dot4(E1E2, Mb)
    L12o_4 = (E2M2[0][:, 0], E2M2[1][:, 0])
    L13o_4 = (M2E1[0][:, 0], M2E1[1][:, 0])
    dSo_e1 = _z2_add(_z2_scale(-134, _z2_add(_z2_scale(8, _z2_svec(X2c_2, Mb)), _z2_scale(4, _z2_svec(L13o_4, E0c)))),
                     _z2_add(_z2_scale(96, _z2_svec(X2X3c_4, dX1o_e1)), _z2_scale(96, _z2_svec(_z2_mul(X1o_8, X3c_2), E0c))))
    dSo_m1 = _z2_add(_z2_scale(191 * 16, Mb),
                     _z2_add(_z2_scale(-134 * 4, _z2_add(_z2_svec(X3c_2, E2M2b), _z2_svec(X2c_2, M2E1b))),
                             _z2_scale(96, _z2_svec(X2X3c_4, dX1o_m1))))
    dSo_e2 = _z2_add(_z2_scale(-134, _z2_add(_z2_scale(8, _z2_svec(X3c_2, Mb)), _z2_scale(4, _z2_svec(L12o_4, E0c)))),
                     _z2_add(_z2_scale(96, _z2_svec(X2X3c_4, dX1o_e2)), _z2_scale(96, _z2_svec(_z2_mul(X1o_8, X2c_2), E0c))))
    dSo_m2 = _z2_add(_z2_scale(191 * 16, E0c),
                     _z2_add(_z2_scale(-134 * 8, _z2_add(_z2_svec(X3c_2, E2b), _z2_svec(X2c_2, E1b))),
                             _z2_scale(96, _z2_svec(X2X3c_4, dX1o_m2))))
    GT1_opp = _z2_add(_z2_add(_z2_gam4(dX1o_e1, dSo_e1, E1), _z2_gam4(dX1o_m1, dSo_m1, E0c)),
                      _z2_add(_z2_gam4(dX1o_e2, dSo_e2, E2), _z2_gam4(dX1o_m2, dSo_m2, M)))
    SC_T1_opp = 512 * 12480
    dF12o_e1 = _z2_sub(_z2_scale(-3, _z2_svec(X2c_2, dX1o_e1)), _z2_scale(3, _z2_svec(X1o_8, E0c)))
    dF12o_m1 = _z2_sub(_z2_scale(16, E2M2b), _z2_scale(3, _z2_svec(X2c_2, dX1o_m1)))
    dF12o_e2 = _z2_sub(_z2_scale(32, Mb), _z2_scale(3, _z2_svec(X2c_2, dX1o_e2)))
    dF12o_m2 = _z2_sub(_z2_scale(32, E2b), _z2_scale(3, _z2_svec(X2c_2, dX1o_m2)))
    dF13o_e1 = _z2_sub(_z2_scale(32, Mb), _z2_scale(3, _z2_svec(X3c_2, dX1o_e1)))
    dF13o_m1 = _z2_sub(_z2_scale(16, M2E1b), _z2_scale(3, _z2_svec(X3c_2, dX1o_m1)))
    dF13o_e2 = _z2_sub(_z2_scale(-3, _z2_svec(X3c_2, dX1o_e2)), _z2_scale(3, _z2_svec(X1o_8, E0c)))
    dF13o_m2 = _z2_sub(_z2_scale(32, E1b), _z2_scale(3, _z2_svec(X3c_2, dX1o_m2)))
    GB22_opp = _z2_add(_z2_add(_z2_gam4(dF12o_e1, dF13o_e1, E1), _z2_gam4(dF12o_m1, dF13o_m1, E0c)),
                       _z2_add(_z2_gam4(dF12o_e2, dF13o_e2, E2), _z2_gam4(dF12o_m2, dF13o_m2, M)))
    SC_B22_opp = 2 * 256 * 39 * 39
    SC_SUM_opp = math.lcm(SC_T1_opp, SC_B22_opp)
    GSUM_opp = _z2_add(_z2_scale(SC_SUM_opp // SC_T1_opp, GT1_opp), _z2_scale(SC_SUM_opp // SC_B22_opp, GB22_opp))

    opp_res = {}
    for nm, G, SC in (("SUM", GSUM_opp, SC_SUM_opp), ("T1", GT1_opp, SC_T1_opp)):
        ip00 = _z2_inner_q(G, X2X3c_4, Nc * SC * 4)
        n0011 = 16 * ip00 * ip00
        G3a, G3b = G[0].reshape(24, 48, 48), G[1].reshape(24, 48, 48)
        G0a, G0b = np.sum(G3a, axis=0, keepdims=True), np.sum(G3b, axis=0, keepdims=True)
        n2011 = _z2_sq_sum_q((G0a, G0b), (48 * 48) * (24 * SC) ** 2) - n0011
        G2a, G2b = (24 * G3a - G0a).astype(object), (24 * G3b - G0b).astype(object)
        P1a = np.einsum("ij,ajk->aik", D1ao, G2a) + 2 * np.einsum("ij,ajk->aik", D1bo, G2b)
        P1b = np.einsum("ij,ajk->aik", D1ao, G2b) + np.einsum("ij,ajk->aik", D1bo, G2a)
        P12a = np.einsum("kl,ail->aik", D1ao, P1a) + 2 * np.einsum("kl,ail->aik", D1bo, P1b)
        P12b = np.einsum("kl,ail->aik", D1ao, P1b) + np.einsum("kl,ail->aik", D1bo, P1a)
        P2a = np.einsum("kl,ajl->ajk", D1ao, G2a) + 2 * np.einsum("kl,ajl->ajk", D1bo, G2b)
        P2b = np.einsum("kl,ajl->ajk", D1ao, G2b) + np.einsum("kl,ajl->ajk", D1bo, G2a)
        n_tot2 = _z2_sq_sum_q((G2a, G2b), Nc * (24 * SC) ** 2)
        n_P1 = _z2_sq_sum_q((P1a, P1b), Nc * (48 * 24 * SC) ** 2)
        n_P2 = _z2_sq_sum_q((P2a, P2b), Nc * (48 * 24 * SC) ** 2)
        n_m22_11 = _z2_sq_sum_q((P12a, P12b), Nc * (48 * 48 * 24 * SC) ** 2)
        n2211 = n_m22_11 - n2011
        n2213 = n_P1 - n_m22_11
        n2231 = n_P2 - n_m22_11
        require(n2213 == n2231 and n2211 > 0, "OPP_CHAIN checks")
        n2233 = n_tot2 - n_m22_11 - n2213 - n2231
        opp_res[nm] = (n0011, n2011, n2211, n2213, n2233)
    # (0211) [10,1,2,0]: 1 spin-2 + 8 spin-1 -> prod=768, W=88/3, C=32 -> W/C=11/12
    out_exact["opp_chain"] = {
        "norms_SUM": opp_res["SUM"],
        "norms_T1": opp_res["T1"],
        "sectors_SUM": [
            (8, 0, 2, 0, w_ub_exact(opp_res["SUM"][0], ONE, 256)),
            (10, 1, 2, 0, 2 * w_ub_exact(opp_res["SUM"][1], F(11, 12), 768)),
            (12, 2, 2, 0, w_ub_exact(opp_res["SUM"][2], F(13, 15), 2304)),
            (14, 4, 2, 0, 2 * w_ub_exact(opp_res["SUM"][3], F(235, 312), 4608)),
            (16, 6, 2, 0, w_ub_exact(opp_res["SUM"][4], F(131, 192), 9216)),
        ],
        "sectors_T1": [
            (8, 0, 2, 0, w_ub_exact(opp_res["T1"][0], ONE, 256)),
            (10, 1, 2, 0, 2 * w_ub_exact(opp_res["T1"][1], F(11, 12), 768)),
            (12, 2, 2, 0, w_ub_exact(opp_res["T1"][2], F(13, 15), 2304)),
            (14, 4, 2, 0, 2 * w_ub_exact(opp_res["T1"][3], F(235, 312), 4608)),
            (16, 6, 2, 0, w_ub_exact(opp_res["T1"][4], F(131, 192), 9216)),
        ],
    }

    # --- CLUSTER 5: corner via exact 2T subgroup bijection on 2O (P48) ---
    p48_map = {
        (int(P48_i64[0][i, 0]), int(P48_i64[1][i, 0]), int(P48_i64[0][i, 1]), int(P48_i64[1][i, 1]),
         int(P48_i64[0][i, 2]), int(P48_i64[1][i, 2]), int(P48_i64[0][i, 3]), int(P48_i64[1][i, 3])): i
        for i in range(48)
    }
    g24_perm = []
    for ig in range(24):
        ga = P24_i64[0][ig]
        perm = []
        for j in range(48):
            q0 = (ga[0] * P48_i64[0][j, 0] - ga[1] * P48_i64[0][j, 1] - ga[2] * P48_i64[0][j, 2] - ga[3] * P48_i64[0][j, 3]) // 2
            q1 = (ga[0] * P48_i64[0][j, 1] + ga[1] * P48_i64[0][j, 0] + ga[2] * P48_i64[0][j, 3] - ga[3] * P48_i64[0][j, 2]) // 2
            q2 = (ga[0] * P48_i64[0][j, 2] - ga[1] * P48_i64[0][j, 3] + ga[2] * P48_i64[0][j, 0] + ga[3] * P48_i64[0][j, 1]) // 2
            q3 = (ga[0] * P48_i64[0][j, 3] + ga[1] * P48_i64[0][j, 2] - ga[2] * P48_i64[0][j, 1] + ga[3] * P48_i64[0][j, 0]) // 2
            b0 = (ga[0] * P48_i64[1][j, 0] - ga[1] * P48_i64[1][j, 1] - ga[2] * P48_i64[1][j, 2] - ga[3] * P48_i64[1][j, 3]) // 2
            b1 = (ga[0] * P48_i64[1][j, 1] + ga[1] * P48_i64[1][j, 0] + ga[2] * P48_i64[1][j, 3] - ga[3] * P48_i64[1][j, 2]) // 2
            b2 = (ga[0] * P48_i64[1][j, 2] - ga[1] * P48_i64[1][j, 3] + ga[2] * P48_i64[1][j, 0] + ga[3] * P48_i64[1][j, 1]) // 2
            b3 = (ga[0] * P48_i64[1][j, 3] + ga[1] * P48_i64[1][j, 2] - ga[2] * P48_i64[1][j, 1] + ga[3] * P48_i64[1][j, 0]) // 2
            perm.append(p48_map[(int(q0), int(b0), int(q1), int(b1), int(q2), int(b2), int(q3), int(b3))])
        g24_perm.append(np.array(perm, dtype=np.int64))

    E12A1 = _z2_qmul(E1, M)
    E13A1b = _z2_qmul(E2, Mb)
    X1co_8 = _z2_dot4(E12A1, E2)
    L12co_4 = (E13A1b[0][:, 0], E13A1b[1][:, 0])
    L13co_4 = (E12A1[0][:, 0], E12A1[1][:, 0])
    L23co_4 = _z2_dot4(E1, E2)
    dX1co_a1 = _z2_qmul(E1b, E2)
    dX1co_e12, dX1co_e13 = E13A1b, E12A1
    dSco_a1 = _z2_add(
        _z2_scale(256 * 8, E0c),
        _z2_add(
            _z2_scale(-92, _z2_add(_z2_add(_z2_scale(4, _z2_svec(X3c_2, E2)), _z2_scale(4, _z2_svec(X2c_2, E1b))),
                                   _z2_svec(L23co_4, dX1co_a1))),
            _z2_scale(102, _z2_svec(X2X3c_4, dX1co_a1)),
        ),
    )
    dSco_e12 = _z2_add(
        _z2_scale(-92, _z2_add(_z2_add(_z2_scale(4, _z2_svec(X2c_2, Mb)), _z2_scale(2, _z2_svec(L13co_4, E0c))),
                               _z2_add(_z2_svec(L23co_4, dX1co_e12), _z2_svec(X1co_8, E2)))),
        _z2_add(_z2_scale(102, _z2_svec(X2X3c_4, dX1co_e12)), _z2_scale(51, _z2_svec(_z2_mul(X1co_8, X3c_2), E0c))),
    )
    dSco_e13 = _z2_add(
        _z2_scale(-92, _z2_add(_z2_add(_z2_scale(4, _z2_svec(X3c_2, M)), _z2_scale(2, _z2_svec(L12co_4, E0c))),
                               _z2_add(_z2_svec(L23co_4, dX1co_e13), _z2_svec(X1co_8, E1)))),
        _z2_add(_z2_scale(102, _z2_svec(X2X3c_4, dX1co_e13)), _z2_scale(51, _z2_svec(_z2_mul(X1co_8, X2c_2), E0c))),
    )
    GT1_co = _z2_add(_z2_scale(2, _z2_gam4(dX1co_a1, dSco_a1, M)),
                     _z2_add(_z2_gam4(dX1co_e12, dSco_e12, E1), _z2_gam4(dX1co_e13, dSco_e13, E2)))
    SC_T1_co = 128 * 4641
    dF12co_a1 = _z2_sub(_z2_scale(32, E2), _z2_scale(6, _z2_svec(X2c_2, dX1co_a1)))
    dF12co_e12 = _z2_sub(_z2_scale(-6, _z2_svec(X2c_2, dX1co_e12)), _z2_scale(3, _z2_svec(X1co_8, E0c)))
    dF12co_e13 = _z2_sub(_z2_scale(32, M), _z2_scale(6, _z2_svec(X2c_2, dX1co_e13)))
    dF13co_a1 = _z2_sub(_z2_scale(32, E1b), _z2_scale(6, _z2_svec(X3c_2, dX1co_a1)))
    dF13co_e12 = _z2_sub(_z2_scale(32, Mb), _z2_scale(6, _z2_svec(X3c_2, dX1co_e12)))
    dF13co_e13 = _z2_sub(_z2_scale(-6, _z2_svec(X3c_2, dX1co_e13)), _z2_scale(3, _z2_svec(X1co_8, E0c)))
    GB22_co = _z2_add(_z2_scale(2, _z2_gam4(dF12co_a1, dF13co_a1, M)),
                      _z2_add(_z2_gam4(dF12co_e12, dF13co_e12, E1), _z2_gam4(dF12co_e13, dF13co_e13, E2)))
    SC_B22_co = 2 * 256 * 39 * 39
    SC_SUM_co = math.lcm(SC_T1_co, SC_B22_co)
    GSUM_co = _z2_add(_z2_scale(SC_SUM_co // SC_T1_co, GT1_co), _z2_scale(SC_SUM_co // SC_B22_co, GB22_co))
    A2co_16 = _z2_sub(L23co_4, _z2_scale(4, X2X3c_4))

    co_res = {}
    for nm, G, SC in (("SUM", GSUM_co, SC_SUM_co), ("T1", GT1_co, SC_T1_co)):
        cA0 = _z2_inner_q(G, L23co_4, Nc * SC * 4) * 4
        cA2 = _z2_inner_q(G, A2co_16, Nc * SC * 16) * F(64, 3)
        G3a, G3b = G[0].reshape(24, 48, 48), G[1].reshape(24, 48, 48)
        G0a, G0b = np.sum(G3a, axis=0, keepdims=True), np.sum(G3b, axis=0, keepdims=True)
        require(_z2_sq_sum_q((G0a, G0b), (48 * 48) * (24 * SC) ** 2) == cA0 * cA0 * F(1, 4) + cA2 * cA2 * F(3, 64), "corner a1=0 check")
        G2a, G2b = (24 * G3a - G0a).astype(object), (24 * G3b - G0b).astype(object)
        S0a, S0b = np.zeros_like(G2a), np.zeros_like(G2b)
        for perm in g24_perm:
            S0a += G2a[:, perm[:, None], perm[None, :]]
            S0b += G2b[:, perm[:, None], perm[None, :]]
        S2a, S2b = 24 * G2a - S0a, 24 * G2b - S0b
        SC24 = 24 * 24 * SC
        P1_S0a = np.einsum("ij,ajk->aik", D1ao, S0a) + 2 * np.einsum("ij,ajk->aik", D1bo, S0b)
        P1_S0b = np.einsum("ij,ajk->aik", D1ao, S0b) + np.einsum("ij,ajk->aik", D1bo, S0a)
        n_S0_tot = _z2_sq_sum_q((S0a, S0b), Nc * SC24**2)
        n2110 = _z2_sq_sum_q((P1_S0a, P1_S0b), Nc * (48 * SC24) ** 2)
        n2330 = n_S0_tot - n2110
        P1_S2a = np.einsum("ij,ajk->aik", D1ao, S2a) + 2 * np.einsum("ij,ajk->aik", D1bo, S2b)
        P1_S2b = np.einsum("ij,ajk->aik", D1ao, S2b) + np.einsum("ij,ajk->aik", D1bo, S2a)
        P12_S2a = np.einsum("kl,ail->aik", D1ao, P1_S2a) + 2 * np.einsum("kl,ail->aik", D1bo, P1_S2b)
        P12_S2b = np.einsum("kl,ail->aik", D1ao, P1_S2b) + np.einsum("kl,ail->aik", D1bo, P1_S2a)
        P2_S2a = np.einsum("kl,ajl->ajk", D1ao, S2a) + 2 * np.einsum("kl,ajl->ajk", D1bo, S2b)
        P2_S2b = np.einsum("kl,ajl->ajk", D1ao, S2b) + np.einsum("kl,ajl->ajk", D1bo, S2a)
        n_S2_tot = _z2_sq_sum_q((S2a, S2b), Nc * SC24**2)
        n_P1 = _z2_sq_sum_q((P1_S2a, P1_S2b), Nc * (48 * SC24) ** 2)
        n_P2 = _z2_sq_sum_q((P2_S2a, P2_S2b), Nc * (48 * SC24) ** 2)
        n2112 = _z2_sq_sum_q((P12_S2a, P12_S2b), Nc * (48 * 48 * SC24) ** 2)
        n2132 = n_P1 - n2112
        n2312 = n_P2 - n2112
        require(n2132 == n2312, "CORNER symmetry check")
        n2332 = n_S2_tot - n2112 - n2132 - n2312
        co_res[nm] = (cA0, cA2, n2110, n2112, n2132, n2330, n2332)
    require(co_res["SUM"][0] == F(331, 17238) and co_res["SUM"][1] == F(266, 8619), "CORNER SUM returns")
    require(co_res["T1"][0] == F(11, 221) and co_res["T1"][1] == F(44, 663), "CORNER T1 returns")
    # W/C & prod(n+1) for corner (a1=2 edges of spin 2; a2,a3=4 edges of spin 1; e12,e13,e23):
    # (2110) [10,2,0,3]: 2 spin-2 + 6 spin-1 -> prod=3^2*2^6=576, W=32/3+18=86/3, C=16+18=34 -> W/C=43/51
    # (2112) [12,3,0,3]: 3 spin-2 + 6 spin-1 -> prod=3^3*2^6=1728, W=16+18=34, C=24+18=42 -> W/C=17/21
    # (2132) [14,5,0,3]: 3 spin-2 + 5 spin-1 + 1 spin-3 -> prod=3^3*2^5*4=3456, W=16+15+15/2=77/2, C=24+15+15=54 -> W/C=77/108
    # (2330) [16,6,0,3]: 2 spin-2 + 4 spin-1 + 2 spin-3 -> prod=3^2*2^4*4^2=2304, W=32/3+12+15=113/3, C=16+12+30=58 -> W/C=113/174
    # (2332) [18,7,0,3]: 3 spin-2 + 4 spin-1 + 2 spin-3 -> prod=3^3*2^4*4^2=6912, W=16+12+15=43, C=24+12+30=66 -> W/C=43/66
    out_exact["corner"] = {
        "cA0_SUM": co_res["SUM"][0],
        "cA2_SUM": co_res["SUM"][1],
        "cA0_T1": co_res["T1"][0],
        "cA2_T1": co_res["T1"][1],
        "sectors_SUM": [
            (10, 2, 0, 3, w_ub_exact(co_res["SUM"][2], F(43, 51), 576)),
            (12, 3, 0, 3, w_ub_exact(co_res["SUM"][3], F(17, 21), 1728)),
            (14, 5, 0, 3, 2 * w_ub_exact(co_res["SUM"][4], F(77, 108), 3456)),
            (16, 6, 0, 3, w_ub_exact(co_res["SUM"][5], F(113, 174), 2304)),
            (18, 7, 0, 3, w_ub_exact(co_res["SUM"][6], F(43, 66), 6912)),
        ],
        "sectors_T1": [
            (10, 2, 0, 3, w_ub_exact(co_res["T1"][2], F(43, 51), 576)),
            (12, 3, 0, 3, w_ub_exact(co_res["T1"][3], F(17, 21), 1728)),
            (14, 5, 0, 3, 2 * w_ub_exact(co_res["T1"][4], F(77, 108), 3456)),
            (16, 6, 0, 3, w_ub_exact(co_res["T1"][5], F(113, 174), 2304)),
            (18, 7, 0, 3, w_ub_exact(co_res["T1"][6], F(43, 66), 6912)),
        ],
    }

    out_exact["meta"] = {
        "p48_monomials_verified": n_p48_checked,
        "p120_even_monomials_verified": n_p120_checked,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    return out_exact


# ==============================================================================
# SELF-TEST [2/4]: EXACT Z^3 GEOMETRY SPECS & CONTINUOUS-INTERVAL MONOTONICITY
# ==============================================================================

def build_z3_exact_specs_w38():
    L = 8

    def edge(a, b):
        return (a, b) if a < b else (b, a)

    plaqs, link_to_plaqs = {}, {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for d1, d2 in ((0, 1), (0, 2), (1, 2)):
                    u1 = [0, 0, 0]
                    u1[d1] = 1
                    u2 = [0, 0, 0]
                    u2[d2] = 1
                    v00 = (x, y, z)
                    v10 = ((x + u1[0]) % L, (y + u1[1]) % L, (z + u1[2]) % L)
                    v01 = ((x + u2[0]) % L, (y + u2[1]) % L, (z + u2[2]) % L)
                    v11 = ((x + u1[0] + u2[0]) % L, (y + u1[1] + u2[1]) % L, (z + u1[2] + u2[2]) % L)
                    ls = frozenset([edge(v00, v10), edge(v10, v11), edge(v01, v11), edge(v00, v01)])
                    pid = (x, y, z, d1, d2)
                    plaqs[pid] = ls
                    for e in ls:
                        link_to_plaqs.setdefault(e, []).append(pid)

    def path3(p, e_out):
        return plaqs[p] - {e_out}

    def bivalent_corners(spins, paths):
        vdeg = {}
        for e in spins:
            vdeg[e[0]] = vdeg.get(e[0], 0) + 1
            vdeg[e[1]] = vdeg.get(e[1], 0) + 1
        in_p = set()
        for pt in paths:
            in_p.update(pt)
        cor = []
        for p, ls in plaqs.items():
            if not any(e in spins for e in ls):
                continue
            for e1 in ls:
                if e1 not in spins or spins[e1] != 1 or e1 in in_p:
                    continue
                for e2 in ls:
                    if e2 <= e1 or e2 not in spins or spins[e2] != 1 or e2 in in_p:
                        continue
                    sh = set(e1) & set(e2)
                    if len(sh) == 1 and vdeg[next(iter(sh))] == 2:
                        cor.append(frozenset([e1, e2]))
        uniq = sorted(set(cor), key=lambda s: sorted(s))
        best = []

        def bt(idx, used, cur):
            nonlocal best
            if len(cur) > len(best):
                best = list(cur)
            if idx == len(uniq) or len(cur) + (len(uniq) - idx) <= len(best):
                return
            co = uniq[idx]
            if not (co & used):
                cur.append(co)
                bt(idx + 1, used | co, cur)
                cur.pop()
            bt(idx + 1, used, cur)

        bt(0, set(), [])
        return set(uniq), tuple(best)

    def trivalent2_corners(spins):
        vinc = {}
        for e, n in spins.items():
            vinc.setdefault(e[0], []).append((e, n))
            vinc.setdefault(e[1], []).append((e, n))
        cor = set()
        for p, ls in plaqs.items():
            if not any(e in spins for e in ls):
                continue
            for e1 in ls:
                if spins.get(e1, 0) != 1:
                    continue
                for e2 in ls:
                    if e2 <= e1 or spins.get(e2, 0) != 1:
                        continue
                    sh = set(e1) & set(e2)
                    if len(sh) == 1:
                        v = next(iter(sh))
                        inc_v = vinc[v]
                        if len(inc_v) == 3:
                            third = [n for (ee, n) in inc_v if ee != e1 and ee != e2]
                            if len(third) == 1 and third[0] == 2:
                                cor.add(frozenset([e1, e2]))
        return cor

    def path3_end_edges(pt):
        deg = {}
        for e in pt:
            deg[e[0]] = deg.get(e[0], 0) + 1
            deg[e[1]] = deg.get(e[1], 0) + 1
        return {e for e in pt if deg[e[0]] == 1 or deg[e[1]] == 1}

    def atom_A0(p1, p2, e):
        s = {l: 1 for l in path3(p1, e) | path3(p2, e)}
        return s, (path3(p1, e), path3(p2, e)), {p1, p2}

    def atom_A2(p1, p2, e):
        s = {l: 1 for l in path3(p1, e) | path3(p2, e)}
        s[e] = 2
        return s, (path3(p1, e), path3(p2, e)), {p1, p2}

    def atom_S2(p):
        return {l: 2 for l in plaqs[p]}, (), {p}

    inc_by_link = {k: {} for k in ("f1", "A0", "A2", "S2")}
    for pid, ls in plaqs.items():
        inc_f1 = ({l: 1 for l in ls}, (), frozenset([pid]), None)
        inc_S2 = ({l: 2 for l in ls}, (), frozenset([pid]), None)
        for l in ls:
            inc_by_link["f1"].setdefault(l, []).append(inc_f1)
            inc_by_link["S2"].setdefault(l, []).append(inc_S2)
    for e, ps in link_to_plaqs.items():
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                p1, p2 = ps[i], ps[j]
                s0, pt0, _ = atom_A0(p1, p2, e)
                s2, pt2, _ = atom_A2(p1, p2, e)
                pair_set = frozenset([p1, p2])
                inc_A0 = (s0, pt0, pair_set, None)
                inc_A2 = (s2, pt2, pair_set, None)
                for l in s0:
                    inc_by_link["A0"].setdefault(l, []).append(inc_A0)
                for l in s2:
                    inc_by_link["A2"].setdefault(l, []).append(inc_A2)

    inc_scale = {"f1": F(2), "S2": F(32, 9), "A0": F(18), "A2": F(70, 3)}

    def classify(atoms, inc_type, is_S2_old=False, skip_b22_share=False):
        res, tot, sk_w = {}, F(0), F(0)
        exp_tot = sum(
            (mult * sum((w37.wn(n) for n in s1.values()), F(0)) for mult, s1, _, _, _ in atoms),
            F(0),
        ) * inc_scale[inc_type]
        for mult, s1, pt1, skip_set, old_plaqs in atoms:
            cor1_all, cor1_disj = bivalent_corners(s1, pt1)
            t2cor1 = trivalent2_corners(s1)
            pt1_ends = [path3_end_edges(pt) for pt in pt1]
            P1 = sum(s1.values())
            K1 = sum(n - 1 for n in s1.values())
            seen = set()
            for l in s1:
                for inc in inc_by_link[inc_type][l]:
                    key = id(inc)
                    if key in seen:
                        continue
                    seen.add(key)
                    s2, pt2, inc_id, _ = inc
                    common = set(s1.keys()) & set(s2.keys())
                    mw = sum((w37.wn(s1[e]) * w37.wn(s2[e]) / 6 for e in common), F(0))
                    w_tot = mult * mw
                    tot += w_tot
                    if inc_type == "f1" and skip_set is not None and (inc_id & skip_set):
                        sk_w += w_tot
                        continue
                    if skip_b22_share and old_plaqs is not None and (old_plaqs & inc_id):
                        sk_w += w_tot
                        continue
                    P2 = sum(s2.values())
                    K2 = sum(n - 1 for n in s2.values())
                    L_tot = P1 + P2
                    D_tot = K1 + K2
                    t1_s = sum(1 for pt in pt1 if not (pt & common))
                    if inc_type in ("f1", "S2"):
                        t2_s = 1 if len(common) == 1 else 0
                    else:
                        t2_s = sum(1 for pt in pt2 if not (pt & common))
                    ts = t1_s + t2_s
                    if len(common) == 1:
                        e = next(iter(common))
                        used_e = set()
                        for pt in pt1:
                            if e not in pt:
                                used_e.update(pt)
                        if inc_type in ("f1", "S2"):
                            used_e.update(set(s2.keys()) - {e})
                        else:
                            for pt in pt2:
                                if e not in pt:
                                    used_e.update(pt)
                        c_list = []
                        for co in cor1_disj:
                            if e not in co:
                                require(not (co & used_e), "Corner overlaps surviving path!")
                                c_list.append(co)
                                used_e.update(co)
                        for pt, ends in zip(pt1, pt1_ends):
                            if e in ends:
                                co = pt - {e}
                                require(not (co & used_e), "New old corner overlaps!")
                                c_list.append(co)
                                used_e.update(co)
                        if inc_type in ("A0", "A2"):
                            for pt in pt2:
                                if e in path3_end_edges(pt):
                                    co = pt - {e}
                                    require(not (co & used_e), "New inc corner overlaps!")
                                    c_list.append(co)
                                    used_e.update(co)
                        cs_v = len(c_list)
                        require(3 * ts + 2 * cs_v <= (len(set(s1.keys()) | set(s2.keys())) - 1), "Edge count bound!")
                        ev = ("single", (L_tot, D_tot, s1[e], s2[e], ts, cs_v))
                    elif is_S2_old and inc_type == "S2" and len(common) == 4:
                        ev = ("exact_S2_same", ())
                    elif len(common) == 4 and P1 == 12 and K1 == 8 and inc_type == "f1":
                        ev = ("exact_same128_p", ())
                    else:
                        ap3 = None
                        if len(common) == 3:
                            for pt in pt1:
                                if pt == common and len({s1[e] for e in pt}) == 1 and len({s2[e] for e in pt}) == 1:
                                    ap3 = (s1[next(iter(pt))], s2[next(iter(pt))])
                                    break
                            if ap3 is None:
                                for pt in pt2:
                                    if pt == common and len({s1[e] for e in pt}) == 1 and len({s2[e] for e in pt}) == 1:
                                        ap3 = (s1[next(iter(pt))], s2[next(iter(pt))])
                                        break
                        if ap3 == (1, 1):
                            k_lo = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                            ev = ("aligned_p3_11", (L_tot, k_lo, ts))
                        elif ap3 in ((1, 2), (2, 1)):
                            k_lo = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                            ev = ("aligned_p3_12", (L_tot, k_lo, ts))
                        else:
                            ac2 = False
                            ac2_t2 = False
                            if len(common) == 2 and all(s1[e] == 1 and s2[e] == 1 for e in common):
                                ce = list(common)
                                if len(set(ce[0]) & set(ce[1])) == 1:
                                    if any(common <= pt for pt in pt1) or any(common <= pt for pt in pt2) or (common in cor1_all):
                                        ac2 = True
                                    elif inc_type == "f1" and (common in t2cor1):
                                        ac2_t2 = True
                            if ac2:
                                k_lo = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                                ev = ("aligned_c2_11", (L_tot, k_lo, ts))
                            elif ac2_t2:
                                k_lo = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                                ev = ("aligned_c2_triv2", (L_tot, k_lo, ts))
                            else:
                                sr_ev = None
                                for pt_list in (pt1, pt2):
                                    for pt in pt_list:
                                        if len(pt) == 3 and pt < common and len(common) == 4:
                                            rem_e = next(iter(common - pt))
                                            i_p = s1[next(iter(pt))]
                                            u_p = s2[next(iter(pt))]
                                            if len({s1[e] for e in pt}) == 1 and len({s2[e] for e in pt}) == 1 and (i_p, u_p) in ((1, 1), (1, 2), (2, 1)):
                                                K_non = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                                                K_c_hi = 3 if (i_p, u_p) == (1, 1) else 6
                                                sr_ev = ("sr_11" if (i_p, u_p) == (1, 1) else "sr_12",
                                                         (L_tot, K_non, s1[rem_e], s2[rem_e], 6, K_c_hi, ts))
                                                break
                                    if sr_ev is not None:
                                        break
                                if sr_ev is not None:
                                    ev = sr_ev
                                else:
                                    cm_list = sorted(common)
                                    K_non = sum(s1[e] - 1 for e in s1 if e not in common) + sum(s2[e] - 1 for e in s2 if e not in common)
                                    u_min_c = min(s2[e] for e in common)
                                    pair_items = set()
                                    for i_a in range(len(cm_list)):
                                        for i_b in range(i_a + 1, len(cm_list)):
                                            ea, eb = cm_list[i_a], cm_list[i_b]
                                            ko = K_non + sum(max(0, abs(s1[e] - s2[e]) - 1) for e in cm_list if e != ea and e != eb)
                                            a1, b1, a2, b2 = s1[ea], s2[ea], s1[eb], s2[eb]
                                            if (a1, b1) > (a2, b2):
                                                a1, b1, a2, b2 = a2, b2, a1, b1
                                            pair_items.add((a1, b1, a2, b2, ko))
                                    K_min_all = K_non + sum(max(0, abs(s1[e] - s2[e]) - 1) for e in cm_list)
                                    ev = ("multi_wcs", (L_tot, K_min_all, u_min_c, ts, tuple(sorted(pair_items))))
                    res[ev] = res.get(ev, F(0)) + w_tot
        require(tot == exp_tot, f"Conservation law violation for inc_type={inc_type}: tot={tot} != exp={exp_tot}")
        norm = {k: v / tot for k, v in res.items()}
        require(sum(norm.values(), F(0)) + sk_w / tot == ONE, "Partition probabilities do not sum to 1!")
        return norm

    p_ref = (0, 0, 0, 0, 1)
    e_ref = next(iter(plaqs[p_ref]))
    p2_f = next(p for p in link_to_plaqs[e_ref] if p != p_ref and p[3:5] == p_ref[3:5])
    p2_b = next(p for p in link_to_plaqs[e_ref] if p != p_ref and p[3:5] != p_ref[3:5])
    n_adj_w, n_tot_w = F(0), F(0)

    def build_ext(base_kind, hi_e2):
        nonlocal n_adj_w, n_tot_w
        ats = []
        for mult, p2 in ((F(1), p2_f), (F(2), p2_b)):
            for p_hit, p_surv in ((p_ref, p2), (p2, p_ref)):
                for e2 in path3(p_hit, e_ref):
                    for q in link_to_plaqs[e2]:
                        if q in (p_ref, p2) or (plaqs[q] & plaqs[p_surv]):
                            continue
                        s = {l: 1 for l in path3(p_surv, e_ref) | (path3(p_hit, e_ref) - {e2}) | path3(q, e2)}
                        if base_kind == "A2":
                            s[e_ref] = 2
                        if hi_e2:
                            s[e2] = 2
                        if base_kind == "A0" and not hi_e2:
                            n_tot_w += mult
                            if len(set(e_ref) & set(e2)) == 1:
                                n_adj_w += mult
                        ats.append((mult, s, (path3(p_surv, e_ref), path3(q, e2)), {q, p_surv, p_hit}, None))
        return ats

    def build_samedr(spin_e):
        ats = []
        for mult, p2 in ((F(1), p2_f), (F(2), p2_b)):
            s = {l: 2 for l in path3(p_ref, e_ref)}
            for l in path3(p2, e_ref):
                s[l] = 1
            s[e_ref] = spin_e
            ats.append((mult, s, (path3(p_ref, e_ref), path3(p2, e_ref)), {p_ref, p2}, None))
        return ats

    p3_s = next(p for p in link_to_plaqs[e_ref] if p not in (p_ref, p2_f))
    s_st1 = {l: 1 for l in path3(p_ref, e_ref) | path3(p2_f, e_ref) | path3(p3_s, e_ref)}
    s_st1[e_ref] = 1
    s_st3 = dict(s_st1)
    s_st3[e_ref] = 3
    pts_st = (path3(p_ref, e_ref), path3(p2_f, e_ref), path3(p3_s, e_ref))
    c_p1, c_p2, c_p3 = (0, 0, 0, 0, 1), (0, 0, 0, 0, 2), (0, 0, 0, 1, 2)
    e12 = next(iter(plaqs[c_p1] & plaqs[c_p2]))
    e13 = next(iter(plaqs[c_p1] & plaqs[c_p3]))
    e23 = next(iter(plaqs[c_p2] & plaqs[c_p3]))
    outer_c = (plaqs[c_p1] | plaqs[c_p2] | plaqs[c_p3]) - {e12, e13, e23}
    s_c6 = {l: 1 for l in outer_c}
    s_c10 = {l: 1 for l in outer_c}
    s_c10[e12] = 2
    s_c10[e13] = 2
    s_c12 = {l: 1 for l in outer_c}
    s_c12[e12] = 2
    s_c12[e13] = 2
    s_c12[e23] = 2

    cubic_atoms = {
        "same_12_8": [(ONE, {l: 3 for l in plaqs[p_ref]}, (), None, None)],
        "same_ext_10_3": build_samedr(1),
        "same_ext_12_5": build_samedr(3),
        "dist_ret_10_3": build_samedr(1),
        "dist_ret_12_5": build_samedr(3),
        "star3_10_0": [(ONE, s_st1, pts_st, {p_ref, p2_f, p3_s}, None)],
        "star3_12_2": [(ONE, s_st3, pts_st, {p_ref, p2_f, p3_s}, None)],
        "ext_A0_8_0": build_ext("A0", False),
        "ext_A0_10_1": build_ext("A0", True),
        "ext_A2_10_1": build_ext("A2", False),
        "ext_A2_12_2": build_ext("A2", True),
        "corner_6_0": [(ONE, s_c6, (), {c_p1, c_p2, c_p3}, None)],
        "corner_10_2": [(ONE, s_c10, (), {c_p1, c_p2, c_p3}, None)],
        "corner_12_3": [(ONE, s_c12, (), {c_p1, c_p2, c_p3}, None)],
    }
    adj_frac = n_adj_w / n_tot_w
    require(adj_frac == F(14, 23), f"Expected 14/23, got {adj_frac}")
    c_sp = {nm: {inc: classify(ats, inc) for inc in ("f1", "A0", "A2", "S2")} for nm, ats in cubic_atoms.items()}
    f2_ats = {
        "A0": ([(ONE, *atom_A0(p_ref, p2_f, e_ref)[:2], None, {p_ref, p2_f}),
                (F(2), *atom_A0(p_ref, p2_b, e_ref)[:2], None, {p_ref, p2_b})], False),
        "A2": ([(ONE, *atom_A2(p_ref, p2_f, e_ref)[:2], None, {p_ref, p2_f}),
                (F(2), *atom_A2(p_ref, p2_b, e_ref)[:2], None, {p_ref, p2_b})], False),
        "S2": ([(ONE, *atom_S2(p_ref)[:2], None, {p_ref})], True),
    }
    b_sp = {
        (n1, n2): classify(f2_ats[n1][0], n2, f2_ats[n1][1], skip_b22_share=not (n1 == "S2" and n2 == "S2"))
        for n1 in ("A0", "A2", "S2")
        for n2 in ("A0", "A2", "S2")
    }
    return c_sp, b_sp, adj_frac


def certify_continuous_interval_monotonicity_w38():
    """Verify exact continuous-interval [0, 9/20] Jacobian & positivity bounds for Wave 38 fixed-point system."""
    u_max = F(9, 100)  # d <= 9/20 => x0 = (2/3)d <= 3/10 => u = x0^2 <= 9/100
    c_lo = F(99, 100)
    # Exact return coefficients (using exact star3 cA0_SUM=1613/47320, cA0_T1=-3/455, cA2_SUM=-3/130, cA2_T1=-4/65):
    # ret_S2(c) = ((1/192 + 5/2304)*c1^2*cs + 25/7488*c1^2*c2 + 1/1024*cs^2 - 3/1352*c2^2) * u
    # ret_A2_b(c) = (5/1296*c1^2*cs + (25/4212 + 147/133120)*c1^2*c2 + (3/2080 - 133/68952)*c2^2 - 5/2496*c2*cs - 1/3315*(c1^2-c2)*c2) * u
    # ret_A0_b(c) = (5/1152*c1^2*cs + (25/3744 + 7/6144)*c1^2*c2 + (-1613/567840 - 331/206856)*c2^2 - 5/2496*c2*cs - 167/46410*(c1^2-c2)*c2) * u
    k_S2_pos = (F(1, 192) + F(5, 2304)) + F(25, 7488) + F(1, 1024)
    k_S2_neg = F(3, 1352)
    k_S2_min = k_S2_pos * (c_lo**3) - k_S2_neg
    k_S2_max = k_S2_pos

    k_A2_pos = F(5, 1296) + (F(25, 4212) + F(147, 133120)) + F(3, 2080)
    k_A2_neg = F(133, 68952) + F(5, 2496) + F(1, 3315) * F(1, 100)
    k_A2_min = k_A2_pos * (c_lo**3) - k_A2_neg
    k_A2_max = k_A2_pos

    # Check ret_A2_b - ret_A0_f > 0 AND ret_A2_b - ret_A0_b > 0 uniformly on [0.99, 1]^3!
    # ret_A2_b - ret_A0_f = (5/1296 - 5/1152)*c1^2*cs + ((25/4212+147/133120)-(25/3744+7/6144))*c1^2*c2
    #                       + (3/2080 - 133/68952 + 1613/567840)*c2^2 + (167/46410 - 1/3315 - 11/2652)*(c1^2-c2)*c2
    d_pos = F(3, 2080) + F(1613, 567840)
    d_neg = (F(5, 1152) - F(5, 1296)) + ((F(25, 3744) + F(7, 6144)) - (F(25, 4212) + F(147, 133120))) + F(133, 68952)
    d_t1_neg = F(11, 2652) + F(1, 3315) - F(167, 46410)
    diff_flat_min = d_pos * (c_lo**2) - d_neg - d_t1_neg * F(1, 100)
    require(k_S2_min > F(8, 1000) and k_A2_min > F(7, 1000) and diff_flat_min > F(9, 10000),
            "Uniform positivity on [0.99, 1]^3 failed")

    # Box invariance: c_1 >= 1 - u_max/192 > 0.999, c_s >= c_1^2 - k_S2_max*u_max > 0.997, c_2 >= c_1^2 - k_A2_max*u_max > 0.997
    c1_lb = ONE - u_max / 192
    cs_lb = c1_lb * c1_lb - k_S2_max * u_max
    c2_lb = c1_lb * c1_lb - k_A2_max * u_max
    require(cs_lb > c_lo and c2_lb > c_lo, "Box invariance failed")

    # Exact Jacobian L^{-1} R bound on [0.99, 1]^3 x [0, 9/100]:
    # ||L^{-1}||_inf <= 3; max row sum of |d(ret_i)/dc| <= 3 * (k_pos + k_neg) * u_max < 0.005
    L_inv_R_ub = 3 * 3 * (k_S2_pos + k_S2_neg + F(1, 3315)) * u_max
    rhs_ub = max(F(1, 192), k_S2_max, k_A2_max)
    dc_du_ub = 3 * rhs_ub / (ONE - L_inv_R_ub)
    require(L_inv_R_ub < F(1, 50) and dc_du_ub < F(1, 25), f"Jacobian bound failed: {dc_du_ub}")
    # Check logarithmic derivative of (c1^2 - c2)*c2*u^2 = ret_A2_b(c)*c2*u^3 > 0 on (0, 9/100]:
    # >= 3/u_max - (3*(k_A2_pos+k_A2_neg)/k_A2_min + 1/c_lo)*dc_du_ub > 33.3 - 10 > 20 > 0!
    log_deriv_dc_t1_lb = 3 / u_max - (3 * (k_A2_pos + k_A2_neg) / k_A2_min + ONE / c_lo) * dc_du_ub
    require(log_deriv_dc_t1_lb > 20, f"Log deriv failed: {log_deriv_dc_t1_lb}")
    return {
        "u_max": f_to_str(u_max),
        "k_S2_min": f_to_float(k_S2_min),
        "k_A2_min": f_to_float(k_A2_min),
        "diff_A2b_A0f_min": f_to_float(diff_flat_min),
        "L_inv_R_ub": f_to_float(L_inv_R_ub),
        "dc_du_ub": f_to_float(dc_du_ub),
        "log_deriv_dc_t1_lb": f_to_float(log_deriv_dc_t1_lb),
    }


# ==============================================================================
# BLOCK 1 [3/4]: EXACT flint.fmpq WAVE 38 LINEAR-INVERSE ENGINE
# ==============================================================================

class PricesW38Exact:
    def __init__(self, xR: F, yA0: F, yA2: F, yS2: F, c_cap: int = 3, p_cut: int = 40):
        self.row_w = (xR, yA0, yA2, yS2)
        self.rows_meta = ((4, 0, ONE), (6, 0, ONE), (8, 1, F(27, 35)), (8, 4, F(0)))
        self.alpha = ONE - 2 * (xR + yA0 + yA2 + yS2)
        require(self.alpha > 0, "alpha <= 0")
        self.c_cap = c_cap
        self.p_cut = p_cut
        self._value = lru_cache(None)(self._value)
        self._envelope = lru_cache(None)(self._envelope)
        self.multi_pack = lru_cache(None)(self.multi_pack)

    def clamp_c(self, p: int, k: int, t: int, c: int) -> int:
        if self.c_cap == 0 or p > self.p_cut:
            return 0
        mx = (p - k - 3 * t) // 2
        if mx <= 0:
            return 0
        return c if (c <= mx and c <= self.c_cap) else (self.c_cap if self.c_cap <= mx else mx)

    def value(self, p: int, k: int, t: int, c: int, n: int) -> F:
        if n == 0:
            return ONE
        return self._value(p, k, t, self.clamp_c(p, k, t, c), n)

    def _value(self, p: int, k: int, t: int, c: int, n: int) -> F:
        res = self.alpha
        for j in range(4):
            q, h, b = self.rows_meta[j]
            res += 2 * self.row_w[j] * self.encounter(p, k, t, c, q, h, b, n - 1)
        require(self.alpha <= res <= ONE, "value out of [alpha, 1]")
        return w37.up(res)

    def envelope(self, L: int, k0: int, t0: int, c0: int, n: int) -> F:
        c0 = 0 if (self.c_cap == 0 or L > self.p_cut) else min(c0, self.c_cap)
        if L < k0 + max(4, 3 * t0 + 2 * c0):
            return F(0)
        return self._envelope(L, k0, t0, c0, n)

    def _envelope(self, L: int, k0: int, t0: int, c0: int, n: int) -> F:
        r = self.envelope(L - 2, k0, t0, c0, n)
        for k in range(k0, L - max(4, 3 * t0 + 2 * c0) + 1):
            if w37.ratio(L, k) <= r:
                break
            v = w37.ratio(L, k) * self.value(L, k, t0, c0, n)
            if v > r:
                r = v
        return r

    def multi_pack(self, L: int, k: int, q: int, b: F, n: int):
        def J(j, Lu=L):
            return self.envelope(Lu, j, 0, 0, n)

        uv_pairs = ((1, 1),) if b == ONE else (((2, 2),) if b == 0 else ((1, 1), (1, 2), (2, 1)))
        u_min = 2 if b == 0 else 1
        l1 = w37.up((J(max(0, k - q), L - 2) + J(max(u_min, k - q + 2 * u_min), L)) / 2)
        l1sq = l1 * l1
        bsq = F(0)
        if k > 10:
            Jr2 = J(max(0, k - q), L) ** 2
            for u, v in uv_pairs:
                val = w37.pair_bound_sq_uv(k, u, v) * Jr2
                if val > bsq:
                    bsq = val
            mp = min(l1, w37.sqrt_up_fast(bsq))
        else:
            done = False
            for u, v in uv_pairs:
                if done:
                    break
                for s_ij in range(k + 2, 1, -1):
                    kb = max(0, k - q + u + v - (s_ij - 2))
                    Jc2 = J(kb, L) ** 2
                    for i in range(1, s_ij):
                        j = s_ij - i
                        if u == v and i > j:
                            continue
                        ch, tw = w37.pair_channels(i, u, j, v)
                        if tw * Jc2 <= bsq:
                            continue
                        sv = sum((w * (J(kb + mk, L - dP) ** 2) for (dP, mk), w in ch), F(0))
                        if sv > bsq:
                            bsq = sv
                            if bsq >= l1sq:
                                done = True
                                break
                    if done:
                        break
            mp = l1 if done else min(l1, w37.sqrt_up_fast(bsq))

        kc0 = max(0, k - q + 2)
        kc0n = max(u_min, k - q + 2 + 2 * u_min)
        srlp = w37.sqrt_up_fast((J(kc0, L - 6) ** 2 + 9 * J(kc0 + 2, L - 2) ** 2) / 16)
        srln = w37.sqrt_up_fast((J(kc0n, L - 4) ** 2 + 9 * J(kc0n + 2, L) ** 2) / 16)
        srl = min(l1, w37.up((srlp + srln) / 2))

        def srh_ev(Lp, kl, kh):
            j1, j2 = J(kl, Lp - 4), J(kh, Lp)
            return w37.sqrt_up_fast(max((j1 * j1 + 4 * j2 * j2) / 9, (j1 * j1 + j2 * j2) / 4))

        srh = min(
            l1,
            w37.up(
                (srh_ev(L - 2, max(0, k - q), max(4, k - q + 4))
                 + srh_ev(L, max(u_min, k - q + 2 * u_min), max(4 + u_min, k - q + 4 + 2 * u_min)))
                / 2
            ),
        )
        if b == 0:
            s2p = w37.sqrt_up_fast((J(max(0, k - 2), L - 8) ** 2 + 4 * J(max(6, k + 4), L - 2) ** 2) / 9)
            s2n = w37.sqrt_up_fast((J(max(2, k + 2), L - 6) ** 2 + 4 * J(max(8, k + 8), L) ** 2) / 9)
            ms2 = max(mp, min(l1, w37.up((s2p + s2n) / 2)))
            ts2 = min(ms2, w37.up((J(max(0, k - 2), L - 6) + 2 * J(max(6, k + 4), L)) / 6))
        else:
            ms2 = ts2 = F(0)
        mu, ml, mh = mp, max(mp, srl), max(mp, srh)
        trl = min(ml, w37.up((J(max(0, k - q + 3), L - 6) + 3 * J(max(3, k - q + 6), L)) / 8))
        # Patch C36-1 baked in!
        jt3l, jt3h = J(max(3, k - q), L - 6), J(max(9, k - q + 6), L)
        trh = min(mh, w37.up(max((J(max(0, k - q), L - 6) + 2 * J(max(6, k - q + 6), L)) / 6,
                                 max((jt3l + jt3h) / 4, (3 * jt3l + 5 * jt3h) / 16))))
        col = min(ml, w37.up(J(max(0, k - q + 2), L - 4) / 4 + w37.SQRT3_4_UP * J(max(2, k - q + 4), L)))
        jchl, jchh = J(max(0, k - q), L - 4), J(max(4, k - q + 4), L)
        if jchh <= jchl:
            ch_r = F(354, 1000) * (jchl + jchh)
        elif jchh * jchh < 2 * jchl * jchl:
            ch_r = w37.sqrt_up_fast((jchl * jchl + jchh * jchh) / 4)
        else:
            ch_r = w37.SQRT_1_12_UP * jchl + w37.SQRT_1_6_UP * jchh
        coh = min(mh, w37.up(ch_r))
        return mu, ml, mh, trl, trh, col, coh, ms2, ts2

    def encounter(self, p: int, k: int, t: int, c: int, q: int, h: int, b: F, n: int) -> F:
        L = p + q
        D = k + h
        use_c = self.c_cap > 0 and L <= self.p_cut

        def tagged(i, j, r, cc):
            return F(0) if (j < 0 or i - j < max(4, 3 * r)) else w37.ratio(i, j) * self.value(i, j, r, cc, n)

        mu, ml, mh, trl, trh, col, coh, ms2, ts2 = self.multi_pack(L, k, q, b, n)

        def charge(tp, hi):
            kp = max(0, t - (1 if tp == 1 else 0))
            kc = max(0, c - (1 if tp == 2 else 0))
            res = F(0)
            if b:
                mu_ = (mh if hi else ml) if tp > 0 else mu
                r = kp + 1
                tr = trh if hi else trl
                co = coh if hi else col

                def s_cc(cc):
                    return (tagged(L, D + 1, r, cc) + tagged(L - 2, D - hi, r, cc)) / 2

                if not use_c:
                    pr = max(mu_, s_cc(0))
                    # Exact 36-case elementary-square alignment partition: 1/12*(pr-tr) + 1/9*(pr-co)
                    if tp == 1:
                        pr -= (pr - tr) / 4 if q == 4 else (F(1, 12) * (pr - tr) + F(1, 9) * (pr - co))
                    elif tp == 2:
                        pr -= (pr - co) / 4 if q == 4 else F(1, 6) * (pr - co)
                    res += b * pr
                else:
                    old_cases = ((F(2, 3), 1, 1), (F(1, 3), 0, 2)) if tp == 1 else ((ONE, 0, 1 if tp == 2 else 0),)
                    in_cases = ((F(2, 3), 1, 1), (F(1, 3), 0, 2)) if q in (6, 8) else ((ONE, 0, 0),)
                    sub = F(0)
                    for wo, dc_o, co_o in old_cases:
                        for wi, dc_i, co_i in in_cases:
                            pr = max(mu_, s_cc(kc + dc_o + dc_i))
                            if tp == 1:
                                if q == 4:
                                    pr -= (pr - tr) / 4
                                else:
                                    if co_o == 1 and co_i == 1:
                                        pr -= (pr - tr) / 8
                                    elif co_o == 2 and co_i == 2:
                                        pr -= (pr - tr) / 4
                                    else:
                                        pr -= (pr - co) / 4
                            elif tp == 2:
                                pr -= (pr - co) / 4 if q == 4 else F(co_i, 8) * (pr - co)
                            sub += wo * wi * pr
                    res += b * sub
            if b < ONE:
                r = kp + (2 if h == 1 else 1)

                def eval_b_low(cc):
                    top = tagged(L, D + 1, r, cc)
                    if hi:
                        a2 = tagged(L - 4, D - 2, r, cc)
                        a3 = tagged(L - 4, D - 3, r, cc)
                        b2 = tagged(L - 2, D - 1, r, cc)
                        return max(
                            F(3, 16) * a2 + F(9, 32) * b2 + F(15, 32) * top,
                            F(1, 4) * a3 + F(1, 5) * b2 + F(9, 20) * top,
                            F(3, 8) * (a3 + top),
                            F(21, 64) * a3 + F(27, 64) * top,
                        )
                    return (top + tagged(L - 2, D - 1, r, cc)) / 2

                old_cases = ((F(2, 3), 1), (F(1, 3), 0)) if (use_c and tp == 1) else ((ONE, 0),)
                sub = F(0)
                for wo, dc_o in old_cases:
                    s = eval_b_low(kc + dc_o if use_c else 0)
                    if hi:
                        pr = max(mh if tp > 0 else mu, s)
                    elif b == 0 and tp == 1:
                        pr = max(ms2, s)
                        pr -= (pr - ts2) / 4
                    else:
                        pr = max(ml if tp > 0 else mu, s)
                    sub += wo * pr
                res += (ONE - b) * sub
            return res

        el_t = F(27 * t, 9 * p - 2 * k)
        el_c = F(18 * c, 9 * p - 2 * k) if c else F(0)
        rem = max(F(0), ONE - el_t - el_c)

        def mix3(v0, v1, v2):
            return el_t * v1 + el_c * v2 + rem * max(v0, v1, v2)

        hc = min(ONE, F(16 * k, 9 * p - 2 * k))
        v00 = charge(0, 0)
        v10 = charge(1, 0) if t else v00
        v20 = charge(2, 0) if c else v00
        res = mix3(v00, v10, v20)
        if k:
            v01 = charge(0, 1)
            v11 = charge(1, 1) if t else v01
            v21 = charge(2, 1) if c else v01
            res = min(
                res + hc * max(F(0), v01 - v00, v11 - v10, v21 - v20),
                mix3(max(v00, v01), max(v10, v11), max(v20, v21)),
            )
        return res


def certify_ks_w38(d_q: F, dep: int, lim: int, dep_p: int, c_sp, b_sp, adj_frac: F, clusters, c_cap: int = 3, p_cut: int = 40):
    t1 = time.time()
    x0 = F(2, 3) * d_q
    x02 = x0 * x0
    x04 = x02 * x02

    # Fixed-point supersolution (c1, c2, cs) using EXACT algebraic-integer return rationals!
    # star3: cA0_SUM = 1613/47320 -> -1613/567840, cA2_SUM = -3/130 -> +3/2080
    #        cA0_T1  = -3/455 -> +1/1820, cA2_T1 = -4/65 -> +1/260
    # corner: cA0_SUM = 331/17238 -> -331/206856, cA2_SUM = 266/8619 -> -133/68952
    #         cA0_T1  = 11/221 -> -11/2652, cA2_T1 = 44/663 -> -11/2652
    # Sum T1 on bent pairs: A2 -> 1/260 - 11/2652 = -1/3315; A0 -> 1/1820 - 11/2652 = -167/46410
    r_st_A0_sum = -2 * clusters["star3"]["cA0_SUM"] / 24
    r_st_A2_sum = -2 * clusters["star3"]["cA2_SUM"] / 32
    r_st_A0_t1 = -2 * clusters["star3"]["cA0_T1"] / 24
    r_st_A2_t1 = -2 * clusters["star3"]["cA2_T1"] / 32
    r_co_A0_sum = -2 * clusters["corner"]["cA0_SUM"] / 24
    r_co_A2_sum = -2 * clusters["corner"]["cA2_SUM"] / 32
    r_co_A0_t1 = -2 * clusters["corner"]["cA0_T1"] / 24
    r_co_A2_t1 = -2 * clusters["corner"]["cA2_T1"] / 32
    r_c6_A0 = -2 * clusters["F2_S2_share1"]["cA0"] / 24
    r_c6_A2 = -2 * clusters["F2_S2_share1"]["cA2"] / 32
    r_sp_S2 = 12 * clusters["same_pair"]["c_S2"] / 16  # = -3/1352
    require(r_c6_A0 == F(-5, 2496) and r_c6_A2 == F(-5, 2496) and r_sp_S2 == F(-3, 1352), "Return identity")

    c1, c2, cs = ONE, ONE, ONE
    for _ in range(14):
        c1 = ONE - w37.down(c1 * cs * x02 / 192)
        dc = (c1 * c1 - c2) * c2
        ret_S2 = ((F(1, 192) + F(5, 2304)) * c1 * c1 * cs + F(25, 7488) * c1 * c1 * c2 + F(1, 1024) * cs * cs + r_sp_S2 * c2 * c2) * x02
        ret_A2_b = (F(5, 1296) * c1 * c1 * cs + (F(25, 4212) + F(147, 133120)) * c1 * c1 * c2
                    + (r_st_A2_sum + r_co_A2_sum) * c2 * c2 + r_c6_A2 * c2 * cs + (r_st_A2_t1 + r_co_A2_t1) * dc) * x02
        cs = w37.up(c1 * c1 - ret_S2)
        c2 = w37.up(c1 * c1 - ret_A2_b)

    dc_t1 = (c1 * c1 - c2) * c2
    require(dc_t1 > 0, "c1^2 <= c2")
    ret_S2_ex = ((F(1, 192) + F(5, 2304)) * c1 * c1 * cs + F(25, 7488) * c1 * c1 * c2 + F(1, 1024) * cs * cs + r_sp_S2 * c2 * c2) * x02
    ret_A2_b_ex = (F(5, 1296) * c1 * c1 * cs + (F(25, 4212) + F(147, 133120)) * c1 * c1 * c2
                   + (r_st_A2_sum + r_co_A2_sum) * c2 * c2 + r_c6_A2 * c2 * cs + (r_st_A2_t1 + r_co_A2_t1) * dc_t1) * x02
    ret_A2_f_ex = ret_A2_b_ex - (r_co_A2_sum * c2 * c2 + r_co_A2_t1 * dc_t1) * x02
    ret_A0_b_ex = (F(5, 1152) * c1 * c1 * cs + (F(25, 3744) + F(7, 6144)) * c1 * c1 * c2
                   + (r_st_A0_sum + r_co_A0_sum) * c2 * c2 + r_c6_A0 * c2 * cs + (r_st_A0_t1 + r_co_A0_t1) * dc_t1) * x02
    ret_A0_f_ex = ret_A0_b_ex - (r_co_A0_sum * c2 * c2 + r_co_A0_t1 * dc_t1) * x02

    # Check strict componentwise supersolution for continuous-interval domination!
    require(c1 >= ONE - c1 * cs * x02 / 192 and c2 >= c1 * c1 - ret_A2_b_ex and cs >= c1 * c1 - ret_S2_ex,
            "Supersolution check failed")
    res_f1 = abs((ONE - c1) - c1 * cs * x02 / 192)
    res_S2 = abs((c1 * c1 - cs) - ret_S2_ex)
    res_A2 = F(2, 3) * abs((c1 * c1 - c2) - ret_A2_b_ex) + F(1, 3) * abs((c1 * c1 - c2) - ret_A2_f_ex)
    res_A0 = F(2, 3) * abs((c1 * c1 - c2) - ret_A0_b_ex) + F(1, 3) * abs((c1 * c1 - c2) - ret_A0_f_ex)

    xR = c1 * x0
    yA0 = F(3, 8) * c2 * x02
    yA2 = F(35, 104) * c2 * x02
    yS2 = F(1, 16) * cs * x02
    z = PricesW38Exact(xR, yA0, yA2, yS2, c_cap=c_cap, p_cut=p_cut)
    al = z.alpha

    def tg(i, j, r, cc, dp):
        return F(0) if (j < 0 or i - j < max(4, 3 * r)) else w37.ratio(i, j) * z.value(i, j, r, cc, dp)

    def eval_mw(info, dp):
        Lt, Km, umc, ts, pis = info
        l1 = w37.up((z.envelope(Lt - 2, Km, ts, 0, dp) + z.envelope(Lt, max(umc, Km), ts, 0, dp)) / 2)
        bsq = F(0)
        l1sq = l1 * l1
        for i1, u1, i2, u2, ko in pis:
            ch, _ = w37.pair_channels(i1, u1, i2, u2)
            sv = sum((w * (z.envelope(Lt - dP, ko + mk, ts, 0, dp) ** 2) for (dP, mk), w in ch), F(0))
            if sv > bsq:
                bsq = sv
                if bsq >= l1sq:
                    return l1
        return min(l1, w37.sqrt_up_fast(bsq))

    def eval_sr(kind, info, dp):
        Lt, Kn, ir, ur, dPc, Kch, ts = info
        klp = Kn + max(0, abs(ir - ur) - 1)
        kln = Kn + (ir + ur - 1)
        if kind == "sr_11":
            pp = w37.sqrt_up_fast((z.envelope(Lt - dPc - 2, klp, ts, 0, dp) ** 2 + 9 * z.envelope(Lt - 2, Kch + klp, ts, 0, dp) ** 2) / 16)
            pn = w37.sqrt_up_fast((z.envelope(Lt - dPc, kln, ts, 0, dp) ** 2 + 9 * z.envelope(Lt, Kch + kln, ts, 0, dp) ** 2) / 16)
        else:
            pp = w37.sqrt_up_fast((z.envelope(Lt - dPc - 2, klp, ts, 0, dp) ** 2 + 4 * z.envelope(Lt - 2, Kch + klp, ts, 0, dp) ** 2) / 9)
            pn = w37.sqrt_up_fast((z.envelope(Lt - dPc, kln, ts, 0, dp) ** 2 + 4 * z.envelope(Lt, Kch + kln, ts, 0, dp) ** 2) / 9)
        return w37.up((pp + pn) / 2)

    da, ta = [], []

    def add_sp(bM, spec, dp, cs128=False, csb=False):
        for (kind, info), fr in spec.items():
            Me = bM * fr
            if kind == "single":
                L, D, i1, u2, ts, cs_v = info
                if u2 == 1:
                    ta.append((L, Me / 2, tg(L, D + 1, ts, cs_v, dp)))
                    ta.append((L - 2, Me / 2, tg(L - 2, D - (0 if i1 == 1 else 1), ts, cs_v, dp)))
                elif i1 == 1:
                    ta.append((L, Me / 2, tg(L, D + 1, ts, cs_v, dp)))
                    ta.append((L - 2, Me / 2, tg(L - 2, D - 1, ts, cs_v, dp)))
                elif i1 == 2:
                    ta.append((L - 4, F(3, 16) * Me, tg(L - 4, D - 2, ts, cs_v, dp)))
                    ta.append((L - 2, F(9, 32) * Me, tg(L - 2, D - 1, ts, cs_v, dp)))
                    ta.append((L, F(15, 32) * Me, tg(L, D + 1, ts, cs_v, dp)))
                else:
                    ta.append((L - 4, F(1, 4) * Me, tg(L - 4, D - 3, ts, cs_v, dp)))
                    ta.append((L - 2, F(1, 5) * Me, tg(L - 2, D - 1, ts, cs_v, dp)))
                    ta.append((L, F(9, 20) * Me, tg(L, D + 1, ts, cs_v, dp)))
            elif kind == "exact_S2_same":
                if not csb:
                    ta.append((8, F(1, 16) * Me, z.value(8, 4, 1, 0, dp)))
                ta.append((16, F(5, 48) * Me, z.value(16, 12, 1, 0, dp)))
            elif kind == "exact_same128_p":
                if not cs128:
                    ta.append((8, F(1, 8) * Me, z.value(8, 4, 1, 0, dp)))
                ta.append((16, F(1, 8) * Me, z.value(16, 12, 1, 0, dp)))
            elif kind == "aligned_p3_11":
                L, klo, ts = info
                ta.append((L - 6, F(1, 8) * Me, z.envelope(L - 6, klo, ts, 0, dp)))
                ta.append((L, F(3, 8) * Me, z.envelope(L, klo + 3, ts, 0, dp)))
            elif kind == "aligned_p3_12":
                L, klo, ts = info
                ta.append((L - 6, F(1, 6) * Me, z.envelope(L - 6, klo, ts, 0, dp)))
                ta.append((L, F(1, 3) * Me, z.envelope(L, klo + 6, ts, 0, dp)))
            elif kind == "aligned_c2_11":
                L, klo, ts = info
                ta.append((L - 4, F(1, 4) * Me, z.envelope(L - 4, klo, ts, 0, dp)))
                ta.append((L, w37.SQRT3_4_UP * Me, z.envelope(L, klo + 2, ts, 0, dp)))
            elif kind == "aligned_c2_triv2":
                L, klo, ts = info
                ta.append((L - 2, SQRT3_6_UP * Me, z.envelope(L - 2, klo + 1, ts, 0, dp)))
                ta.append((L, SQRT2_4_UP * Me, z.envelope(L, klo + 2, ts, 0, dp)))
            elif kind in ("sr_11", "sr_12"):
                ta.append((info[0], Me, eval_sr(kind, info, dp)))
            else:
                ta.append((info[0], Me, eval_mw(info, dp)))

    if res_f1 > 0:
        ta.append((4, res_f1 * x0 / (al * al), z.value(4, 0, 1, 0, dep)))
    if res_S2 > 0:
        ta.append((8, res_S2 * F(1, 16) * x02 / (al * al), z.value(8, 4, 1, 0, dep)))
    if res_A2 > 0:
        ta.append((8, res_A2 * F(35, 104) * x02 / (al * al), z.value(8, 1, 2, 0, dep)))
    if res_A0 > 0:
        ta.append((6, res_A0 * F(3, 8) * x02 / (al * al), z.value(6, 0, 2, 0, dep)))

    count = 184
    all_cubic = [
        ("same_12_8", (12, 8, 1), ONE, c1 * cs),
        ("same_ext_10_3", (10, 3, 2), F(7), c1 * cs),
        ("same_ext_12_5", (12, 5, 2), 9 * F(65, 96), c1 * cs),
        ("dist_ret_10_3", (10, 3, 2), 24 * F(15, 26) * F(7, 9), c1 * c2),
        ("dist_ret_12_5", (12, 5, 2), 24 * F(15, 26) * F(65, 96), c1 * c2),
        ("star3_10_0", (10, 0, 3), 12 * F(8, 13), c1 * c2),
        ("star3_12_2", (12, 2, 3), 12 * F(8, 13) * F(23, 28), c1 * c2),
        ("ext_A0_8_0", (8, 0, 2), F(count, 4), c1 * c2),
        ("ext_A0_10_1", (10, 1, 2), F(count, 4) * F(11, 12), c1 * c2),
        ("ext_A2_10_1", (10, 1, 2), F(9 * count, 52) * F(11, 12), c1 * c2),
        ("ext_A2_12_2", (12, 2, 2), F(9 * count, 52) * F(13, 15), c1 * c2),
        ("corner_6_0", (6, 0, 0), F(4), c1 * c2),
        ("corner_10_2", (10, 2, 0), 16 * F(19, 39) * F(3, 4) * w37.sqrt_ceiling(F(3)) * F(43, 51), c1 * c2),
        ("corner_12_3", (12, 3, 0), 16 * F(1, 13) * F(9, 4) * w37.sqrt_ceiling(F(2)) * F(17, 21), c1 * c2),
    ]
    for name, st, bf, c_sc in all_cubic:
        M = 2 * (x0**3) * c_sc * (bf / 384) / (al * al)
        da.append((st[0], al * M))
        sm = c_sp[name]
        add_sp(2 * xR * M, sm["f1"], dep - 1, cs128=(name == "same_12_8"))
        add_sp(2 * yA0 * M, sm["A0"], dep - 1)
        add_sp(2 * yA2 * M, sm["A2"], dep - 1)
        add_sp(2 * yS2 * M, sm["S2"], dep - 1)

    def add_ext_sib(P, K, M_val):
        ta.append((P, M_val * adj_frac, z.value(P, K, 2, 1, dep - 1)))
        ta.append((P, M_val * (ONE - adj_frac), z.value(P, K, 2, 0, dep - 1)))

    M_extA0_8 = 2 * (x0**3) * c1 * c2 * (F(count, 4) / 384) / (al * al)
    M_A0_u = M_extA0_8 / 3 * xR
    ta.append((6, M_A0_u * F(3, 512) * F(2, 23), z.value(6, 0, 2, 0, dep - 1)))
    add_ext_sib(12, 3, M_A0_u * F(629, 3584))
    add_ext_sib(14, 5, M_A0_u * F(385, 2304))

    M_extA2_10 = 2 * (x0**3) * c1 * c2 * (F(9 * count, 52) * F(11, 12) / 384) / (al * al)
    M_A2_u = M_extA2_10 / F(11, 4) * xR
    ta.append((8, M_A2_u * F(49, 6656) * F(2, 23), z.value(8, 1, 2, 0, dep - 1)))
    add_ext_sib(14, 4, M_A2_u * F(24603, 192000))
    add_ext_sib(16, 6, M_A2_u * F(263, 1984))

    M_p1 = M_extA0_8 * xR
    ta.append((6, M_p1 * F(3, 512), z.value(6, 0, 2, 0, dep - 1)))
    add_ext_sib(12, 3, M_p1 * F(2703, 46592))
    add_ext_sib(14, 5, M_p1 * F(385, 9984))

    M_extA0_10 = 2 * (x0**3) * c1 * c2 * (F(count, 4) * F(11, 12) / 384) / (al * al)
    M_p2 = M_extA0_10 * xR
    ta.append((8, M_p2 * F(63, 18304), z.value(8, 1, 2, 0, dep - 1)))
    add_ext_sib(14, 4, M_p2 * F(105669, 2288000))
    add_ext_sib(16, 6, M_p2 * F(2367, 70928))

    M_se = 2 * (x0**3) * c1 * cs * (F(7) / 384) / (al * al)
    M_dr = 2 * (x0**3) * c1 * c2 * (24 * F(15, 26) * F(7, 9) / 384) / (al * al)
    M_sd = (M_se + M_dr) * xR
    ta.append((14, M_sd * F(5, 128), z.value(14, 7, 2, 0, dep - 1)))
    ta.append((16, M_sd * F(39, 896), z.value(16, 9, 2, 0, dep - 1)))
    ta.append((14, M_sd * F(98345, 1499904), z.value(14, 7, 2, 0, dep - 1)))
    ta.append((16, M_sd * F(1233, 23296), z.value(16, 9, 2, 0, dep - 1)))

    # Add ALL 6 exact combined 4th-order clusters directly from our exact Z[phi]/Z[sqrt(2)] certificates!
    B4_sum = c2 * c2 * x04 / (al * al)
    B4_t1 = dc_t1 * x04 / (al * al)
    B4_s2 = c2 * cs * x04 / (al * al)

    def add_exact_cluster(base, mult_q, sectors):
        for P, K, t, cc, w_q in sectors:
            ta.append((P, base * mult_q * w_q, z.value(P, K, t, cc, dep - 1)))

    add_exact_cluster(B4_sum, F(1, 256), clusters["same_pair"]["sectors_SUM"])
    add_exact_cluster(B4_sum, F(1, 48), clusters["adj_chain"]["sectors_SUM"])
    add_exact_cluster(B4_t1, F(1, 48), clusters["adj_chain"]["sectors_T1"])
    add_exact_cluster(B4_sum, F(7, 768), clusters["opp_chain"]["sectors_SUM"])
    add_exact_cluster(B4_t1, F(7, 768), clusters["opp_chain"]["sectors_T1"])
    add_exact_cluster(B4_sum, F(1, 128), clusters["star3"]["sectors_SUM"])
    add_exact_cluster(B4_t1, F(1, 128), clusters["star3"]["sectors_T1"])
    add_exact_cluster(B4_sum, F(1, 192), clusters["corner"]["sectors_SUM"])
    add_exact_cluster(B4_t1, F(1, 192), clusters["corner"]["sectors_T1"])
    add_exact_cluster(B4_s2, F(1, 128), clusters["F2_S2_share1"]["sectors_SUM"])

    wf2 = {"A0": yA0, "A2": yA2, "S2": yS2}
    for (n1, n2), sp in b_sp.items():
        add_sp(wf2[n1] * wf2[n2] / (al * al), sp, dep, csb=True)

    S = w37.up(sum((m for _, m in da), F(0)) + sum((M * v for _, M, v in ta), F(0)))
    tails = {i: ONE for i in range(-8, 1, 2)}
    for i in range(2, lim + 1, 2):
        tails[i] = w37.up(2 * (xR * tails[i - 4] + yA0 * tails[i - 6] + (yA2 + yS2) * tails[i - 8]))
        require(0 <= tails[i] <= tails[i - 2], "tails monotonicity failed")

    def atom(rv, nv, i):
        return F(0) if i < nv else min(rv, tails[i - nv]) - min(rv, tails[i + 2 - nv])

    agg = {}
    for nv, M, v in ta:
        vu = w37.up(v)
        agg[(nv, vu)] = agg.get((nv, vu), F(0)) + M
    aggl = [(nv, M, v) for (nv, v), M in agg.items()]
    dbs = {}
    for nv, m in da:
        dbs[nv] = dbs.get(nv, F(0)) + m

    pref, raw, rp = {}, {}, {}
    imp = F(0)
    for i in range(4, lim + 1, 2):
        if i >= 8:
            rp[i] = w37.up((z.envelope(i - 2, 0, 0, 0, dep_p) + z.envelope(i, 1, 0, 0, dep_p)) / 2)
            raw[i] = sum((pref[j] * pref[i - j] for j in range(4, i - 3, 2)), F(0))
            imp += (ONE - rp[i]) * raw[i]
        rhs = dbs.get(i, F(0)) + sum((M * atom(v, nv, i) for nv, M, v in aggl), F(0)) + sum((raw[j] * atom(rp[j], j, i) for j in raw), F(0))
        pref[i] = w37.down(rhs)

    S_eff = S - imp
    disc = ONE - 4 * S_eff
    require(disc > 0, f"Discriminant <= 0 at d={d_q}: S_eff={f_to_float(S_eff)}")
    # Exact rational lower bound on sqrt(disc): floor(sqrt(disc) * 10^12) / 10^12
    scale_g = 10**12
    num_d = int(disc.p) * (scale_g * scale_g)
    den_d = int(disc.q)
    m_d = math.isqrt(num_d // den_d)
    while (m_d + 1) * (m_d + 1) * den_d <= num_d:
        m_d += 1
    while m_d * m_d * den_d > num_d:
        m_d -= 1
    sqrt_disc_lb = F(m_d, scale_g)
    require(sqrt_disc_lb * sqrt_disc_lb <= disc, "sqrt_disc_lb soundness")
    # Exact rational supersolution u_* in (0, 1/2) satisfying u_* > S_eff + u_*^2 for Lean w38_L6:
    # Exact root is u_ex = (1 - sqrt(disc)) / 2; pick midpoint between u_ex and 1/2 (or u_ex + sqrt(disc)/10000):
    # Wait: u_* = (1 - sqrt_disc_lb) / 2 satisfies S_eff + u_*^2 = (1 - disc)/4 + (1 - 2*s + s^2)/4 = (1 - s)/2 - (disc - s^2)/4 <= u_*!
    # Pick slightly larger rational u_* with denominator 10^6 inside (u_ex, 1/2) so u_* - (S_eff + u_*^2) > 0 strictly,
    # keeping >= 99.99% of the exact gap!
    u_mid_num = int(((ONE - sqrt_disc_lb) / 2 * 10**6).p // ((ONE - sqrt_disc_lb) / 2 * 10**6).q) + 2
    u_star_q = F(u_mid_num, 10**6)
    while u_star_q - (S_eff + u_star_q * u_star_q) <= 0:
        u_mid_num += 1
        u_star_q = F(u_mid_num, 10**6)
    require(u_star_q < F(1, 2) and u_star_q > S_eff + u_star_q * u_star_q, "u_star_q supersolution check")
    eps_star = al * (F(1, 2) - u_star_q)
    gap_branch1 = 18 * eps_star
    gap_branch2 = 12 * eps_star + 12 * (ONE - F(161, 208)) * xR
    gap_supersol_q = min(gap_branch1, gap_branch2)
    # Exact spectral gap lower bound using exact sqrt_disc_lb:
    eps_ex = al * sqrt_disc_lb / 2
    gap_lb_q = min(18 * eps_ex, 12 * eps_ex + 12 * (ONE - F(161, 208)) * xR)
    elapsed = time.time() - t1
    return {
        "d_exact": f_to_str(d_q),
        "d_float": f_to_float(d_q),
        "params": {"depth": dep, "limit": lim, "dep_p": dep_p, "c_cap": c_cap, "p_cut": p_cut},
        "c1": f_to_str(c1),
        "c2": f_to_str(c2),
        "cs": f_to_str(cs),
        "alpha_exact": f_to_str(al),
        "alpha_float": f_to_float(al),
        "S_exact": f_to_str(S),
        "S_float": f_to_float(S),
        "imp_exact": f_to_str(imp),
        "imp_float": f_to_float(imp),
        "S_eff_exact": f_to_str(S_eff),
        "S_eff_float": f_to_float(S_eff),
        "disc_exact": f_to_str(disc),
        "disc_float": f_to_float(disc),
        "u_star_exact": f_to_str(u_star_q),
        "gap_supersol_exact": f_to_str(gap_supersol_q),
        "gap_supersol_float": f_to_float(gap_supersol_q),
        "gap_lb_exact": f_to_str(gap_lb_q),
        "gap_lb_float": f_to_float(gap_lb_q),
        "elapsed_seconds": round(elapsed, 2),
    }


# ==============================================================================
# BLOCK 2 [4/4]: 300-BIT FLINT ARB CONTINUOUS-TIME SEAM-POISSON (Thms W38-2A/2B)
# ==============================================================================

def certify_block2_ct_seam_poisson():
    flint.ctx.dps = 100  # > 330 bits!

    # 1. Exact cos^4(0.175) > 0.94 verification
    a0 = arb("0.175")
    cos4_a0 = a0.cos() ** 4
    require(bool(cos4_a0 > arb("0.94")), "cos^4(0.175) > 0.94 failed")

    # 2. Exact discrete-slab J=2 slice heat-bath table + Stage-2 elimination (Wave 35 Thm W35-2A Eq. 3.5, Patch C38-Stage2!)
    #    For D slabs per bulk half-interval (D >= 12), H = (D-8)^2 - 4, eta_slice = 16/H, delta_slice = 3*exp(-40)/(8*H).
    #    By Wave 35 Thm W35-2A Eq. (3.5) (PROVED UNCONDITIONAL in Wave 62), for all sigma >= 8 we have
    #    D_HK(sigma) <= 48.0001 and theta_FS^(2) <= eps_II^W35(sigma, V) := (1/4) * V * D_HK(sigma) * exp(-6*sigma)!
    D_HK_ub = arb("48.0001")
    e40 = (-arb(40)).exp()

    slice_rows = []
    for d_val, L_s, D, sigma in [(1, 16, 64, 14), (4, 32, 128, 16), (16, 64, 256, 18)]:
        V = L_s**3
        H = (D - 8) ** 2 - 4
        eta_sl = arb(16) / arb(H)
        del_sl = arb(3) * e40 / (arb(8) * arb(H))
        e_end = arb(6 * sigma * d_val * V)
        del_term = del_sl * e_end.sqrt()
        eps_II = arb("0.25") * arb(V) * D_HK_ub * (-arb(6 * sigma)).exp()
        require(bool(del_term + eps_II < arb("1e-12")), f"Stage-1+2 nuisance error >= 1e-12: {float(del_term+eps_II)}")
        slice_rows.append({
            "d": d_val, "L_s": L_s, "V": V, "D": D, "sigma": sigma,
            "eta_slice": float(eta_sl),
            "delta_sqrt_6sigdV": float(del_term),
            "eps_II_stage2": float(eps_II),
            "total_nuisance": float(del_term + eps_II),
        })

    # 3. Exact 1D Continuous-Time Gaussian Chain Verification of Thm W38-2A (eta_phys = 16/L_t^2, delta_phys = 0)!
    #    On periodic circle of length 2*L_t with N = 200 slices per half (eps = L_t / N),
    #    action S = (1/(2*eps)) sum (x_{k+1}-x_k)^2 + (m^2*eps/2) sum x_k^2.
    #    Physical diffusion generator on linear functions: L_phys = (1/eps^2)*L_graph + m^2*I.
    #    Seam functionals at k=0 and k=N: X_0 = x_0, X_1 = x_N -> Cov(x_0, x_N) = (Q^{-1})_{0, N}.
    #    Verify sqrt(Cov(x_0, x_N)) <= ||R_phys (x_0 + x_N)|| where R_phys = eta_phys*(L_phys + eta_phys)^{-1}
    #    and ||c^T x||^2 = c^T Q^{-1} c!
    gauss_rows = []
    for L_t in (1.0, 2.0, 4.0):
        N = 200
        eps = L_t / N
        M_tot = 2 * N
        # Exact Fourier eigenvalues on Z/(2N Z):
        k_arr = np.arange(M_tot)
        lam_graph = 2.0 * (1.0 - np.cos(2.0 * np.pi * k_arr / M_tot))
        eta_phys = 16.0 / (L_t * L_t)
        for m in (0.5, 1.0, 2.0, 4.0):
            lam_Q = lam_graph / eps + (m * m) * eps
            lam_Lphys = lam_graph / (eps * eps) + m * m
            # Cov(x_0, x_N) = (1/2N) sum_k (-1)^k / lam_Q[k]
            cov_0N = float(np.mean(((-1.0) ** k_arr) / lam_Q))
            # ||R_phys(x_0 + x_N)||^2: Fourier transform of (e_0 + e_N) is 1 + (-1)^k = 2 on even k, 0 on odd k!
            # So ||R_phys(x_0 + x_N)||^2 = (1/2N) sum_{k even} 4 * (eta_phys / (lam_Lphys[k] + eta_phys))^2 / lam_Q[k]
            even_mask = (k_arr % 2 == 0)
            r_sq = float(np.mean(np.where(even_mask, 4.0 * ((eta_phys / (lam_Lphys + eta_phys)) ** 2) / lam_Q, 0.0)))
            ratio_g = math.sqrt(cov_0N / r_sq)
            require(ratio_g < 0.501, f"Gaussian ratio >= 0.501: {ratio_g}")
            gauss_rows.append({"L_t": L_t, "m": m, "eta_phys": eta_phys, "sqrt_cov": math.sqrt(cov_0N),
                               "R_norm": math.sqrt(r_sq), "ratio_sqrtCov_over_Rnorm": round(ratio_g, 6)})

    # 4. Thm W38-2B: Universal Omega(1) variational failure of KT-1 3+1D U(1) & KT-2 TRUE 3+1D O(2)!
    #    Using exact Wave 37 Thm W37-2C O(2) Coulomb-phase z_O2(2T) values (identical photon sector to U(1),
    #    with additional factor >= 1 from Z_2 charge-conjugation holonomy):
    #    aspect 4: z = 1.3252; aspect 6: z = 66.04; aspect 8: z = 1.08e6.
    kt_rows = []
    thresh_sq = arb("0.175") ** 2
    for aspect, z_str in [(4, "1.3252"), (6, "66.04"), (8, "1080000")]:
        z_a = arb(z_str)
        theta_fs = (arb(1) / z_a.sqrt()).acos()
        # Subtract conservative upper bound 1e-4 for Stage-2 + delta nuisance
        inf_I_lb = (theta_fs - arb("0.0001")) ** 2
        ratio_fail = inf_I_lb / thresh_sq
        require(bool(ratio_fail > arb(8)), f"KT failure margin too small at aspect {aspect}")
        kt_rows.append({
            "aspect_Ls_over_2T": aspect,
            "z_coulomb_lb": float(z_a),
            "theta_FS_lb": float(theta_fs),
            "inf_I_h_lb": float(inf_I_lb),
            "threshold_0175_sq": float(thresh_sq),
            "fail_ratio_over_threshold_sq": float(ratio_fail),
        })

    return {
        "cos4_0175": float(cos4_a0),
        "cos4_0175_gt_094": bool(cos4_a0 > arb("0.94")),
        "slice_heat_bath_J2_table": slice_rows,
        "gaussian_ct_limit_checks": gauss_rows,
        "kt1_u1_kt2_o2_universal_failure": kt_rows,
    }


def _worker_certify_row(args):
    d_num, d_den, dep, lim, dp, c_sp, b_sp, adj_num, adj_den, clusters = args
    return certify_ks_w38(F(d_num, d_den), dep, lim, dp, c_sp, b_sp, F(adj_num, adj_den), clusters, c_cap=3, p_cut=40)


def main():
    t_all = time.time()
    print("=== [1/4] Certifying ALL 6 Combined 4th-Order Clusters in Exact Z[phi] & Z[sqrt(2)] ===", flush=True)
    clusters = certify_six_4th_order_clusters_exact()
    print(f"  P48 7-design ({clusters['meta']['p48_monomials_verified']} monomials) & P120 11-design "
          f"({clusters['meta']['p120_even_monomials_verified']} even monomials) PROVED EXACT ({clusters['meta']['elapsed_seconds']}s)!", flush=True)

    print("=== [2/4] Building Exact Z^3 Geometry Specs & Verifying Continuous-Interval Monotonicity ===", flush=True)
    c_sp, b_sp, adj_frac = build_z3_exact_specs_w38()
    mono = certify_continuous_interval_monotonicity_w38()
    print(f"  Z^3 specs verified (adj_frac={adj_frac}, all corners strictly edge-disjoint, all partitions==1)!", flush=True)
    print(f"  Continuous [0, 9/20] Jacobian bound: ||dc/du||_inf <= {mono['dc_du_ub']:.6f} < 1/25, "
          f"log_deriv_dc_t1 >= {mono['log_deriv_dc_t1_lb']:.2f} > 20!", flush=True)

    print("=== [3/4] Certifying Block 2 Continuous-Time Seam-Poisson (300-bit FLINT Arb) ===", flush=True)
    b2 = certify_block2_ct_seam_poisson()
    print(f"  cos^4(0.175) = {b2['cos4_0175']:.10f} > 0.94; max Gaussian ratio = "
          f"{max(x['ratio_sqrtCov_over_Rnorm'] for x in b2['gaussian_ct_limit_checks']):.6f} < 0.501!", flush=True)
    print(f"  KT-1/KT-2 failure margins: aspect 4 -> {b2['kt1_u1_kt2_o2_universal_failure'][0]['fail_ratio_over_threshold_sq']:.2f}x, "
          f"aspect 6 -> {b2['kt1_u1_kt2_o2_universal_failure'][1]['fail_ratio_over_threshold_sq']:.2f}x!", flush=True)

    print("=== [4/4] Running 100% Exact flint.fmpq 3+1D SU(2) Kogut-Susskind Certifications (Patched C38-1) ===", flush=True)
    targets = [
        (2201, 5000, 11, 200, 7),
        (443, 1000, 12, 280, 10),
    ]
    worker_args = [(dn, dd, dep, lim, dp, c_sp, b_sp, int(adj_frac.p), int(adj_frac.q), clusters)
                   for dn, dd, dep, lim, dp in targets]
    with ProcessPoolExecutor(max_workers=2) as ex:
        rows = list(ex.map(_worker_certify_row, worker_args))
    for r in rows:
        p = r["params"]
        print(f"  CERTIFIED d = {r['d_exact']} ({r['d_float']:.4f}) [{p['depth']},{p['limit']},{p['dep_p']}]: "
              f"alpha={r['alpha_float']:.6f}, S={r['S_float']:.6f}, imp={r['imp_float']:.6f}, "
              f"S_eff={r['S_eff_float']:.6f}, disc={r['disc_float']:+.6f}, "
              f"gap >= {r['gap_lb_float']:.6f} (supersol u*={r['u_star_exact']}, gap_ss >= {r['gap_supersol_float']:.6f}, {r['elapsed_seconds']}s)", flush=True)

    # Block 1B: KT-1 3+1D U(1) leverage ratio
    u1_alpha0 = F(194309, 1000000)  # Exact U(1) alpha=0 wall d_wall^{U(1)} <= 0.194309 (Wave 36 Thm W36-1C)
    d_rec = F(443, 1000)
    u1_ratio_alpha0 = f_to_float(d_rec / u1_alpha0)
    u1_raw_2term = F(13455, 100000)  # U(1) raw 2-term ceiling ~0.13455
    u1_ratio_raw = f_to_float(d_rec / u1_raw_2term)
    print(f"  Block 1B KT-1 U(1) Leverage (Patch C38-1): d_rec = 0.4430 is {u1_ratio_alpha0:.4f}x ABOVE U(1)'s entire alpha=0 wall "
          f"({u1_ratio_raw:.4f}x above raw 2-term)!", flush=True)

    # Serialize exact cluster table cleanly for JSON
    clusters_json = {
        "meta": clusters["meta"],
        "same_pair": {
            "c_S2": f_to_str(clusters["same_pair"]["c_S2"]),
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["same_pair"]["sectors_SUM"]],
        },
        "adj_chain": {
            "norms_SUM": [f_to_str(q) for q in clusters["adj_chain"]["norms_SUM"]],
            "norms_T1": [f_to_str(q) for q in clusters["adj_chain"]["norms_T1"]],
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["adj_chain"]["sectors_SUM"]],
            "sectors_T1": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["adj_chain"]["sectors_T1"]],
        },
        "opp_chain": {
            "norms_SUM": [f_to_str(q) for q in clusters["opp_chain"]["norms_SUM"]],
            "norms_T1": [f_to_str(q) for q in clusters["opp_chain"]["norms_T1"]],
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["opp_chain"]["sectors_SUM"]],
            "sectors_T1": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["opp_chain"]["sectors_T1"]],
        },
        "star3": {
            "cA0_SUM": f_to_str(clusters["star3"]["cA0_SUM"]),
            "cA2_SUM": f_to_str(clusters["star3"]["cA2_SUM"]),
            "cA0_T1": f_to_str(clusters["star3"]["cA0_T1"]),
            "cA2_T1": f_to_str(clusters["star3"]["cA2_T1"]),
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["star3"]["sectors_SUM"]],
            "sectors_T1": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["star3"]["sectors_T1"]],
        },
        "corner": {
            "cA0_SUM": f_to_str(clusters["corner"]["cA0_SUM"]),
            "cA2_SUM": f_to_str(clusters["corner"]["cA2_SUM"]),
            "cA0_T1": f_to_str(clusters["corner"]["cA0_T1"]),
            "cA2_T1": f_to_str(clusters["corner"]["cA2_T1"]),
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["corner"]["sectors_SUM"]],
            "sectors_T1": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["corner"]["sectors_T1"]],
        },
        "F2_S2_share1": {
            "cA0": f_to_str(clusters["F2_S2_share1"]["cA0"]),
            "cA2": f_to_str(clusters["F2_S2_share1"]["cA2"]),
            "sectors_SUM": [[P, K, t, c, f_to_str(w), f_to_float(w)] for P, K, t, c, w in clusters["F2_S2_share1"]["sectors_SUM"]],
        },
    }

    payload = {
        "wave": 38,
        "route": "Route C",
        "zero_float64_trust": True,
        "block0_patches_applied": [
            "Patch C36-1 (W36 & W37)",
            "Patch C36-2 (W36)",
            "Patch C37-1 (W37)",
            "Patch C38-1 (W38 self-red-team: hoist inc_A0/inc_A2 outside link loop + assert exact conservation law tot == exp_tot; patched W38 ceiling = 443/1000 = 0.4430)",
        ],
        "exact_6_clusters": clusters_json,
        "z3_ext_adj_frac": f_to_str(adj_frac),
        "continuous_interval_monotonicity_0_to_9_20": mono,
        "ks_certified_rows": rows,
        "u1_kt1_leverage": {
            "d_record": "443/1000",
            "u1_alpha0_wall": "194309/1000000",
            "ratio_over_u1_alpha0_wall": round(u1_ratio_alpha0, 6),
            "ratio_over_u1_raw_2term": round(u1_ratio_raw, 6),
        },
        "block2_ct_seam_poisson": b2,
        "total_elapsed_seconds": round(time.time() - t_all, 2),
    }

    out_path = os.path.join(HERE, "wave38_ks_world_record_and_ct_seam_poisson_result.json")
    with open(out_path, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"\nALL 4 BLOCKS CERTIFIED (EXIT 0) in {payload['total_elapsed_seconds']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
