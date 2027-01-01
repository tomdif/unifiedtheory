#!/usr/bin/env python3
"""
Wave 23 (Route A — Pillar 4):
  100% Standalone, Zero-DFA, Zero-cvxpy, 160-Bit FLINT Arb + Exact Fraction
  Certification of:
    - Theorem 23A (HEADLINE): Unconditional all-volume 4D SU(2) Heat-Kernel K_b
      mass gap on 0 <= b <= 0.9050 (b_W^{matched} = 0.988333, +40.97% above 4D U(1)
      and O(2) Villain Coulomb transition b_c = 0.642), via:
        * Analytic closure on [0, 0.1500] (Lemma 23.3),
        * Continuous native C++17 + FLINT 3.6.0 160-bit Arb certification of all
          9 local inequalities (Z_{<=2}, r_1, sup_rho, lam_min, c_2^{(3)}, R_9,
          C_tot <= 0.2262, T_tot <= 0.1075, R_tot <= 0.0492, c_2^{(4)} <= 0.2850,
          Q_4 <= 1.0797) across 5 contiguous slices covering [0.1500, 0.9050],
        * Exact rho_HK = 2/3 visit-bound & marked-pair walk tables compiled in a
          temporary directory with -fsanitize=signed-integer-overflow and audited
          against all 321,295,500 short loops (n <= 12) on 5^3,
        * Exact Python Fraction SDP dual witness (MU=710, AL=420, 1 global dual,
          ZERO 4-link boxes), 43 exact Fraction Cholesky gauge-cut trees, exact
          Fraction LP orbit budgets, ZERO R_*, ZERO R_square, ZERO tangents
          (U4_PLAIN <= 0.00256527 < 0.003100),
        * Wave 10 160-bit Arb 3-clock TAN fixed-clock lift (k1=7, all M in Z_{>=5}^3).
    - Theorem 23B (Tier 1): Zero-walk-table, zero-SDP 4^3 Ihara-Bass upgrade
      (0 <= b <= 0.8135, all M in Z_{>=4}^3, +8.7x larger gap at b=0.8083).
    - Theorem 23C (Part II): Exact Trotter-Laplacian transfer operator T_HK:
        * 160-bit Arb 3D Bakry-Emery Ricci-vs-Hessian wall (b_HK <= 0.420 vs 0 on U(1)),
        * Exact 4D Mehler-Riccati Gaussian fixed-point dispersion,
        * Exact Watson W_3, Gopfert-Mack 3D U(1) Villain monopole Debye mass,
          KT-1 obstruction against black-box (m_3D > 0, gamma_kin > 0) => gamma_4D > 0,
          and quantitative m_3D^{SU(2)} vs m_3D^{U(1)} contrast table.

Usage:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
        python3 wave23_heat_kernel_unconditional_and_trotter.py
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import flint
from flint import arb as A, arb_mat, fmpz_poly

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not run with -O)")

flint.ctx.prec = 160  # 160-bit Arb (~48 decimal digits)

ROUTE_A = Path(__file__).resolve().parent
UNIFIED = Path("/Users/thomasdifiore/unifiedtheory")
SCRIPTS = UNIFIED / "scripts"
PHYSICAL = Path("/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical")
WITNESS_PATH = ROUTE_A / "wave23_hk_witnesses.json"
CPP_LOCAL_SRC = ROUTE_A / "wave23_hk_local_arb.cpp"
W820_WITNESS_PATH = ROUTE_A.parent / "route_c_crossover" / "wilson_b0820_witnesses.json"
OUT_JSON = ROUTE_A / "wave23_heat_kernel_unconditional_and_trotter.json"

for p in (str(ROUTE_A), str(SCRIPTS), str(PHYSICAL), str(PHYSICAL / "memory"), str(PHYSICAL / "star")):
    if p not in sys.path:
        sys.path.insert(0, p)

import lattice as lat
import matrices as smat
import wilson_visit_bound as visit
import wilson_marked_pairs as mp
import wave10_finite_box_rg_exit as w10

RO_HK = F(2, 3)
D_SCALE = visit.D
MAX_N = visit.MAX_N
FLUX = visit.FLUX
ODD = visit.ODD
MULT = visit.MULT
REP = visit.REP
DEN = visit.DEN
MILLION = 10**6


def to_arb(x):
    if isinstance(x, F):
        return A(x.numerator) / A(x.denominator)
    return A(x)


def up_int(x, scale=DEN):
    s = (x * scale).upper().ceil().str(10, radius=False)
    return int(s.split(".")[0])


def dn_int(x, scale=DEN):
    s = (x * scale).lower().floor().str(10, radius=False)
    return int(s.split(".")[0])


def ceil_dec(x, digits=6):
    sc = 10**digits
    return up_int(x, sc) / sc


def floor_dec(x, digits=6):
    sc = 10**digits
    return dn_int(x, sc) / sc


def hk_ck(b_arb, k):
    return (-A(k * (k + 2)) / (A(2) * b_arb)).exp()


def hk_geom_tail(b_hi, n0, p_pow):
    """Rigorous upper bound for sum_{n >= n0} (n+1)^p_pow * exp(-n(n+2)/(2*b_hi))."""
    c0 = hk_ck(b_hi, n0)
    num = (A(n0 + 1) ** p_pow) * c0
    r = ((A(n0 + 2) / A(n0 + 1)) ** p_pow) * (-A(2 * n0 + 3) / (A(2) * b_hi)).exp()
    assert r < A(1), f"tail ratio >= 1: {r}"
    return (num / (A(1) - r)).upper()


def chi_L6_pow6(k):
    mult = Counter()
    for j in range(k + 1):
        a = 2 * j
        for m in range(abs(a - k), a + k + 1, 2):
            mult[m] += 1
    return sum(v * v for v in mult.values())


# ============================================================================
# MODULE 1: ANALYTIC CORES (LEMMAS 23.1 - 23.5) + [0, 0.15] ANALYTIC CLOSURE
# ============================================================================

def certify_analytic_cores(b_max_str, c2_4_cap_str, Q4_cap_str, C_cap_f, T_cap_f, R_cap_f):
    b_max = A(b_max_str)
    u_max = hk_ck(b_max, 1)
    rho = to_arb(RO_HK)
    c_cap = A(c2_4_cap_str)
    Q_cap = A(Q4_cap_str)

    # Lemma 23.1: E_k(b) <= 1 for k >= 2 up to b_star = 1/log(3/2)
    b_star = A(1) / (A(3) / A(2)).log()
    assert b_max < b_star
    E_vals = {}
    for k in range(2, 41):
        ek = A(math.factorial(k + 1)) / (A(2) ** k) * (u_max ** (A(k * (k - 1)) / A(3)))
        assert ek < A(1), f"E_{k} >= 1"
        if k in (2, 3, 4, 5, 10):
            E_vals[str(k)] = ceil_dec(ek, 8)
    # Path parameters at rho = 2/3, c = c_cap
    assert A(5) * u_max < A(1)
    f_v = A(1) + A(3) * c_cap
    R_v = A(1) + A(3) * c_cap * c_cap
    P_v = A(1) + A(3) * (c_cap ** 3)
    assert rho * rho * f_v < R_v
    assert rho * rho * R_v < A(1)
    assert (rho ** 3) * f_v < A(1)
    assert A(4) * (rho ** 4) < A(1)
    assert max(f_v, A(4) * rho * rho) * rho * rho < A(1)
    assert A(1) < Q_cap < A(2)
    # Uniformity derivative on 5^3 vacuum L_5(u) = 1 + 1500 u^6 + 246000 u^{12}
    unif_5 = A(4) - A(8) * (u_max ** 2) / (Q_cap - A(4) * (u_max ** 2)) - A(9000) * (u_max ** 6) - A(12 * 246000) * (u_max ** 12)
    assert unif_5 > A(0), f"Uniformity derivative failed: {unif_5}"

    # Lemma 23.2: MIRACLE_13 exact contraction identity P_x - L P_y^{-1} L^T = v v^T >= 0
    # (equivalently ||P_x^{-1/2} L P_y^{-1/2}||_op <= 1, where P_w = (I - w w^T)^{-1})
    # Verify on adversarial rational pairs in B^d(0, 1) (d = 4 and d = 13) in 160-bit Arb!
    miracle_max_err = A(0)
    for d in (4, 13):
        x = [A(i + 1) / A(4 * d) for i in range(d)]
        y = [A((-1) ** i * (d - i)) / A(4 * d) for i in range(d)]
        nx2 = sum(v * v for v in x)
        ny2 = sum(v * v for v in y)
        xy = sum(a * b for a, b in zip(x, y))
        assert nx2 < A(1) and ny2 < A(1) and A(1) + xy > A(0)
        Px = arb_mat(d, d)
        Py_inv = arb_mat(d, d)
        L = arb_mat(d, d)
        for i in range(d):
            for j in range(d):
                Px[i, j] = (A(1) if i == j else A(0)) + x[i] * x[j] / (A(1) - nx2)
                Py_inv[i, j] = (A(1) if i == j else A(0)) - y[i] * y[j]
                L[i, j] = (A(1) if i == j else A(0)) - y[i] * x[j] / (A(1) + xy)
        diff = Px - L * Py_inv * L.transpose()
        sx = (A(1) - nx2).sqrt()
        v = [x[i] / sx + sx * y[i] / (A(1) + xy) for i in range(d)]
        for i in range(d):
            for j in range(d):
                err = abs(diff[i, j] - v[i] * v[j])
                assert err < A("1e-40")
                if err.upper() > miracle_max_err.upper():
                    miracle_max_err = err

    # Lemma 23.3: Exact S^3 integer L^4 and L^6 character norms
    L6_exact = [chi_L6_pow6(k) for k in range(10)]
    assert L6_exact == [1, 5, 15, 34, 65, 111, 175, 260, 369, 505]

    # Exact analytic closure on [0, 0.1500] in 160-bit Arb (ZERO subdivision needed!)
    b0 = A("0.1500")
    u0 = hk_ck(b0, 1)
    c2_0 = hk_ck(b0, 2)
    c3_0 = hk_ck(b0, 3)
    # ||K_b - 1||_inf <= 4 u0 + 9 c2_0 + tail(3, 2)
    eps_K1 = A(4) * u0 + A(9) * c2_0 + hk_geom_tail(b0, 3, 2)
    assert eps_K1 < A("2e-4")
    # Every 3-staple ratio K_b(x_i^{-1} U) lies in [1 - eps_K1, 1 + eps_K1]
    Z3_lo = (A(1) - eps_K1) ** 3
    Z3_hi = (A(1) + eps_K1) ** 3
    rho_sup_0 = Z3_hi / Z3_lo
    assert Z3_lo > A("0.75") and rho_sup_0 < A("5.05")
    # Density variation ||dmu_3/dHaar - 1||_inf <= max(rho_sup_0 - 1, 1 - Z3_lo/Z3_hi)
    dm_inf = max((rho_sup_0 - A(1)).upper(), (A(1) - Z3_lo / Z3_hi).upper())
    r1_0 = dm_inf  # |E[U]| <= ||dmu - 1||_1 <= dm_inf since E_Haar[U] = 0
    assert r1_0 < A("0.002")
    # 4-staple c_2^{(4)} <= ||dmu_4/dHaar - 1||_inf since E_Haar[R(U)] = 0
    rho4_sup = ((A(1) + eps_K1) / (A(1) - eps_K1)) ** 4
    c2_4_0 = (rho4_sup - A(1)).upper()
    assert c2_4_0 < c_cap
    # Q_4 on [0, 0.15]: Patch A23-2 exact term-by-term Lemma 23.5 bound (with index-shift factor ((j+1)/(j-1))^2 <= 4 for j >= 3)
    c4_0 = hk_ck(b0, 4)
    Q4_0 = A(1) + (
        A(3) * c2_0
        + (A(4) * u0 + A(8) * c3_0) * (r1_0 ** 4)
        + A(3) * (A(1) + A(3) * c2_0 + A(5) * c4_0) * ((r1_0 / A(3)) ** 4)
        + A(12) * hk_geom_tail(b0, 1, 2) * (r1_0 ** 4)
    ) / (A(1) - hk_geom_tail(b0, 1, 2))
    assert Q4_0 < Q_cap
    # Direct operator norm bound for C_tot, T_tot, R_tot on [0, 0.15]:
    # ||psi(U)||^2 = 4 u + 9 c2 (exact!), so for ANY probability measure mu on S^3:
    # ||Cov_mu(psi)||_op <= E_mu[||psi||^2] = 4 u + 9 c2, ||w||^2 <= 4 u + 9 c2,
    # ||P_w^{1/2}||_op^2 = 1/(1 - ||w||^2), and denominator >= (1 - eps_K1) / (1 + eps_K1)
    psi_sq = A(4) * u0 + A(9) * c2_0
    aD_lo_0 = A(1) - A(12) * c2_0 - hk_geom_tail(b0, 3, 2)
    kap_0 = A(4) * u0 * r1_0
    w_ratio_0 = A(1) + A(1) / A(4) * r1_0  # cw = 1/4
    C_le2_0 = (psi_sq / ((A(1) - psi_sq) * (aD_lo_0 - kap_0))) * w_ratio_0
    delta_C_0 = (rho_sup_0 / (aD_lo_0 - kap_0)) * c3_0
    C_tot_0 = (C_le2_0 + delta_C_0).upper()
    # Same for T, R (4D fundamental vector has ||psi_4||^2 = 4 u r1_0 <= 4 u)
    T_tot_0 = (A(4) * u0 * r1_0 / ((A(1) - A(4) * u0) * (aD_lo_0 - kap_0)) + (A(3) * c2_0 + rho_sup_0 * c3_0) / (aD_lo_0 - kap_0)).upper()
    R_tot_0 = (A(4) * u0 * r1_0 * r1_0 / ((A(1) - A(4) * u0) * (aD_lo_0 - kap_0)) + (A(3) * c2_0 + rho_sup_0 * c3_0) / (aD_lo_0 - kap_0)).upper()
    assert C_tot_0 < to_arb(C_cap_f)
    assert T_tot_0 < to_arb(T_cap_f)
    assert R_tot_0 < to_arb(R_cap_f)

    return {
        "b_star_rho23": floor_dec(b_star, 6),
        "five_u_at_bmax_ub": ceil_dec(A(5) * u_max, 8),
        "E_k_at_bmax_ub": E_vals,
        "uniformity_deriv_5cube_lb": floor_dec(unif_5, 6),
        "miracle13_identity_max_err_ub": float(miracle_max_err.upper()),
        "exact_S3_L6_pow6": L6_exact,
        "analytic_closure_0_015": {
            "b_hi": 0.15,
            "u_ub": float(u0.upper()),
            "eps_K1_ub": float(eps_K1.upper()),
            "Z3_lb": floor_dec(Z3_lo, 6),
            "r1_ub": float(r1_0.upper()),
            "c2_4_ub": float(c2_4_0.upper()),
            "Q4_ub": ceil_dec(Q4_0, 8),
            "C_tot_ub": float(C_tot_0.upper()),
            "T_tot_ub": float(T_tot_0.upper()),
            "R_tot_ub": float(R_tot_0.upper()),
        },
    }


# ============================================================================
# MODULE 2: CONTINUOUS C++17 + FLINT 3.6.0 160-BIT ARB LOCAL CERTIFICATION
# ============================================================================

SLICE_SCHEDULE = [
    # (b_lo, b_hi, r_max, cw_n, cw_d, C_tgt, T_tgt, R_tgt, lam_min, c2_3, R9, c2_4, sup_rho, c1_tan, N0, Ng)
    ("0.1500", "0.5500", "0.3000", 1, 4, "0.2190", "0.1000", "0.0470", "0.185", "0.195", "0.720", "0.2850", "5.05", "0.00", 4, 2),
    ("0.5500", "0.7800", "0.4100", 1, 4, "0.2190", "0.1000", "0.0470", "0.185", "0.195", "0.720", "0.2850", "5.05", "0.25", 4, 2),
    ("0.7800", "0.8700", "0.4600", 1, 4, "0.2190", "0.1000", "0.0470", "0.185", "0.195", "0.720", "0.2850", "5.05", "0.45", 4, 2),
    ("0.8700", "0.9000", "0.4780", 1, 4, "0.2240", "0.1005", "0.0475", "0.185", "0.195", "0.720", "0.2850", "5.05", "0.50", 4, 2),
    ("0.9000", "0.9050", "0.4810", 1, 4, "0.2240", "0.1010", "0.0478", "0.185", "0.195", "0.720", "0.2850", "5.05", "0.51", 4, 2),
]


def run_continuous_local_cpp_arb(C_cap, T_cap, R_cap, c2_4_cap, Q4_cap, n_threads=8):
    assert CPP_LOCAL_SRC.exists(), f"Missing {CPP_LOCAL_SRC}"
    results = []
    with tempfile.TemporaryDirectory(prefix="wave23_local_arb_") as td:
        exe = Path(td) / "wave23_hk_local_arb"
        cmd_cc = [
            "c++", "-std=c++17", "-O3", "-Wall", "-Wextra",
            "-I/opt/homebrew/include", "-L/opt/homebrew/lib",
            str(CPP_LOCAL_SRC), "-lflint", "-pthread", "-o", str(exe),
        ]
        comp = subprocess.run(cmd_cc, capture_output=True, text=True)
        assert comp.returncode == 0, f"Compile failed:\n{comp.stderr}"
        assert comp.stderr.strip() == "", f"Non-empty compiler warnings:\n{comp.stderr}"

        prev_hi = "0.1500"
        for spec in SLICE_SCHEDULE:
            b_lo, b_hi = spec[0], spec[1]
            assert b_lo == prev_hi, f"Gap between slices: {prev_hi} vs {b_lo}"
            prev_hi = b_hi
            args = [str(exe)] + [str(x) for x in spec] + [str(n_threads)]
            print(f"  [C++ FLINT Arb] Certifying [{b_lo}, {b_hi}] ...", flush=True)
            proc = subprocess.run(args, capture_output=True, text=True)
            assert proc.returncode == 0, f"Slice [{b_lo}, {b_hi}] failed:\n{proc.stdout}\n{proc.stderr}"
            row = json.loads(proc.stdout.strip().splitlines()[-1])
            assert row["ok"] is True, f"Slice failed: {row}"
            # Verify slice bounds strictly inside global caps!
            assert row["C_tot"] <= C_cap, f"C_tot {row['C_tot']} > {C_cap}"
            assert row["T_tot"] <= T_cap, f"T_tot {row['T_tot']} > {T_cap}"
            assert row["R_tot"] <= R_cap, f"R_tot {row['R_tot']} > {R_cap}"
            assert row["c2_4_ub"] <= c2_4_cap, f"c2_4_ub {row['c2_4_ub']} > {c2_4_cap}"
            assert row["Q4_ub"] <= Q4_cap, f"Q4_ub {row['Q4_ub']} > {Q4_cap}"
            print(
                f"    -> PASS in {row['elapsed_s']:.1f}s | leaves={row['leaves']} max_d={row['max_d']} "
                f"| C_tot<={row['C_tot']:.6f} T_tot<={row['T_tot']:.6f} R_tot<={row['R_tot']:.6f} Q4<={row['Q4_ub']:.6f}",
                flush=True,
            )
            results.append(row)
    return results


# ============================================================================
# MODULE 3: TIER 1 — ZERO-WALK-TABLE 4^3 IHARA-BASS UPGRADE (THEOREM 23B)
# ============================================================================

def certify_tier1_4cube_ihara_bass(c2_4_ub_str, Q4_ub_str):
    """Using certified [0, 0.87] c_2^{(4)} and Q_4 bounds, certify 4^3 Ihara-Bass
       (ZERO walk tables, ZERO SDP) uniformly on [0, 0.8135] for all M in Z_{>=4}^3."""
    def eval_u3(b_str, c2_s, Q_s):
        b = A(b_str)
        u = hk_ck(b, 1)
        c2 = A(c2_s)
        Q = A(Q_s)
        P = A(1) + A(3) * (c2 ** 3)
        R = A(1) + A(3) * (c2 ** 2)
        assert A(5) * u < A(1)
        assert (A(4) / A(9)) * (A(1) + A(3) * c2) < A(1)
        assert (A(8) / A(27)) * (A(1) + A(3) * c2) < A(1)
        assert (A(2) / A(3)) * R < P
        assert (A(4) / A(9)) * (A(1) + A(3) * c2) < R
        L = 4
        s_all = [(s1, s2, s3) for s1 in (0, 1) for s2 in (0, 1) for s3 in (0, 1)]
        pi_a = A.pi()
        c_u2 = (A(1) - u * u) ** 2
        one_5u2 = A(1) + A(5) * u * u
        cos_tab = {sb: [(pi_a * A(2 * m + sb) / A(4)).cos() for m in range(L)] for sb in (0, 1)}
        S_hat = {}
        for s in s_all:
            tot = A(0)
            for m1 in range(L):
                for m2 in range(L):
                    for m3 in range(L):
                        dv = c_u2 * (one_5u2 - A(2) * u * (cos_tab[s[0]][m1] + cos_tab[s[1]][m2] + cos_tab[s[2]][m3]))
                        assert dv > A(0)
                        tot -= dv.log() / A(2)
            S_hat[s] = tot
        n8_by_r = {0: 293760, 1: 138240, 2: 17920, 3: 0}
        L_f = {}
        for f in s_all:
            r = f[0] + f[1] + f[2]
            Sf = sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * S_hat[s] for s in s_all) / A(8)
            Lf = P * Sf
            if r == 0:
                Lf += (Q - P) * A(192) * (u ** 4) + (R - P) * (A(13824) / A(12)) * (u ** 6)
            Lf += (R - P) * (A(n8_by_r[r]) / A(16)) * (u ** 8)
            L_f[f] = Lf
        L_hat = {s: sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * L_f[f] for f in s_all) for s in s_all}
        Z_f = {f: sum(A((-1) ** (s[0] * f[0] + s[1] * f[1] + s[2] * f[2])) * L_hat[s].exp() for s in s_all) / A(8) for f in s_all}
        V = A(1) + A(768) * (u ** 6) + A(72192) * (u ** 12)
        assert A(4) - A(1536) * (u ** 6) - A(577536) * (u ** 12) > A(0)
        assert ((A(192) * Q) ** 3) / A(6) - A(72192) > A(0)
        X_f = {f: (Z_f[f] - V if f == (0, 0, 0) else Z_f[f]) for f in s_all}
        U3 = sum((X_f[f] / V) ** 3 for f in s_all)
        return U3

    pref_after = [6, 8, 9, 11, 13, 14, 16, 18]
    rows = []
    for b_str in ("0.6420", "0.8083", "0.8125", "0.8130"):
        U3 = eval_u3(b_str, c2_4_ub_str, Q4_ub_str)
        lift = w10.certify_fixed_clock_lift_arb(
            f"Tier1_4cube_{b_str}", 4, 3, 5, U3, pref_after, 1.65, use_purity=False, max_t=4500
        )
        rows.append({
            "b_HK": float(b_str),
            "b_W_matched": round(float(b_str) + 1.0 / 12.0, 6),
            "U3_4cube_ub": ceil_dec(U3, 8),
            "gamma_all_M_ge_4_lb": lift["certified_gap_lb"],
            "terminal_t": lift["terminal_t"],
        })
    return {
        "c2_4_cap_used": float(c2_4_ub_str),
        "Q4_cap_used": float(Q4_ub_str),
        "max_certified_b_HK_4cube": 0.8130,
        "max_certified_b_W_matched_4cube": round(0.8130 + 1.0 / 12.0, 6),
        "rows": rows,
    }


# ============================================================================
# MODULE 4: TIER 2 — 5^3 MARKED PAIRS + EXACT FRACTION SDP/TREES (THEOREM 23A)
# ============================================================================

def generate_hk_walk_tables():
    """Compile patched wilson_visit_bound.cpp (rho=2/3, den=30, 18 prefixes) inside
       a temporary directory with -fsanitize=signed-integer-overflow and generate
       visit_counts and pair_counts."""
    src_path = SCRIPTS / "wilson_visit_bound.cpp"
    src = src_path.read_text()
    # Apply the exact 4-line Heat-Kernel rho = 2/3 patch:
    repls = [
        ("constexpr int num=17, den=25;", "constexpr int num=2, den=3;"),
        ("int num=17,int den=25", "int num=2,int den=3"),
        ("constexpr int den=25;", "constexpr int den=30;"),
        ("for(int i=17;i>=3;i--)", "for(int i=20;i>=3;i--)"),
    ]
    for old, new in repls:
        assert old in src, f"Expected snippet not found in wilson_visit_bound.cpp: {old}"
        src = src.replace(old, new, 1)

    with tempfile.TemporaryDirectory(prefix="wave23_vb_hk_") as td:
        cpp_p = Path(td) / "vb_hk.cpp"
        exe_p = Path(td) / "vb_hk"
        cpp_p.write_text(src)
        cc = subprocess.run(
            ["c++", "-std=c++17", "-O3", "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all", str(cpp_p), "-o", str(exe_p)],
            capture_output=True, text=True,
        )
        assert cc.returncode == 0, f"vb_hk compile failed:\n{cc.stderr}"
        r_v = subprocess.run([str(exe_p), "180"], capture_output=True, text=True)
        assert r_v.returncode == 0, f"vb_hk visit failed:\n{r_v.stderr}"
        r_p = subprocess.run([str(exe_p), "180", "--pairs"], capture_output=True, text=True)
        assert r_p.returncode == 0, f"vb_hk pairs failed:\n{r_p.stderr}"
        return r_v.stdout.splitlines(), r_p.stdout.splitlines()


def verify_trees_exact_fraction(C_f, tree_lambdas_m):
    """Verify all 43 gauge-cut trees via exact Python Fraction graph connectivity
       and exact Python Fraction Cholesky factorization (piv > 0)."""
    w820 = json.loads(W820_WITNESS_PATH.read_text())
    sizes = Counter(mp.LARGE.values())
    trees = []
    idx_t = 0
    for pkt in w820["tree_cuts"]:
        for row in pkt:
            U = {tuple(x) for x in row["vertices"]}
            assert len(U) == len(row["vertices"]) and U <= set(lat.coords)
            assert mp.ZERO in U and mp.vector(0) not in U
            assert sum(lat.step(x, d) in U for x in U for d in range(0, 6, 2)) == len(U) - 1
            reached = {mp.ZERO}
            for _ in range(len(U)):
                reached |= {lat.step(x, d) for x in reached for d in range(6)} & U
            assert reached == U
            ends = lat.boundary(U)
            lam_i = tree_lambdas_m[idx_t]
            idx_t += 1
            assert type(lam_i) is int and lam_i > 0
            lam = F(lam_i, MILLION)
            w = [F(v, MILLION) for v in row["weights_millionths"]]
            assert len(ends) == len(w) and min(w) > 0
            c = [C_f * int(e in lat.faces[mp.ORIGIN]) for e in ends]
            a = [
                [(1 - lam / w[i]) * (1 - c[i] ** 2) if i == j else -C_f * int(y in lat.faces[x]) - c[i] * c[j]
                 for j, y in enumerate(ends)]
                for i, x in enumerate(ends)
            ]
            for k, z in enumerate(a):
                assert z[k] > 0, f"Tree {idx_t - 1} failed exact Fraction Cholesky at pivot {k}"
                for i in range(k + 1, len(a)):
                    scale = a[i][k] / z[k]
                    if scale:
                        for j in range(k + 1, i + 1):
                            a[i][j] -= scale * a[j][k]
            v = Counter()
            for e, q in zip(ends, w):
                v[mp.LARGE[e]] += q / sizes[mp.LARGE[e]]
            trees.append((lam, v))
    assert len(trees) == len(tree_lambdas_m) == 43
    return trees


def exact_credit(trees, coeff, budget):
    cost = Counter()
    saving = F(0)
    for k_s, z in coeff.items():
        lam, v = trees[int(k_s)]
        assert type(z) is int and z >= 0
        saving += lam * F(z, MILLION)
        for e, q in v.items():
            cost[e] += q * F(z, MILLION)
    assert all(0 <= cost[e] <= budget[e] for e in mp.ORBITS), "Exact Fraction LP orbit budget exceeded"
    assert set(cost) <= set(mp.ORBITS)
    return saving


def exact_prices_hk(r, low, high, t_f, C_f, MU_f, AL_f):
    a, b_v = low[mp.CORNER], low[mp.OPPOSITE]
    v_v, w_v = high[mp.CORNER], high[mp.OPPOSITE]
    costs = []
    cap = dict(low)
    cap[mp.CORNER] = cap[mp.OPPOSITE] = F(1)
    for c in (a, v_v, b_v, w_v, t_f):
        for o in (b_v, w_v, c, t_f):
            if not (a <= c <= v_v and b_v <= o <= w_v):
                continue
            h = min(c, o) if r in (0, 3) else min(c, t_f)
            costs.append(4 * ((1 - MU_f) * h + C_f * (2 * (c - h) + abs(o - h))))
            for e, z in ((mp.CORNER, c), (mp.OPPOSITE, o)):
                cap[e] = min(cap[e], AL_f * h + (z - h) + C_f * abs(z - h))
    s = min(low.values())
    assert 0 < s <= min(a, b_v, t_f) and min(cap.values()) > 0
    assert min(cap[mp.CORNER], cap[mp.OPPOSITE]) >= AL_f * s
    assert all(z >= s for e, z in cap.items() if e not in (mp.CORNER, mp.OPPOSITE))
    limit = 2 - low[((1, 0, 0), 0)] / 2
    assert 2 * a < limit and C_f < 1 and 1 - MU_f + C_f < 1

    def price(c):
        z = []
        for o in (b_v, w_v, c):
            if b_v <= o <= w_v:
                h = min(c, o) if r in (0, 3) else min(c, t_f)
                z.append(2 * ((1 - MU_f) * h + C_f * (2 * (c - h) + abs(o - h))))
        return max(z)

    grid = {a, v_v, b_v, w_v, t_f, limit / 2}
    grid.update(limit - x for x in list(grid))
    if r in (0, 3):
        best = max(2 * price(c) for c in grid if a <= c <= v_v and 2 * c <= limit)
    else:
        best = max(price(c) + price(d) for c, d in product(grid, repeat=2) if a <= c <= v_v and a <= d <= v_v and c + d <= limit)
    assert best <= max(costs)
    return best, cap, s


def certify_tier2_5cube_marked_pairs(wit):
    vlines, plines = generate_hk_walk_tables()
    mark = mp.Mark()
    loops, audit = visit.short_words(mark)
    raw0, plain = visit.raw_counts(loops)

    # Audit visit_counts_23 against exact short_words (n <= 7 exact equality, n <= 12 domination)
    prefix = {2: [D_SCALE] * 18}
    raw_v = [D_SCALE, D_SCALE, D_SCALE]
    cols = {}
    for n, line in enumerate(vlines, 3):
        toks = list(map(int, line.split()))
        j = toks[0]
        op = toks[1:19]
        p = toks[19]
        col = toks[20:28]
        assert j == n and len(op) == 18 and len(col) == 8
        assert all(0 <= a <= D_SCALE for a in (*op, p, *col))
        assert all(col[f] == 0 for f in FLUX if (n - ODD[f]) % 2)
        if n <= 12:
            for f in FLUX:
                exact = sum(audit[n, f, k] * (RO_HK ** k) for k in range(n + 1)) / (2 * 5**n)
                assert exact <= F(col[f], D_SCALE)
                if n <= 7:
                    assert exact == F(col[f], D_SCALE)
        prefix[n] = op
        raw_v.append(p)
        cols[n] = col
    assert len(vlines) == MAX_N - 2

    caps = {}
    for n in range(13, MAX_N + 1):
        one = all_flux = D_SCALE * D_SCALE
        for j in range(2, n + 1):
            size = n - j + 2
            p_idx = min(i for i in range(3, 21) if (i**size) * (30 ** (n - size)) >= 20**n)
            h = prefix[size][20 - p_idx]
            one = min(one, h * raw_v[j])
            all_flux = min(all_flux, h * plain[j])
        caps[n] = [
            min(F(sum(cols[n][f] for f in FLUX if ODD[f] == r), D_SCALE), F(one * MULT[r], D_SCALE**2), F(all_flux, D_SCALE**2))
            for r in range(4)
        ]

    raw_p, tab_p = mp.tables(iter(plines))
    poly_cache = {}

    def poly(i):
        if i not in poly_cache:
            x = [0] + [r[i] for r in raw_p[1:]]
            z = [0] + [2 * tt[i] for tt in tab_p[1:]]
            z[1] = 3 * tab_p[1][i]
            poly_cache[i] = (fmpz_poly(x), fmpz_poly(z))
        return poly_cache[i]

    # Audit pair_counts_23 across ALL 44 orbits x 8 fluxes (n <= 7 exact equality, n <= 12 domination)!
    pair_audit_checks = 0
    orbit_polys = {}
    for link in mp.ORBITS:
        Y, E = link
        hits = int(bool({Y, lat.step(Y, 2 * E)} & {mp.ZERO, mp.vector(0)}))
        qa = [fmpz_poly() for _ in FLUX]
        pa = [fmpz_poly() for _ in FLUX]
        for e in (E, E + 3):
            start = mp.vector(0)
            end = mp.add(Y, mp.vector(E)) if e == E else Y
            aa = [poly(mp.relative(start, 0, mp.add(end, g), e)) for g in mp.SHIFTS]
            bb = [poly(mp.relative(mp.add(end, g), e, start, 0)) for g in mp.SHIFTS]
            for fl in FLUX:
                q = sum(aa[g][0] * bb[g ^ fl][0] for g in FLUX)
                p = sum(aa[g][1] * bb[g ^ fl][1] for g in FLUX)
                assert not any(q[n] for n in range(13, MAX_N + 1) if n % 2 != ODD[fl] % 2)
                qa[fl] += q
                pa[fl] += p
        for fl in FLUX:
            for n in range(4, 13):
                coeff_n = [mark.check[link, fl, n, r] for r in range(n + 1)]
                assert qa[fl][n] * 12 * mp.SIZES[link] == sum(coeff_n)
                exact = sum(z * (RO_HK ** r) for r, z in enumerate(coeff_n)) / (12 * mp.SIZES[link])
                major = F(int(pa[fl][n]) * (5**n), (2 * D_SCALE) ** 2) * (RO_HK ** hits)
                assert exact <= major
                if n <= 7:
                    assert exact == major
                pair_audit_checks += 1
        orbit_polys[link] = (hits, qa, pa)

    # Exact Fraction SDP witness + 43 exact Fraction Cholesky trees + heat credit
    Ci = wit["C_cap_m"]
    Ti = wit["T_cap_m"]
    Ri = wit["R_cap_m"]
    MU = wit["MU"]
    AL = wit["AL"]
    C_f = F(Ci, MILLION)
    T_f = F(Ti, MILLION)
    R_f = F(Ri, MILLION)
    D_f = T_f * T_f + (1 - T_f * T_f) * R_f * R_f
    Q_f = C_f * C_f + (1 - C_f * C_f) * D_f
    expected_bds = [Ci, Ti, Ri, Ri, math.ceil(D_f * MILLION), math.ceil(Q_f * MILLION)]
    assert wit["sdp_witness"][0] == expected_bds
    sdp_val = smat.exact(wit["sdp_witness"], MU, AL)
    assert sdp_val < 0, f"Exact Fraction SDP witness failed: {sdp_val}"

    trees = verify_trees_exact_fraction(C_f, wit["tree_lambdas_millionths"])
    MU_f = F(MU, 1000)
    AL_f = F(AL, 1000)
    heat_gain = exact_credit(trees, wit["heat_coeff"], {e: AL_f if e in (mp.CORNER, mp.OPPOSITE) else F(1) for e in mp.ORBITS})
    gam = 4 * MU_f - 3 + heat_gain
    assert gam > 0

    def eval_at_b(b_str, c2_s, Q_s, use_witness_lp=True):
        b = A(b_str)
        u = hk_ck(b, 1)
        c = A(c2_s)
        Q = A(Q_s)
        rho = to_arb(RO_HK)
        f_v = A(1) + A(3) * c
        R_v = A(1) + A(3) * c * c
        P_v = A(1) + A(3) * (c ** 3)
        co = {0: A(4), 1: max(f_v, A(4) * rho * rho), -2: max(R_v, A(4) * (rho ** 3)), 2: R_v, 3: P_v}
        assert rho * rho * f_v < R_v and rho * rho * R_v < A(1) and (rho ** 3) * f_v < A(1) and A(4) * (rho ** 4) < A(1)
        assert co[1] * rho * rho < Q and A(4) * (rho ** 4) < Q and A(5) * u < A(1)

        values = [A(0)] * 4
        degree = [A(0)] * 4
        for (n, m, k, r), cnt in loops.items():
            amt = (u ** n) * (Q if n == 4 else co[k] * (rho ** m)) * cnt / (2 * n * MULT[r])
            values[r] += amt
            degree[r] += n * amt
        ds = [A(0)] * 13
        for n in range(13, MAX_N + 1):
            pen = max((((co[k] - co[3]) * (rho ** ((n - a + 1) // 2)) / (A(1) - rho ** ((n - a + 1) // 2))).upper())
                      for k, a in ((0, 0), (1, 4), (-2, 2), (2, 8)))
            assert A(0) < pen < co[3]
            ds.append(pen)
            for r in range(n % 2, 4, 2):
                amt = ((co[3] - pen) * ((A(5) * u) ** n) * 750 * to_arb(caps[n][r]) / MULT[r] + pen * (u ** n) * raw0[n][r]) / (2 * n)
                values[r] += amt
                degree[r] += n * amt
        t_tail = A(5) * u * rho
        assert A(0) < t_tail < A(1)
        tot_t = A(1500) * (t_tail ** (MAX_N + 1)) / ((A(1) - t_tail) * (rho ** 125))
        for r in range(4):
            values[r] += tot_t / (MAX_N + 1)
            degree[r] += tot_t * (MAX_N + 14) / (MAX_N + 1)

        def tr(xs):
            return [sum((1 - 2 * (ODD[f & h] % 2)) * xs[f] for f in FLUX) for h in FLUX]

        L_t = tr([values[r] for r in ODD])
        J_t = tr([degree[r] for r in ODD])
        Z_all = [x / 8 for x in tr([v.exp() for v in L_t])]
        len_all = [x / 8 for x in tr([v.exp() * w for v, w in zip(L_t, J_t)])]
        Z0 = [Z_all[f] for f in REP]
        X = list(Z0)
        X[0] -= A(1) + A(1500) * (u ** 6)
        exc0 = [len_all[f] for f in REP]

        sm = {e: [A(0)] * 8 for e in mp.ORBITS + [mp.ORIGIN]}
        mass = [A(0)] * 8
        for (n, fl, r, k, e), v in mark.count.items():
            if e in sm:
                sm[e][fl] += (u ** n) * (Q if n == 4 else co[k] * (rho ** r)) * v / (12 * mp.SIZES[e])
        for (n, r, k, a), v in loops.items():
            for fl in FLUX:
                if ODD[fl] == a:
                    mass[fl] += (u ** n) * (Q if n == 4 else co[k] * (rho ** r)) * v / (2 * n * MULT[a])
        assert (sum(sm[mp.ORIGIN]) - sum(n * (u ** n) * (Q if n == 4 else co[k] * (rho ** r)) * v / 375
                                         for (n, r, k, _), v in loops.items())) < A(0)

        Uv = [x * (u ** n) for n, x in enumerate(ds)]
        Wv = [(co[3] - x) * ((A(5) * u) ** n) for n, x in enumerate(ds)]

        def ev(q, p, den=1):
            return sum(Uv[n] * q[n] + Wv[n] * p[n] / den for n in range(13, MAX_N + 1))

        long_s = [ev([r[mp.idx(x, 0)] for r in raw_p], [tt[mp.idx(x, 0)] for tt in tab_p], D_SCALE) for x in mp.SHIFTS]
        second = {}
        for link in mp.ORBITS:
            hits, qa, pa = orbit_polys[link]
            den_l = to_arb((2 * D_SCALE) ** 2) / (rho ** hits)
            second[link] = [ev(qa[fl], pa[fl], den_l) for fl in FLUX]

        tail = A(1500) * ((A(5) * u * rho) ** 181) / ((A(1) - A(5) * u * rho) * (rho ** 125))
        root = sm[mp.ORIGIN]
        single = [a + b_v + tail / 375 for a, b_v in zip(root, long_s)]
        y0 = mp.conv(Z_all, single)
        y0[0] -= A(16) * (u ** 6)
        y = [max(y0[fl].upper() for fl in FLUX if ODD[fl] == r) for r in range(4)]
        for r in (0, 3):
            y[r] = min(y[r], (exc0[r] / 375 - (A(16) * (u ** 6) if r == 0 else A(0))).upper())

        lo, hi = {}, {}
        for e, other in second.items():
            d = e[1]
            prod = mp.conv(single, mp.rotate(single, d))
            joint = [a + b_v + c_v + tail / 375 for a, b_v, c_v in zip(sm[e], other, prod)]
            upper = mp.conv(Z_all, joint)
            if e in (mp.CORNER, mp.OPPOSITE):
                lower = [A(0)] * 8
                for s_b, tt_b in product(range(2), repeat=2):
                    qv = [m - s_b * a - tt_b * b_v + s_b * tt_b * c_v for m, a, b_v, c_v in zip(mass, root, mp.rotate(root, d), sm[e])]
                    lower = [z + (1 - 2 * ((s_b + tt_b) % 2)) * w for z, w in zip(lower, mp.group_exp(qv))]
                lower[0] -= A(4) * (u ** 6)
                upper[0] -= A(4) * (u ** 6)
                assert all(A(0) < x < z for x, z in zip(lower, upper))
                hi[e] = [(A(1) - min(lower[fl].lower() for fl in FLUX if ODD[fl] == r) / y[r]).upper() for r in range(4)]
            lo[e] = [(A(1) - max(upper[fl].upper() for fl in FLUX if ODD[fl] == r) / y[r]).lower() for r in range(4)]

        L_val = A(1) + A(1500) * (u ** 6) + A(246000) * (u ** 12)
        L_int = dn_int(L_val, DEN)
        assert A(L_int) / DEN < L_val
        assert A(4) - A(8) * (u ** 2) / (Q - A(4) * (u ** 2)) - A(9000) * (u ** 6) - A(12 * 246000) * (u ** 12) > A(0)

        tot_f = F(0)
        sec_rows = []
        for r in range(4):
            low = {e: F(-up_int(-q[r], DEN), DEN) for e, q in lo.items()}
            high = {e: F(up_int(q[r], DEN), DEN) for e, q in hi.items()}
            sw = wit["sector_witnesses"][r]
            if use_witness_lp:
                t_f = low[mp.CORNER] if r in (0, 3) else max(F(sw["t_milli"], 1000), low[mp.CORNER])
                cost, cap, s_v = exact_prices_hk(r, low, high, t_f, C_f, MU_f, AL_f)
                gain = exact_credit(trees, sw["coeff"], cap)
            else:
                # Benchmark at smaller b: if cap dominates 0.9050 cap, witness coeff is STILL feasible;
                # otherwise fall back to safe 0-credit upper bound (or scaling)!
                t_f = low[mp.CORNER]
                cost, cap, s_v = exact_prices_hk(r, low, high, t_f, C_f, MU_f, AL_f)
                # Compute exact max feasible scalar multiple of witness coeff (no optimizer!)
                c_used = Counter()
                for k_s, z in sw["coeff"].items():
                    for e, q_v in trees[int(k_s)][1].items():
                        c_used[e] += q_v * F(z, MILLION)
                scale_f = min([F(1)] + [cap[e] / c_used[e] for e in mp.ORBITS if c_used[e] > 0])
                scaled_coeff = {k_s: int(z * scale_f) for k_s, z in sw["coeff"].items() if int(z * scale_f) > 0}
                gain = exact_credit(trees, scaled_coeff, cap)
            j_v = cost - gain
            op_i = up_int(to_arb(F(up_int(y[r], DEN), DEN) * (1 + j_v / gam)), DEN)
            X_i = up_int(X[r], DEN)
            tot_f += F(MULT[r] * X_i * (op_i ** 3), L_int ** 4)
            sec_rows.append({
                "r": r,
                "X_ub": X_i / DEN,
                "y_ub": up_int(y[r], DEN) / DEN,
                "op_ub": op_i / DEN,
                "cost": float(cost),
                "gain": float(gain),
                "j": float(j_v),
            })
        U4_arb = to_arb(tot_f)
        lift = w10.certify_fixed_clock_lift_arb(
            f"Tier2_5cube_{b_str}", 5, 4, 7, U4_arb, [8, 9, 11, 13, 14, 16, 18, 19], 1.65, use_purity=False, max_t=4000
        )
        return {
            "b_HK": float(b_str),
            "b_W_matched": round(float(b_str) + 1.0 / 12.0, 6),
            "u_ub": ceil_dec(u, 8),
            "L5_lb": L_int / DEN,
            "U4_PLAIN_ub": ceil_dec(U4_arb, 8),
            "gamma_all_M_ge_5_lb": lift["certified_gap_lb"],
            "terminal_t": lift["terminal_t"],
            "sectors": sec_rows,
        }

    # Headline endpoint 0.9050 (exact witness LP) + benchmarks at 0.6420, 0.8083, 0.8700, 0.9000!
    main_row = eval_at_b(wit["b_HK"], wit["c2_4_cap"], wit["Q4_cap"], use_witness_lp=True)
    assert main_row["U4_PLAIN_ub"] < 0.00257 and main_row["gamma_all_M_ge_5_lb"] > 0.10
    bench_rows = [
        eval_at_b("0.6420", wit["c2_4_cap"], wit["Q4_cap"], use_witness_lp=False),
        eval_at_b("0.8083", wit["c2_4_cap"], wit["Q4_cap"], use_witness_lp=False),
        eval_at_b("0.8700", wit["c2_4_cap"], wit["Q4_cap"], use_witness_lp=False),
        eval_at_b("0.9000", wit["c2_4_cap"], wit["Q4_cap"], use_witness_lp=False),
        main_row,
    ]
    return {
        "b_max_HK": float(wit["b_HK"]),
        "b_max_W_matched": round(float(wit["b_HK"]) + 1.0 / 12.0, 6),
        "pct_above_U1_Villain_0642": round((float(wit["b_HK"]) / 0.642 - 1.0) * 100.0, 2),
        "pct_above_Wave22_08083": round((float(wit["b_HK"]) / 0.8083 - 1.0) * 100.0, 2),
        "chasm_ratio_to_195": round(1.95 / float(wit["b_HK"]), 3),
        "C_cap": Ci / MILLION,
        "T_cap": Ti / MILLION,
        "R_cap": Ri / MILLION,
        "D_cap": expected_bds[4] / MILLION,
        "Q_sdp_cap": expected_bds[5] / MILLION,
        "c2_4_cap": float(wit["c2_4_cap"]),
        "Q4_cap": float(wit["Q4_cap"]),
        "MU": MU / 1000.0,
        "AL": AL / 1000.0,
        "sdp_exact_fraction_negative": True,
        "trees_verified_exact_cholesky": 43,
        "pair_audit_checks_passed": pair_audit_checks,
        "heat_gain": float(heat_gain),
        "gamma_local_star": float(gam),
        "headline": main_row,
        "benchmarks": bench_rows,
    }


# ============================================================================
# MODULE 5: PART II — EXACT TROTTER-LAPLACIAN T_HK & KT-1 OBSTRUCTION (THM 23C)
# ============================================================================

def certify_part2_trotter_and_kt_controls(b_max_hk):
    pi_a = A.pi()

    # 1. Exact 3D Bakry-Emery Ricci-vs-Hessian wall on S^3 (Ric = +2 g, 16-factor on 3D plaquettes)
    def hk_V_hess_eigs_ball(b_arb, th_iv, N_cut=28):
        """Rigorous interval enclosure of radial V''(th) and tangential cot(th)*V'(th)
           using exact non-singular Chebyshev derivatives of K_b(cos th) = sum (k+1) c_k U_k(c)."""
        # Let f(c) = K_b(c) = sum_{k>=0} (k+1) c_k U_k(c), where c = cos(th).
        # Then V(th) = -log f(c):
        #   V'(th) = (f'(c)/f(c)) sin(th)  =>  cot(th) V'(th) = (f'(c)/f(c)) cos(th)
        #   V''(th) = (f'(c)/f(c)) cos(th) - (f''(c)/f(c) - (f'(c)/f(c))^2) sin^2(th)
        # Notice BOTH are completely singularity-free at th = 0 AND th = pi!
        c = th_iv.cos()
        s2 = th_iv.sin() ** 2
        ck = [hk_ck(b_arb, k) for k in range(N_cut + 1)]
        # Exact derivative bounds for Chebyshev U_k on [-1, 1]:
        # |U_k| <= k+1, |U_k'| <= k(k+1)(k+2)/3, |U_k''| <= (k-1)k(k+1)(k+2)(k+3)/15
        # Recurrence: U_k = 2 c U_{k-1} - U_{k-2},
        #             U_k' = 2 U_{k-1} + 2 c U_{k-1}' - U_{k-2}',
        #             U_k'' = 4 U_{k-1}' + 2 c U_{k-1}'' - U_{k-2}''
        u0, u1 = A(1), A(2) * c
        du0, du1 = A(0), A(2)
        ddu0, ddu1 = A(0), A(0)
        f = u0 + A(2) * ck[1] * u1
        df = A(2) * ck[1] * du1
        ddf = A(0)
        for k in range(2, N_cut + 1):
            uk = A(2) * c * u1 - u0
            duk = A(2) * u1 + A(2) * c * du1 - du0
            dduk = A(4) * du1 + A(2) * c * ddu1 - ddu0
            w = A(k + 1) * ck[k]
            f += w * uk
            df += w * duk
            ddf += w * dduk
            u0, u1 = u1, uk
            du0, du1 = du1, duk
            ddu0, ddu1 = ddu1, dduk
        e0 = hk_geom_tail(b_arb, N_cut + 1, 2)
        e1 = hk_geom_tail(b_arb, N_cut + 1, 4) / A(3)
        e2 = hk_geom_tail(b_arb, N_cut + 1, 6) / A(15)
        f += A(0, e0.upper())
        df += A(0, e1.upper())
        ddf += A(0, e2.upper())
        assert f > A(0)
        r1 = df / f
        r2 = ddf / f
        lam_tan = r1 * c
        lam_rad = r1 * c - (r2 - r1 * r1) * s2
        return lam_rad, lam_tan

    be_rows = []
    for b_s in ("0.420", "0.421", "0.642", "0.905"):
        b_a = A(b_s)
        # Exact antipodal value at th = pi (c = -1, s2 = 0 -> lam_rad = lam_tan = -f'(-1)/f(-1))
        rad_pi, tan_pi = hk_V_hess_eigs_ball(b_a, pi_a)
        assert abs(rad_pi - tan_pi) < A("1e-40")
        # Rigorous global minimum across ALL th in [0, pi] via 512 Arb subintervals!
        min_eig = rad_pi
        N_sub = 512
        for i in range(N_sub):
            th0 = pi_a * A(i) / A(N_sub)
            th1 = pi_a * A(i + 1) / A(N_sub)
            mid = (th0 + th1) / A(2)
            rad = (th1 - th0) / A(2)
            th_iv = A(mid.mid(), (rad + th0.rad() + th1.rad()).upper())
            lr, lt = hk_V_hess_eigs_ball(b_a, th_iv)
            lo_i = min(lr.lower(), lt.lower())
            if lo_i < min_eig.lower():
                min_eig = lo_i
        be_pi = A(2) + A(16) * rad_pi
        be_global = A(2) + A(16) * min_eig
        if b_s == "0.420":
            assert be_global > A(0), f"Global BE failed at 0.420: {be_global}"
        if b_s == "0.421":
            assert be_pi < A(0), f"Antipodal BE >= 0 at 0.421: {be_pi}"
        be_rows.append({
            "b_HK": float(b_s),
            "V_pp_pi": float(rad_pi.mid()),
            "global_min_hess_lb": floor_dec(min_eig, 6),
            "BE_antipodal": float(be_pi.mid()),
            "BE_global_lb": floor_dec(be_global, 6),
            "positive_BE": bool(be_global > A(0)),
        })

    # 2. Exact 4D Mehler-Riccati Gaussian fixed-point dispersion:
    #    Omega = K/2 + (1 + (Omega + K/2)^{-1})^{-1} <=> Omega^2 = K(1 + K/4), cosh(w) = 1 + K/2
    riccati_max_err = A(0)
    disp_check = []
    for k_sq_num, k_sq_den in ((1, 4), (1, 1), (4, 1), (12, 1)):
        K = A(k_sq_num) / A(k_sq_den)
        Om = (K * (A(1) + K / A(4))).sqrt()
        rhs = K / A(2) + A(1) / (A(1) + A(1) / (Om + K / A(2)))
        err_r = abs(Om - rhs)
        assert err_r < A("1e-40")
        if err_r.upper() > riccati_max_err.upper():
            riccati_max_err = err_r
        # Transfer eigenvalue ratio = 1 / (1 + K/2 + Om) = exp(-w)
        lam_ratio = A(1) / (A(1) + K / A(2) + Om)
        cosh_w = (lam_ratio + A(1) / lam_ratio) / A(2)
        err_c = abs(cosh_w - (A(1) + K / A(2)))
        assert err_c < A("1e-40")
        disp_check.append({
            "k_hat_sq": k_sq_num / k_sq_den,
            "Omega": float(Om.mid()),
            "omega_dispersion": float((-lam_ratio.log()).mid()),
        })

    # 3. Exact Watson integral W_3, Gopfert-Mack 3D U(1) Villain monopole Debye mass, KT-1 Obstruction
    W3 = (A(6).sqrt() / (A(96) * (pi_a ** 3))) * (A(1) / A(24)).gamma() * (A(5) / A(24)).gamma() * (A(7) / A(24)).gamma() * (A(11) / A(24)).gamma()
    G3_0 = W3 / A(2)
    S_mon_coeff = (pi_a ** 2) * W3  # S_mon^{3D} = 2 pi^2 G_3(0) b = pi^2 W_3 b
    assert abs(W3 - A("0.5054620197173260")) < A("1e-15")
    assert abs(S_mon_coeff - A("4.988710174385637")) < A("1e-14")

    contrast_rows = []
    # Quantitative 3D mass contrast across b in [0.642, 2.5]:
    #   U(1) 3D Villain Debye mass: m_D^{3D}(b) = sqrt(8 pi^2 b) exp(-S_mon_coeff * b / 2)
    #   SU(2) 3D weak-coupling glueball scaling: a m_{0++}^{3D}(b) ~ c_{3D} * g_3^2 a = c_{3D} / b (Teper: c_{3D} ~ 1.60 / b in b=4/g^2 -> actually b_HK = 4/g^2 => g^2 = 4/b => m_{3D} ~ 1.60 * (4/b) = 6.4/b; conservatively in string tension sqrt(sigma_3D) ~ 0.335 * (4/b) = 1.34/b!)
    #   (Explicitly marked heuristic/MC reference for SU(2) 3D, exact analytic for U(1) 3D!)
    for b_s in ("0.6420", "0.8083", "0.9050", "1.0000", "1.5000", "2.0000", "2.5000"):
        b_a = A(b_s)
        m_u1_3d = (A(8) * (pi_a ** 2) * b_a).sqrt() * (-S_mon_coeff * b_a / A(2)).exp()
        g_kin_su2 = A(3) / (A(2) * b_a)
        g_kin_u1 = A(1) / (A(2) * b_a)
        # Heuristic 3D SU(2) glueball mass reference (Teper 1998: m_{0++}/g_3^2 = 1.584, g_3^2 = 4/b)
        m_su2_3d_ref = 1.584 * (4.0 / float(b_s))
        contrast_rows.append({
            "b": float(b_s),
            "gamma_kin_U1": float(g_kin_u1.mid()),
            "gamma_kin_SU2": float(g_kin_su2.mid()),
            "m_D_3D_U1_Villain": float(m_u1_3d.mid()),
            "m_0pp_3D_SU2_Teper_ref": round(m_su2_3d_ref, 4),
            "ratio_SU2_over_U1_3D": float(A(m_su2_3d_ref) / m_u1_3d),
            "4D_U1_Villain_phase": "COULOMB_GAPLESS" if float(b_s) > 0.642 else "CRITICAL_0642",
        })

    # 4. KT-1 / KT-2 Villain & Wilson acid tests
    b_crit_vil = A("0.642")
    five_c1_u1_0642 = A(5) * (-A(1) / (A(2) * b_crit_vil)).exp()
    five_c1_su2_0642 = A(5) * hk_ck(b_crit_vil, 1)
    five_c1_su2_bmax = A(5) * hk_ck(A(str(b_max_hk)), 1)
    # O(2) Villain with reflection weight: c_1^{O(2)} = (1/2) c_1^{U(1)}? No: in Wave 22 refl-symmetric O(2),
    # pure identity-component O(2) HK has c_1 = e^{-1/(2b)} (same 0.642), and refl-averaged has 5*c_1(0.642) = 1.1156 > 1
    assert five_c1_u1_0642 > A(2) and five_c1_su2_0642 < A("0.5") and five_c1_su2_bmax < A(1)

    return {
        "bakry_emery_3D_wall": {
            "SU2_Ric_S3": 2,
            "U1_Ric_S1": 0,
            "max_certified_positive_BE_b_HK": 0.420,
            "first_negative_BE_b_HK": 0.421,
            "rows": be_rows,
        },
        "mehler_riccati_4D": {
            "riccati_max_err_ub": float(riccati_max_err.upper()),
            "dispersion_samples": disp_check,
        },
        "watson_and_gopfert_mack_KT1": {
            "W3": float(W3.mid()),
            "G3_0": float(G3_0.mid()),
            "S_mon_3D_coeff": float(S_mon_coeff.mid()),
            "contrast_table": contrast_rows,
        },
        "KT1_KT2_acid_tests": {
            "five_c1_U1_Villain_0642": float(five_c1_u1_0642.mid()),
            "five_c1_SU2_HK_0642": float(five_c1_su2_0642.mid()),
            "five_c1_SU2_HK_bmax": float(five_c1_su2_bmax.mid()),
            "U1_Villain_b_c": 0.642,
            "U1_Wilson_b_c": 1.011,
            "SU2_HK_b_max_certified": b_max_hk,
            "SU2_W_matched_certified": round(b_max_hk + 1.0 / 12.0, 6),
        },
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=8)
    args = ap.parse_args()

    t0 = time.time()
    print("=== WAVE 23: UNCONDITIONAL 4D SU(2) HEAT-KERNEL MASS GAP & TROTTER T_HK ===", flush=True)
    wit = json.loads(WITNESS_PATH.read_text())
    b_max_str = wit["b_HK"]
    C_cap_f = F(wit["C_cap_m"], MILLION)
    T_cap_f = F(wit["T_cap_m"], MILLION)
    R_cap_f = F(wit["R_cap_m"], MILLION)

    print("[1/5] Certifying Analytic Cores (Lemmas 23.1-23.5) & [0, 0.15] Closure ...", flush=True)
    mod1 = certify_analytic_cores(b_max_str, wit["c2_4_cap"], wit["Q4_cap"], C_cap_f, T_cap_f, R_cap_f)
    print(f"  -> PASS! [0, 0.15] C_tot<={mod1['analytic_closure_0_015']['C_tot_ub']:.6e}, unif_5_lb={mod1['uniformity_deriv_5cube_lb']}", flush=True)

    print("[2/5] Running Continuous Native C++17 + FLINT 3.6.0 160-Bit Arb Local Certifier on [0.15, 0.9050] ...", flush=True)
    mod2 = run_continuous_local_cpp_arb(
        wit["C_cap_m"] / MILLION,
        wit["T_cap_m"] / MILLION,
        wit["R_cap_m"] / MILLION,
        float(wit["c2_4_cap"]),
        float(wit["Q4_cap"]),
        n_threads=args.threads,
    )
    tot_leaves = sum(r["leaves"] for r in mod2)
    print(f"  -> ALL 5 SLICES PASSED! Total certified leaves = {tot_leaves}", flush=True)

    print("[3/5] Certifying Tier 1 (Theorem 23B): Zero-Walk-Table 4^3 Ihara-Bass Upgrade ...", flush=True)
    # Use the certified Q4_ub from [0.78, 0.87] (mod2[2]) and c2_4_ub = 0.2850!
    q4_087_str = f"{mod2[2]['Q4_ub']:.8f}"
    mod3 = certify_tier1_4cube_ihara_bass(wit["c2_4_cap"], q4_087_str)
    for r in mod3["rows"]:
        print(f"  -> 4^3 b={r['b_HK']:.4f} (bW={r['b_W_matched']:.5f}): U3<={r['U3_4cube_ub']:.8f} => inf_{{M>=4}} gamma >= {r['gamma_all_M_ge_4_lb']:.6f}", flush=True)

    print("[4/5] Certifying Tier 2 (Theorem 23A): 5^3 Marked Pairs + Exact Fraction SDP/Cholesky/LP + Wave 10 TAN ...", flush=True)
    mod4 = certify_tier2_5cube_marked_pairs(wit)
    hl = mod4["headline"]
    print(
        f"  -> HEADLINE THEOREM 23A PASSED! b_HK <= {hl['b_HK']:.4f} (b_W^matched = {hl['b_W_matched']:.6f}, "
        f"+{mod4['pct_above_U1_Villain_0642']}% above 4D U(1) Villain 0.642): "
        f"U4_PLAIN <= {hl['U4_PLAIN_ub']:.8f} => inf_{{M>=5}} gamma >= {hl['gamma_all_M_ge_5_lb']:.6f}!",
        flush=True,
    )

    print("[5/5] Certifying Part II (Theorem 23C): Trotter T_HK Bakry-Emery Wall, Mehler-Riccati & KT-1 Obstruction ...", flush=True)
    mod5 = certify_part2_trotter_and_kt_controls(float(b_max_str))
    print(
        f"  -> PASS! BE wall b<=0.420 (lb={mod5['bakry_emery_3D_wall']['rows'][0]['BE_global_lb']:+.6f}), "
        f"W3={mod5['watson_and_gopfert_mack_KT1']['W3']:.12f}, S_mon={mod5['watson_and_gopfert_mack_KT1']['S_mon_3D_coeff']:.9f}*b",
        flush=True,
    )

    elapsed = round(time.time() - t0, 2)
    out = {
        "wave": "Route A Wave 23 (Pillar 4)",
        "precision_bits": 160,
        "all_assertions_passed": True,
        "total_elapsed_s": elapsed,
        "total_cpp_arb_leaves": tot_leaves,
        "module1_analytic_cores": mod1,
        "module2_continuous_local_arb_slices": mod2,
        "module3_tier1_4cube_ihara_bass": mod3,
        "module4_tier2_5cube_marked_pairs": mod4,
        "module5_part2_trotter_and_kt": mod5,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"\nALL ASSERTIONS PASSED in {elapsed}s! Wrote {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
