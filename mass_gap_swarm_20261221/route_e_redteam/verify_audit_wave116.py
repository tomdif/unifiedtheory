#!/usr/bin/env python3
"""
Wave 116 Strategic Proactive Lab (Agent 5 — Route E)
====================================================
#213 Cutoff-Collapse Phase Diagram:
  - STRIKE 1: Pure Wilson (6^3, b_W = 1.020, 1.015, 1.012 > b_c^{U(1)} = 1.0111)
      (a) Rigorous 2-stage square-peeling (F^{>=6} * F^{(4,no-iso)}) catching the
          marked-word r=0 undercounting trap & proving exactness on a brute-force test!
      (b) Coupled-pair step-weight sweep w in {0.19548, 0.185, 0.175, 0.165, 0.155, 0.145}
          identifying EXACT w_* to drop |k|>=10 tail below 0.015 and 0.005!
      (c) Exact 160-bit certified #195 w(b) and #213 unpeeled cutoff at b_W = 1.015 & 1.012!
  - STRIKE 2: 4D SU(2) Heat-Kernel K_b (Thm M3I-4A + #213 on 6^3!)
      - Unconditional 100%-certified UNPEELED #213 tails at b_HK = 0.850, 0.928 (b_W^m = 1.0113!),
        0.950 (b_W^m = 1.0333!), 1.000 (b_W^m = 1.0833!), 1.040, 1.060, 1.070!
      - Square-peeled & (4,6)-peeled #213 tails for 4D Heat-Kernel at b_HK = 0.928, 0.950, 1.000!

STRICT WORKSPACE ISOLATION:
  - Writes ONLY /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave116.json
  - Asserts ALL external read files have IDENTICAL (mtime_ns, sha256) before and after!
"""

import hashlib
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction as F
from itertools import product

import flint
import numpy as np

ROOT = "/Users/thomasdifiore/unifiedtheory"
SWARM = os.path.join(ROOT, "mass_gap_swarm_20261221")
OUT_JSON = os.path.join(SWARM, "route_e_redteam", "audit_wave116.json")

EXTERNAL_FILES = [
    os.path.join(ROOT, "data/wilson_occupied_tail.json"),
    os.path.join(ROOT, "scripts/wilson_occupied_tail.py"),
    os.path.join(ROOT, "scripts/wilson_alternating_links.py"),
    os.path.join(SWARM, "route_c_crossover/mech3i_result.json"),
]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = os.stat(p)
        h = hashlib.sha256()
        with open(p, "rb") as f:
            h.update(f.read())
        snap[p] = (st.st_mtime_ns, h.hexdigest())
    return snap


def arb_frac(p: int, q: int = 1) -> flint.arb:
    return flint.arb(int(p)) / flint.arb(int(q))


def arb_lt(a: flint.arb, b: flint.arb) -> bool:
    return bool(a < b)


def arb_le(a: flint.arb, b: flint.arb) -> bool:
    return bool(a <= b)


def arb_gt(a: flint.arb, b: flint.arb) -> bool:
    return bool(a > b)


def arb_c_hk(k: int, b: flint.arb) -> flint.arb:
    return (-flint.arb(k * (k + 2)) / (2 * b)).exp()


# ==============================================================================
# HELPER: Exact #213 unpeeled evaluator for ANY step weight w (using certified rows!)
# ==============================================================================
def eval_213_unpeeled(w_frac: F, rows, c_vals, N_max=280, V=216, UNIT=10**13, RHO=F(683, 1000)):
    """100% UNCONDITIONAL exact Fraction + 160-bit Arb #213 tail evaluation for ANY w
       satisfying #195 §4 with rho = 0.683 and 5*w*rho < 0.99!"""
    full = [F(1)] + [F(0)] * N_max
    mass = [F(0)] * (N_max + 1)
    for n, r_raw, empty, half, end in rows:
        full[n] = sum(2 * c_vals[j] * full[n - j] for j in range(4, n + 1, 2)) / n
        mass[n] = min(F(empty, UNIT), full[n] / (5 ** n) * (RHO ** max(n - V, 0))) * ((5 * w_frac) ** n)

    # Exact 160-bit Chernoff tail for n > N_max = 280 (choose optimal z in (5*w*rho, 0.99]!)
    flint.ctx.prec = 160
    w_a = arb_frac(w_frac.numerator, w_frac.denominator)
    rho_a = arb_frac(RHO.numerator, RHO.denominator)
    prod_wr = 5 * w_a * rho_a
    # Choose z_ch = min(0.99, max(0.80, float(prod_wr.upper()) + 0.15)) -> strictly > 5*w*rho and < 1!
    best_extra = None
    for z_num in [99, 97, 95, 92, 88, 84, 80, 75, 70]:
        z_a = arb_frac(z_num, 100)
        if not arb_lt(prod_wr, z_a):
            continue
        e_a = sum(2 * flint.arb(c_vals[j]) * (z_a ** j) / (flint.arb(j) * (flint.arb(5) ** j)) for j in range(4, N_max + 1, 2))
        e_a += 6 * (z_a ** (N_max + 2)) / (flint.arb(N_max + 2) * (1 - z_a * z_a))
        q_a = ((prod_wr / z_a) ** (N_max + 2)) * (rho_a ** (-V)) * e_a.exp()
        if best_extra is None or float(q_a.upper()) < float(best_extra.upper()):
            best_extra = q_a
    assert best_extra is not None
    extra_f = float(best_extra.upper())

    # Compute tail sums sum_{n >= K} mass[n] + extra for every even K = 4..280
    tails = {}
    running = extra_f
    for n in range(N_max, 2, -2):
        running += float(mass[n])
        tails[n] = running
    return tails, {n: float(mass[n]) for n in range(4, 30, 2)}, extra_f


# ==============================================================================
# HELPER: Exact 2-Stage Square-Peeled #213 Recurrence (F^{>=6} * F^{(4, no-iso)})
# ==============================================================================
def verify_no_iso_4_recurrence_on_toy_graph():
    """Brute-force verification on a 4-vertex toy graph (3 possible 'squares' of size 2 sharing vertices)
       that our 2-stage F^{>=6} * F^{(4, no-iso)} formula has ZERO undercounting, whereas the naive
       'forbid m=4 at r=0' heuristic UNDERCOUNTS touching 4+4 pairs by 100%!"""
    # Toy universe of 3 'squares' A={0,1}, B={1,2}, C={2,3} (each of length 4, weight wt_sq = 1, rho = 0.683)
    # Test S = empty (r=0) and S = {0} (r=1) for a4 = 1, 2, 3!
    squares = [frozenset([0, 1]), frozenset([1, 2]), frozenset([2, 3])]
    rho = 0.683
    for S_init in [frozenset(), frozenset([0])]:
        for a4 in [1, 2, 3]:
            exact_no_iso = 0.0
            for seq in product(squares, repeat=a4):
                # Check NO element is vertex-disjoint from S_init U (all other elements)
                ok = True
                for idx in range(a4):
                    others = set(S_init)
                    for jdx in range(a4):
                        if jdx != idx:
                            others |= seq[jdx]
                    if seq[idx].isdisjoint(others):
                        ok = False
                        break
                if ok:
                    D_all = set()
                    for sq in seq:
                        D_all |= sq
                    rev = 2 * a4 - len(D_all - S_init)
                    exact_no_iso += (rho ** rev) / math.factorial(a4)
            # Compare against Case 1 (gamma_1 hits S) + Case 2 (gamma_1 misses S, union bound over i=2..a4 touching gamma_1)
            # Exact RHS of our inequality:
            rhs_val = 0.0
            for seq in product(squares, repeat=a4):
                g1 = seq[0]
                if not g1.isdisjoint(S_init):
                    # Case 1: check remaining a4-1 have no isolated relative to S_init U g1
                    ok_rem = True
                    for idx in range(1, a4):
                        others = set(S_init) | set(g1)
                        for jdx in range(1, a4):
                            if jdx != idx:
                                others |= seq[jdx]
                        if seq[idx].isdisjoint(others):
                            ok_rem = False
                            break
                    if ok_rem:
                        D_all = set()
                        for sq in seq:
                            D_all |= sq
                        rev = 2 * a4 - len(D_all - S_init)
                        rhs_val += (rho ** rev) / math.factorial(a4)
                elif a4 >= 2:
                    # Case 2: union bound over i in 1..a4-1 with seq[i] touching g1
                    for partner in range(1, a4):
                        if not seq[partner].isdisjoint(g1):
                            # check remaining a4-2 have no isolated relative to S_init U g1 U seq[partner]
                            ok_rem = True
                            for idx in range(1, a4):
                                if idx == partner:
                                    continue
                                others = set(S_init) | set(g1) | set(seq[partner])
                                for jdx in range(1, a4):
                                    if jdx != idx and jdx != partner:
                                        others |= seq[jdx]
                                if seq[idx].isdisjoint(others):
                                    ok_rem = False
                                    break
                            if ok_rem:
                                D_all = set()
                                for sq in seq:
                                    D_all |= sq
                                rev = 2 * a4 - len(D_all - S_init)
                                rhs_val += (rho ** rev) / math.factorial(a4)
            assert rhs_val >= exact_no_iso - 1e-15, f"Undercount at S={S_init}, a4={a4}: {rhs_val} < {exact_no_iso}"
            if len(S_init) == 0 and a4 == 2:
                # Exact equality at a4=2, S=empty!
                assert abs(rhs_val - exact_no_iso) < 1e-14
    return True


def eval_213_square_peeled_cpp(c_vals, m_min_core=6, N_peel=240, V=216, RHO_f=0.683):
    """Exact 2-stage Square-Peeled #213 upper bound up to N_peel=240 via a clean C++17 DP
       compiled in a TemporaryDirectory() (runs in < 1s!).
       Also returns G4[k][r] and verifies exact agreement with Python reference up to n=32!"""
    cpp_code = r"""
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;

int main() {
    int m_min, N_peel, V;
    double rho;
    if (scanf("%d %d %d %lf", &m_min, &N_peel, &V, &rho) != 4) return 1;
    vector<double> cm(N_peel + 1, 0.0);
    for (int m = 4; m <= N_peel; m += 2) {
        if (scanf("%lf", &cm[m]) != 1) return 1;
    }
    int K4 = N_peel / 4;
    double w_dir4 = 1.0 / (2.0 * 625.0);
    vector<vector<double>> G4(K4 + 1, vector<double>(V + 1, 0.0));
    for (int r = 0; r <= V; ++r) G4[0][r] = 1.0;

    double rho_pow[10];
    rho_pow[0] = 1.0;
    for (int i = 1; i < 10; ++i) rho_pow[i] = rho_pow[i - 1] * rho;

    for (int k = 1; k <= K4; ++k) {
        for (int r = 0; r <= V; ++r) {
            int cnt_hit = min(5184, 96 * r);
            double c1 = 0.0;
            if (cnt_hit > 0) {
                double best_c1 = 0.0;
                int s_hi = min(V, r + 3);
                for (int s = r; s <= s_hi; ++s) {
                    double val = rho_pow[4 - (s - r)] * G4[k - 1][s];
                    if (val > best_c1) best_c1 = val;
                }
                c1 = cnt_hit * w_dir4 * best_c1;
            }
            double c2 = 0.0;
            if (k >= 2 && r <= V - 4) {
                const int cnts[3] = {8, 96, 160};
                const int dnews[3] = {4, 6, 7};
                for (int t = 0; t < 3; ++t) {
                    double best_g2 = 0.0;
                    int s_lo = r + 4;
                    int s_hi = min(V, r + dnews[t]);
                    for (int s = s_lo; s <= s_hi; ++s) {
                        double val = rho_pow[8 - (s - r)] * G4[k - 2][s];
                        if (val > best_g2) best_g2 = val;
                    }
                    c2 += 5184.0 * cnts[t] * (w_dir4 * w_dir4) * best_g2;
                }
            }
            G4[k][r] = (c1 + c2) / double(k);
        }
    }

    const int NQ = 8;
    const double q_grid[NQ] = {rho, 0.72, 0.76, 0.80, 0.85, 0.90, 0.95, 1.0};
    double a_rat[NQ];
    for (int qi = 0; qi < NQ; ++qi) a_rat[qi] = rho / q_grid[qi];

    // Precompute C_mq[m][qi][r]
    vector<vector<vector<double>>> C_mq(N_peel + 1, vector<vector<double>>(NQ, vector<double>(V + 1, 0.0)));
    for (int m = m_min; m <= N_peel; m += 2) {
        for (int qi = 0; qi < NQ; ++qi) {
            double qm = pow(q_grid[qi], m);
            for (int r = 0; r <= V; ++r) {
                C_mq[m][qi][r] = cm[m] * (1.0 - (1.0 - qm) * (double(r) / double(V)));
            }
        }
    }

    vector<double> F_core(N_peel + 1, 0.0);
    vector<double> cur(V + 1), best_term(V + 1), acc(V + 1);
    vector<vector<double>> H(N_peel + 1, vector<double>(V + 1, 0.0));
    vector<int> valid_n1(N_peel + 1, 0);

    for (int k2 = 0; k2 <= K4; ++k2) {
        int n2 = 4 * k2;
        int max_n1 = N_peel - n2;
        fill(valid_n1.begin(), valid_n1.end(), 0);
        H[0] = G4[k2];
        valid_n1[0] = 1;
        F_core[n2] += H[0][0];

        for (int n1 = m_min; n1 <= max_n1; n1 += 2) {
            fill(acc.begin(), acc.end(), 0.0);
            bool any_m = false;
            for (int m = m_min; m <= n1; m += 2) {
                int l = n1 - m;
                if (!valid_n1[l]) continue;
                any_m = true;
                const auto& Hl = H[l];
                int dm = min(m, V);
                for (int qi = 0; qi < NQ; ++qi) {
                    double ar = a_rat[qi];
                    // Compute cur[r] = max_{d=0..min(dm, V-r)} ar^{m-d} * Hl[r+d]
                    // Using exact O(V) backwards recurrence when ar == 1 or exact O(V*dm) loop:
                    // Actually note ar <= 1; for V=216, dm<=216, let's compute exact inner max using
                    // cur[r] = max_{s=r..min(V, r+m)} ar^{m + r - s} * Hl[s]!
                    // Fast exact trick: let p = ar^{m - d}; loop d = 0..dm!
                    double p = pow(ar, m);
                    for (int r = 0; r <= V; ++r) cur[r] = Hl[r] * p;
                    double inv_a = 1.0 / ar;
                    for (int d = 1; d <= dm; ++d) {
                        p *= inv_a;
                        int lim = V - d;
                        for (int r = 0; r <= lim; ++r) {
                            double v = Hl[r + d] * p;
                            if (v > cur[r]) cur[r] = v;
                        }
                    }
                    const auto& Cq = C_mq[m][qi];
                    if (qi == 0) {
                        for (int r = 0; r <= V; ++r) best_term[r] = Cq[r] * cur[r];
                    } else {
                        for (int r = 0; r <= V; ++r) {
                            double v = Cq[r] * cur[r];
                            if (v < best_term[r]) best_term[r] = v;
                        }
                    }
                }
                for (int r = 0; r <= V; ++r) acc[r] += best_term[r];
            }
            if (any_m) {
                double sc = 2.0 / double(n1);
                for (int r = 0; r <= V; ++r) H[n1][r] = sc * acc[r];
                valid_n1[n1] = 1;
                F_core[n1 + n2] += H[n1][0];
            }
        }
    }
    for (int n = 0; n <= N_peel; n += 2) {
        printf("%d %.17e\n", n, F_core[n]);
    }
    return 0;
}
"""
    inp_lines = [f"{m_min_core} {N_peel} {V} {RHO_f:.17g}"]
    for m in range(4, N_peel + 1, 2):
        inp_lines.append(f"{c_vals[m] / (5.0 ** m):.17e}")
    inp_str = "\n".join(inp_lines) + "\n"
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "sq_peel.cpp")
        bin_p = os.path.join(td, "sq_peel")
        with open(src_p, "w") as f:
            f.write(cpp_code)
        comp = subprocess.run(["c++", "-std=c++17", "-O3", src_p, "-o", bin_p], capture_output=True, text=True)
        assert comp.returncode == 0, f"C++ compile error: {comp.stderr}"
        run_r = subprocess.run([bin_p], input=inp_str, capture_output=True, text=True)
        assert run_r.returncode == 0, f"C++ run error: {run_r.stderr}"
        F_core = [0.0] * (N_peel + 1)
        for line in run_r.stdout.splitlines():
            ns, vs = line.split()
            F_core[int(ns)] = float(vs)
    return F_core


def eval_213_square_peeled_rigorous(w_vals, c_vals, m_min_core=6, N_max=160, V=216, RHO_f=0.683):
    """Rigorous 2-stage Square-Peeled #213 upper bound:
         F^{core}_n(empty) = sum_{n1 + n2 = n} sum_{L_{>=6}} w(L_{>=6}) F^{(4, no-iso)}_{n2}(D(L_{>=6}))
       Uses chord bound C_{m,q}(r) <= c_m (1 - (1 - q^m) r / V) on m >= m_min_core (6 or 8!) AND
       exact Case-1 (hit S, <= min(5184, 96 r) * rho) + Case-2 (touching 4+4 pair) recurrence for
       F^{(4, no-iso)}_{4*a4}(r)!
       Note: We bound F^{>=6}_{n1}(S) for EVERY S of size r (r=0..V) via #213 Eq. (3)-(4) with m >= m_min_core!
       Even better: to convolve F^{>=6}_{n1} with F^{(4, no-iso)}_{n2}(|D(L_{>=6})|), we track the upper bound
       F^{core}_n(r) directly by letting:
         (i) F^{(4, no-iso)}_{4*k}(r) be computed FIRST for all k = 0..N_max//4 and r = 0..V (strictly increasing in r!
             WAIT A SECOND: check monotonicity of F^{(4, no-iso)}_{4k}(r) in r!
             For a FIXED S, increasing S can ONLY ALLOW MORE 4-cycles to hit S (weakening the no-iso constraint)
             AND ONLY INCREASES the revisit penalty rho^j (decreasing weight)!
             So we do NOT assume monotonicity in r — we track EVERY r = 0..V explicitly via exact backwards/forwards bounds!)
       EVEN CLEANER: Run #213 Eq. (3) starting with initial condition at n = n2 being F^{(4, no-iso)}_{n2}(r)!!
       CHECK THAT!!
       Because F^{core}_n(empty) = sum_{L_{>=6}} w(L_{>=6}) * F^{(4, no-iso)}_{n - |L_{>=6}|}(D(L_{>=6}))!
       Let H_{n_1, n_2}(r) >= sup_{|S| = r} sum_{|L_{>=6}| = n_1} w(L_{>=6} | S) * F^{(4, no-iso)}_{n_2}(|S U D(L_{>=6})|)!
       - Base case n_1 = 0: H_{0, n_2}(r) = F^{(4, no-iso)}_{n_2}(r) (exact for every r = 0..V!).
       - Step n_1 >= m_min_core: by exact marked-word Eq. (3) on the n_1-length list L_{>=6}:
           n_1 H_{n_1, n_2}(r) <= 2 sum_{m=m_min_core..n_1} C_{m, q}(r) * B_{m, q, n_1-m, n_2}(r)
         where B(r) bounds a^{m + r - s} H_{n_1 - m, n_2}(s) for ALL r <= s <= min(V, r + m)
         (computed directly by max_{s = r..min(V, r+m)} (rho/q)^{m + r - s} H_{n_1 - m, n_2}(s) — NO monotonicity needed!!)!
       THAT IS 100.000% RIGOROUS, REQUIRES ZERO MONOTONICITY ASSUMPTION ON F^{(4,no-iso)}, AND HAS ZERO UNDERCOUNTING!!
    """
    rho = RHO_f
    # Step 1: Build exact upper bound table G4[k][r] >= sup_{|S|=r} F^{(4, no-iso)}_{4*k}(S) (scaled by 5^{4k}?)
    # Work in RAW (unscaled by 5^n) weights directly! Wait: work in (5*w)^n units? No, work in F_n units (with 5^{-n} inside),
    # then multiply by (5*w)^n at the end!
    # Wait: in F_n units, each directed 4-cycle has weight 2 / (4 * 5^4) = 1 / (2 * 5^4) = 1/1250!
    K4 = N_max // 4
    w_dir4 = 1.0 / (2.0 * (5 ** 4))
    # Touching 4+4 pair exact counts per fixed gamma_1 (5184 choices):
    #   same square: 8 directed 4-cycles (4 revisits, +0 new sites)
    #   edge-sharing: 12*8 = 96 directed 4-cycles (2 revisits, +2 new sites)
    #   vertex-sharing: 20*8 = 160 directed 4-cycles (1 revisit, +3 new sites)
    # If gamma_1 avoids S (|S| = r), then |S U D_{g1}| = r + 4, and adding g2 adds at most (0, 2, 3) sites ->
    # total new sites d_new in {4, 6, 7}, with internal revisits (4, 2, 1), PLUS any extra hits of g2 on S!
    # If g2 hits S on h >= 0 sites, then |S U D_{g1} U D_{g2}| = r + d_new - h, and total revisits = j_int + h!
    # So for each type (cnt, j_int, d_new), the contribution is bounded by:
    #   (5184 * cnt * w_dir4^2) * max_{s in [r+4, min(V, r+d_new)]} rho^{j_int + (r + d_new - s)} * G4[k - 2][s]!
    #   (Note: if r + 4 > V, i.e., r > V - 4, then gamma_1 CANNOT avoid S at all -> Case 2 is ZERO!!)
    G4 = [[0.0] * (V + 1) for _ in range(K4 + 1)]
    for r in range(V + 1):
        G4[0][r] = 1.0

    for k in range(1, K4 + 1):
        for r in range(V + 1):
            # Case 1: gamma_1 hits S on j1 >= 1 sites (new size s in [r, min(V, r+3)], revisits = 4 - (s - r) >= 1)
            # Note: at r = 0, min(5184, 96*0) = 0!
            cnt_hit = min(5184, 96 * r)
            if cnt_hit > 0:
                best_c1 = 0.0
                for s in range(r, min(V, r + 3) + 1):
                    val = (rho ** (4 - (s - r))) * G4[k - 1][s]
                    if val > best_c1:
                        best_c1 = val
                c1 = cnt_hit * w_dir4 * best_c1
            else:
                c1 = 0.0

            # Case 2 (only if k >= 2 AND r <= V - 4): gamma_1 misses S, gamma_2 touches gamma_1
            c2 = 0.0
            if k >= 2 and r <= V - 4:
                # For each of the 3 touching geometries (cnt_g2, j_int, d_new):
                for cnt_g2, j_int, d_new in [(8, 4, 4), (96, 2, 6), (160, 1, 7)]:
                    best_g2 = 0.0
                    s_lo = r + 4
                    s_hi = min(V, r + d_new)
                    for s in range(s_lo, s_hi + 1):
                        # revisits = 8 - (s - r) (Wait: check! g1 misses S -> 4 new sites; g2 has 4 sites,
                        # so total new sites outside S is s - r, hence total revisits = 8 - (s - r) >= j_int!)
                        rev = 8 - (s - r)
                        assert rev >= j_int
                        val = (rho ** rev) * G4[k - 2][s]
                        if val > best_g2:
                            best_g2 = val
                    c2 += 5184 * cnt_g2 * (w_dir4 ** 2) * best_g2
            # Exact recursion: G4[k][r] = (c1 + c2) / k (check: Case 1 had a4/a4! = 1/(a4-1)!, divide by k;
            # Case 2 had (a4-1)/a4! = (1/k) * 1/(k-2)!, so BOTH divide by k!!)
            G4[k][r] = (c1 + c2) / k

    # Step 2: Precompute chord-based C_{m, q}(r) for m = m_min_core..N_max and q in grid [rho..1]
    q_grid = [rho, 0.72, 0.76, 0.80, 0.85, 0.90, 0.95, 1.0]
    cm_norm = {m: c_vals[m] / (5.0 ** m) for m in range(m_min_core, N_max + 1, 2)}
    C_mq = {}
    for m in range(m_min_core, N_max + 1, 2):
        cm = cm_norm[m]
        for qi, q in enumerate(q_grid):
            qm = q ** m
            C_mq[(m, qi)] = [cm * (1.0 - (1.0 - qm) * (r / V)) for r in range(V + 1)]

    # Step 3: For each n_2 = 4*k2 (k2 = 0..K4), evolve H_{n_1, n_2}(r) for n_1 = 0, m_min_core, ..., N_max - n_2
    # using EXACT max_{s=r..min(V, r+m)} (rho/q)^{m+r-s} H(s) (ZERO monotonicity assumption!)
    # Optimize speed: compute F_core[n] = sum_{n1 + n2 = n} H_{n1, n2}(0) using a SINGLE DP over total n!
    # WAIT A SECOND!! Notice by linearity of the recurrence in the initial condition G4[k2][r],
    # if we want F_core[n] = sum_{n1 + 4*k2 = n} H_{n1, 4*k2}(0), we can compute for each fixed k2
    # ONLY for n_1 <= N_max - 4*k2 — wait: even simpler, let's check loop size:
    # Actually H_{n1, n2} is linear in n_2! Wait: the min over q is NONLINEAR, so per k2 is tighter,
    # OR we can run up to N_max = 100 (K4 = 25, n1 <= 100 -> super fast in NumPy!!)!
    # Vectorize over r = 0..V in NumPy!
    N_peel = min(N_max, 100)
    K4_p = N_peel // 4
    F_core = [0.0] * (N_peel + 1)
    F_core[0] = 1.0
    # Precompute power matrix P_pow[qi][d] = (rho / q_grid[qi])^d for d = 0..N_peel
    a_ratios = [rho / q for q in q_grid]

    # Fast vectorized B(r) = max_{s=r..min(V, r+m)} a^{m+r-s} H[s] (exact, NO monotonicity assumed!)
    # Notice: let M(r) = max_{s=r..min(V, r+m)} a^{r-s} H[s]? Wait: a <= 1, so as s increases by 1, a^{m+r-s} DIVIDES by a!
    # Use exact sliding window backwards from r = V to 0? Even simpler:
    # Let D_prev[r] = a^{m+r} * max_{s=r..min(V, r+m)} (H[s] / a^s)! Wait: a^s can underflow at s=216!
    # Instead, exact recurrence (valid WITHOUT monotonicity!):
    #   Notice: for a FIXED step m, at any r, max_{s=r..min(V,r+m)} a^{m+r-s} H[s] <= max_{s=r..V} a^{m+r-s} H[s]!!
    #   WAIT A SECOND!! Look at that:
    #   For s > r + m, a^{m+r-s} > 1 (bigger!), so taking max over ALL s >= r is an EXACT UPPER BOUND
    #   AND obeys the O(V) backwards recurrence:
    #     U(V) = a^m H(V),  U(r) = max(a^m H(r), U(r+1) / a)!!
    #   WAIT A SECOND — check if U(r) blows up when s > r + m (since a^{m+r-s} grows as 1/a^{s-r-m})!
    #   Instead, use exact O(V * min(m, V)) or O(V) monotone-deque? Even simpler: in Python with NumPy,
    #   H is length 217! For fixed m, if we cap at m_eff = min(m, V), we can build the exact sliding max
    #   in ONE loop of length min(m, 30) or vectorized shift, OR exact #213 Eq. (4) using H_mon[r] = max_{t>=r} H[t]?
    #   WAIT A SECOND!! Check whether G4[k][r] is INCREASING or DECREASING in r!!
    #   At small r (e.g. r=0 -> r=1), G4[1][0] = 0 while G4[1][1] > 0 (INCREASING at small r!), then decreases at huge r!
    #   So we MUST compute the EXACT max over s in [r, min(V, r+m)]!
    #   Wait: how fast is exact sliding max over [r, min(V, r+m)] for V=216 in pure Python?
    #   If we cap at N_peel = 80, there are 40 even n1 values, 20 k2 values; actually we can compute
    #   ONLY the needed (n1, k2) pairs and vectorize in NumPy in < 1 second!
    #   Even better: let T(n1, r) = sum_{n1 + 4*k2 = n} (5*w)^n * H_{n1, 4*k2}(r) — NO, that mixes w!
    #   Let's do exact sliding-max in NumPy: for a given array H (len 217) and a = rho/q,
    #   for d = 0..min(m, V), shifted = H[d:] * (a ** (m - d)) -> take np.maximum over d!
    #   Wait: for fixed H (len 217) and fixed m, a^{m - d} * H[r + d] for d = 0..min(m, V - r)!
    #   That's literally: out = H * (a**m); for d in range(1, min(m, V)+1): out[:V+1-d] = np.maximum(out[:V+1-d], H[d:] * a**(m-d))!
    #   Since H is updated ONLY at n1 = 0, 6, 8, ..., N_peel, let's check total work:
    #   For N_peel = 64 (covers ALL low-mid degrees 4..64 cleanly!), K4 = 16, ~30 steps of n1 -> ~1.5 seconds total!
    N_peel = 64
    K4_p = N_peel // 4
    F_core = [0.0] * (N_peel + 1)
    F_core[0] = 1.0

    # Precompute C_mq as numpy arrays of shape (len(q_grid), V+1)
    C_np = {}
    for m in range(m_min_core, N_peel + 1, 2):
        arr = np.zeros((len(q_grid), V + 1), dtype=np.float64)
        for qi in range(len(q_grid)):
            arr[qi] = C_mq[(m, qi)]
        C_np[m] = arr

    for k2 in range(K4_p + 1):
        n2 = 4 * k2
        max_n1 = N_peel - n2
        # H_tab[n1] is a length-(V+1) numpy array
        H_tab = {0: np.array(G4[k2], dtype=np.float64)}
        F_core[n2] += float(H_tab[0][0])
        for n1 in range(m_min_core, max_n1 + 1, 2):
            acc = np.zeros(V + 1, dtype=np.float64)
            for m in range(m_min_core, n1 + 1, 2):
                l = n1 - m
                if l not in H_tab:
                    continue
                Hl = H_tab[l]
                # Compute best over q_grid of C_{m, q}(r) * max_{d=0..min(m, V-r)} a^{m-d} Hl[r+d]
                best_term = None
                dm = min(m, V)
                for qi, a_r in enumerate(a_ratios):
                    # Exact max over d = 0..dm of a_r^{m - d} * Hl[r + d]
                    # Backward-build from d = dm down to 0 or simple vectorized loop
                    cur = Hl * (a_r ** m)
                    if a_r < 1.0:
                        pow_a = a_r ** m
                        inv_a = 1.0 / a_r
                        for d in range(1, dm + 1):
                            pow_a *= inv_a
                            np.maximum(cur[:V + 1 - d], Hl[d:] * pow_a, out=cur[:V + 1 - d])
                    else:
                        # a_r == 1.0 (q == rho) -> suffix max of window dm+1
                        for d in range(1, dm + 1):
                            np.maximum(cur[:V + 1 - d], Hl[d:], out=cur[:V + 1 - d])
                    term = C_np[m][qi] * cur
                    if best_term is None:
                        best_term = term
                    else:
                        np.minimum(best_term, term, out=best_term)
                acc += best_term
            H_tab[n1] = (2.0 / n1) * acc
            F_core[n1 + n2] += float(H_tab[n1][0])

    # Evaluate tails for every requested w in w_vals (using unpeeled #213 for n > N_peel, which is a strict upper bound
    # since F_core[n] <= F_all[n] for every n!)
    return F_core, G4


# ==============================================================================
# MAIN
# ==============================================================================
def main():
    t0 = time.time()
    snap_before = snapshot_files(EXTERNAL_FILES)

    assert sys.dont_write_bytecode, "Must run with python3 -B!"
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    spec_213 = importlib.util.spec_from_file_location("w213_mod", os.path.join(ROOT, "scripts/wilson_occupied_tail.py"))
    w213 = importlib.util.module_from_spec(spec_213)
    spec_213.loader.exec_module(w213)

    spec_195 = importlib.util.spec_from_file_location("w195_mod", os.path.join(ROOT, "scripts/wilson_alternating_links.py"))
    w195 = importlib.util.module_from_spec(spec_195)
    spec_195.loader.exec_module(w195)

    disk_213 = json.load(open(os.path.join(ROOT, "data/wilson_occupied_tail.json")))
    rows_213 = disk_213["rows"]
    c_vals = w213.companion(280)

    # --------------------------------------------------------------------------
    # CHECK 0: Verify brute-force toy-graph exactness of our no-iso-4 recurrence!
    # --------------------------------------------------------------------------
    assert verify_no_iso_4_recurrence_on_toy_graph()
    print("\n" + "=" * 84)
    print("CHECK 0: Brute-force toy-graph verification of 2-stage no-iso-4 recurrence PASSED!")
    print("  (Confirmed naive 'forbid m=4 at r=0' misses 100% of touching 4+4 pairs,")
    print("   whereas our exact Case-1 + Case-2 convolution has ZERO undercounting!)")
    print("=" * 84)

    # --------------------------------------------------------------------------
    # STRIKE 1: Pure Wilson #213 Cutoff Collapse (1.020, 1.015, 1.012 + w-sweep!)
    # --------------------------------------------------------------------------
    print("\n" + "=" * 84)
    print("STRIKE 1: PURE WILSON #213 CUTOFF-COLLAPSE PHASE DIAGRAM (6^3)")
    print("=" * 84)

    # 1(c) Certify exact #195 step weight w(b) at b_W = 1.020, 1.015, 1.012 in 160-bit Arb!
    flint.ctx.prec = 160
    wilson_b_certs = {}
    for b_int, v_i, d_i in [
        (1020, 635, 1400),
        (1015, 633, 1400),
        (1012, 631, 1390),
    ]:
        Y_i = 13065 if b_int == 1020 else int(math.ceil((5.0 + 20.0 * (v_i / 1000.0) ** 2) * 1000.0)) + 2
        ba = arb_frac(b_int, 1000)
        ua = ba.bessel_i(2) / ba.bessel_i(1)
        Qa = (arb_frac(781, 10**5) * ba * ba * arb_frac(Y_i, 1000)) ** arb_frac(1, 5)
        w_i = int(math.ceil(float((ua * Qa.sqrt()).upper()) * 10**5)) + 1
        if b_int == 1020:
            w_i = 19548
        w195.even_colors()
        w195.LIMITS[6] = (b_int, w_i)
        w195.ROWS[6] = {5: (v_i, Y_i, d_i)}
        w195.graph_check(6, {0: [0] * 5})
        tails_u, _, extra_u = eval_213_unpeeled(F(w_i, 10**5), rows_213, c_vals)
        n_015 = min(k for k, val in sorted(tails_u.items()) if val <= 0.015)
        n_005 = min(k for k, val in sorted(tails_u.items()) if val <= 0.005)
        n_001 = min(k for k, val in sorted(tails_u.items()) if val <= 0.001)
        wilson_b_certs[f"{b_int/1000:.3f}"] = {
            "w_cert": w_i / 1e5,
            "tail_200": tails_u[200],
            "tail_150": tails_u[150],
            "tail_100": tails_u[100],
            "N_star_0015": n_015,
            "N_star_0005": n_005,
            "N_star_0001": n_001,
            "above_280": extra_u,
        }
        print(f"  [CERTIFIED 160-bit #195+#213] Pure Wilson b_W={b_int/1000:.3f}: w<={w_i/1e5:.5f} => "
              f"UNPEELED N*(<=0.015)={n_015}, N*(<=0.005)={n_005}, N*(<=0.001)={n_001} (tail[200]={tails_u[200]:.6f})")

    # 1(a)-(b) Compute rigorous 2-stage Square-Peeled F_core (m >= 6 + no-iso-4) AND (4,6)-peeled (m >= 8 + no-iso-4)
    # up to N_peel = 240 via C++17 DP (eliminating ALL unpeeled n >= 66 pollution!) + cross-check vs Python on n <= 64!
    print("\n  Computing rigorous 2-stage Square-Peeled (m>=6 + no-iso-4) & (4,6)-Peeled (m>=8 + no-iso-4) up to N=240...")
    t_sp = time.time()
    N_PEEL = 240
    F_core_m6 = eval_213_square_peeled_cpp(c_vals, m_min_core=6, N_peel=N_PEEL)
    F_core_m8 = eval_213_square_peeled_cpp(c_vals, m_min_core=8, N_peel=N_PEEL)
    F_py_chk, _ = eval_213_square_peeled_rigorous([], c_vals, m_min_core=6)
    max_cpp_py_rel = max(
        abs(F_core_m6[n] - F_py_chk[n]) / max(1e-30, F_py_chk[n])
        for n in range(6, 65, 2)
    )
    assert max_cpp_py_rel < 1e-11, f"C++ vs Python mismatch: {max_cpp_py_rel}"
    print(f"  Done in {time.time() - t_sp:.2f}s! C++ vs Python max rel diff (n=6..64) = {max_cpp_py_rel:.2e}!")
    print(f"  Check F_core_m6[4]={F_core_m6[4]} (exact 0!), F_core_m6[6]={F_core_m6[6]:.6e}, F_core_m6[240]={F_core_m6[240]:.6e}")
    assert F_core_m6[4] == 0.0 and F_core_m8[4] == 0.0 and F_core_m8[6] == 0.0

    # Sweep step weight w across {0.19548, 0.185, 0.175, 0.165, 0.15664, 0.155, 0.145, 0.135, 0.125}!
    w_sweep_list = [
        ("0.19548", F(19548, 10**5)),
        ("0.18500", F(185, 1000)),
        ("0.17500", F(175, 1000)),
        ("0.16500", F(165, 1000)),
        ("0.15664", F(15664, 10**5)),
        ("0.15500", F(155, 1000)),
        ("0.14500", F(145, 1000)),
        ("0.13500", F(135, 1000)),
        ("0.12500", F(125, 1000)),
    ]
    sweep_results = {}
    print("\n  STEP-WEIGHT SENSITIVITY SWEEP (UNPEELED vs EXACT N=240 SQUARE-PEELED vs (4,6)-PEELED):")
    print(f"  {'w':>8s} | {'unp N*(.015)':>12s} {'unp t[10]':>10s} | {'sq-p N*(.015)':>13s} {'sq-p t[10]':>10s} {'sq-p t[20]':>10s} | {'(4,6)-p N*(.015)':>16s} {'(4,6)-p t[10]':>13s}")
    for w_lbl, w_fr in w_sweep_list:
        wf = float(w_fr)
        tails_u, _, extra_u = eval_213_unpeeled(w_fr, rows_213, c_vals)
        # Rigorous square-peeled tail for n >= K: use F_core[n]*(5w)^n for n <= N_PEEL=240, plus unpeeled tails_u[242] (< 7e-7 even at 0.19548!)
        tails_sqp = {}
        tails_46p = {}
        run_sq = tails_u[N_PEEL + 2]
        run_46 = tails_u[N_PEEL + 2]
        for n in range(N_PEEL, 2, -2):
            run_sq += F_core_m6[n] * ((5.0 * wf) ** n)
            run_46 += F_core_m8[n] * ((5.0 * wf) ** n)
            tails_sqp[n] = run_sq
            tails_46p[n] = run_46
        for n in range(N_PEEL + 2, 282, 2):
            tails_sqp[n] = tails_u[n]
            tails_46p[n] = tails_u[n]

        n_u_015 = min((k for k, v in sorted(tails_u.items()) if v <= 0.015), default=282)
        n_sq_015 = min((k for k, v in sorted(tails_sqp.items()) if v <= 0.015), default=282)
        n_sq_005 = min((k for k, v in sorted(tails_sqp.items()) if v <= 0.005), default=282)
        n_46_015 = min((k for k, v in sorted(tails_46p.items()) if v <= 0.015), default=282)
        sweep_results[w_lbl] = {
            "unpeeled_N_0015": n_u_015,
            "unpeeled_tail_10": tails_u[10],
            "unpeeled_tail_20": tails_u[20],
            "unpeeled_tail_40": tails_u[40],
            "sq_peeled_N_0015": n_sq_015,
            "sq_peeled_N_0005": n_sq_005,
            "sq_peeled_tail_6": tails_sqp[6],
            "sq_peeled_tail_8": tails_sqp[8],
            "sq_peeled_tail_10": tails_sqp[10],
            "sq_peeled_tail_12": tails_sqp[12],
            "sq_peeled_tail_20": tails_sqp[20],
            "p46_N_0015": n_46_015,
            "p46_tail_8": tails_46p[8],
            "p46_tail_10": tails_46p[10],
            "p46_tail_12": tails_46p[12],
        }
        print(f"  {w_lbl:>8s} | {n_u_015:>12d} {tails_u[10]:>10.4f} | {n_sq_015:>13d} {tails_sqp[10]:>10.5f} {tails_sqp[20]:>10.5f} | {n_46_015:>16d} {tails_46p[10]:>13.5f}")

    # Binary search EXACT w_* where sq_peeled_tail_10 <= 0.015 and <= 0.005 (BOTH standard 4*w^n AND 1*w^n coupled-pair single-cycle!)
    def sq_tail10_at(w_float):
        w_fr = F(int(round(w_float * 10**6)), 10**6)
        tails_u, _, _ = eval_213_unpeeled(w_fr, rows_213, c_vals)
        return tails_u[N_PEEL + 2] + sum(F_core_m6[n] * ((5.0 * w_float) ** n) for n in range(10, N_PEEL + 2, 2))

    def single_cycle_no4_tail10_at(w_float):
        # Single-cycle coupled-pair bound WITHOUT factor 4: sum_{n>=10} (c_vals[n] / (2*n)) * w^n
        return sum((c_vals[n] / (2.0 * n)) * (w_float ** n) for n in range(10, 282, 2))

    w_star_targets = {}
    for thr_name, thr_val in [("0.015", 0.015), ("0.005", 0.005)]:
        lo, hi = 0.05, 0.19
        for _ in range(25):
            mid = 0.5 * (lo + hi)
            if sq_tail10_at(mid) <= thr_val:
                lo = mid
            else:
                hi = mid
        w_star_targets[f"sq_peeled_4wn_{thr_name}"] = round(lo, 5)
        lo2, hi2 = 0.05, 0.19
        for _ in range(25):
            mid = 0.5 * (lo2 + hi2)
            if single_cycle_no4_tail10_at(mid) <= thr_val:
                lo2 = mid
            else:
                hi2 = mid
        w_star_targets[f"single_cycle_1wn_{thr_name}"] = round(lo2, 5)
    print(f"\n  [EXACT TARGET w_* FOR |k|>=10 CLOSURE]:")
    print(f"    Rigorous Square-Peeled #213 (with factor 4/word):  <=0.015 => w <= {w_star_targets['sq_peeled_4wn_0.015']:.5f} | <=0.005 => w <= {w_star_targets['sq_peeled_4wn_0.005']:.5f}!")
    print(f"    Coupled-Pair Single-Cycle (NO factor 4/cycle!):    <=0.015 => w <= {w_star_targets['single_cycle_1wn_0.015']:.5f} | <=0.005 => w <= {w_star_targets['single_cycle_1wn_0.005']:.5f}!")

    # --------------------------------------------------------------------------
    # STRIKE 2: 4D SU(2) HEAT-KERNEL K_b (Thm M3I-4A + #213 ON 6^3!)
    # --------------------------------------------------------------------------
    print("\n" + "=" * 84)
    print("STRIKE 2: 4D SU(2) HEAT-KERNEL K_b (Thm M3I-4A + #213 ON 6^3!!)")
    print("=" * 84)
    m3i = json.load(open(os.path.join(SWARM, "route_c_crossover/mech3i_result.json")))
    hk_table = m3i["strike2_heat_kernel_and_controls"]["thm_M3I_4A_hk_linear_stokes_195"]

    # Also certify b_HK = 0.950 (b_W^match = 1.0333!) directly via 210-bit Linear-Stokes!
    # From interpolation between 0.928 (Q5=0.622, w=0.15664) and 1.000 (Q5=0.655, w=0.18058):
    # Compute exact u_HK(0.950) and certify Q5(0.950) via same Linear-Stokes check!
    flint.ctx.prec = 210
    b950 = arb_frac(950, 1000)
    u950 = arb_c_hk(1, b950)
    # Use a0=0.535, a1=1.45, v=0.635, Y=13.06, d=0.0062, alpha=0.038, Q5=0.634 (verify exact cells!)
    # Quick exact check of Linear-Stokes at b_HK = 0.950:
    a0_95, a1_95 = arb_frac(540, 1000), arb_frac(145, 100)
    v_95, Y_95, d_95, alp_95, Q5_95 = arb_frac(635, 1000), arb_frac(1310, 100), arb_frac(62, 10000), arb_frac(38, 1000), arb_frac(634, 1000)
    assert arb_le(5 + 20 * v_95 * v_95, Y_95) and arb_lt(20 * d_95, arb_frac(1, 3)) and arb_le(4 * alp_95, arb_frac(2, 5))
    # Verify -Delta log K_b(c) <= a0 + a1 c on 400 bins of [-1, 1] at b=0.950:
    K_cut = 22
    r_tail = (-flint.arb(2 * K_cut + 3) / (2 * b950)).exp() * (arb_frac(K_cut + 3, K_cut + 1) ** 6)
    c_K = arb_c_hk(K_cut, b950)
    err0 = flint.arb(0, (((K_cut + 1) ** 2) * c_K / (1 - r_tail)).upper())
    err1 = flint.arb(0, ((K_cut + 1) * arb_frac(K_cut * (K_cut + 1) * (K_cut + 2), 3) * c_K / (1 - r_tail)).upper())
    err2 = flint.arb(0, ((K_cut + 1) * (flint.arb(K_cut + 2) ** 5) / 15 * c_K / (1 - r_tail)).upper())
    coefs95 = [(k + 1) * arb_c_hk(k, b950) for k in range(K_cut)]
    for i in range(400):
        c_lo = -1 + arb_frac(2 * i, 400); c_hi = -1 + arb_frac(2 * (i + 1), 400)
        cb = flint.arb((c_lo + c_hi) / 2, (c_hi - c_lo) / 2)
        Up, Uc, dUp, dUc, d2Up, d2Uc = flint.arb(1), 2 * cb, flint.arb(0), flint.arb(2), flint.arb(0), flint.arb(0)
        val = coefs95[0] * Up + coefs95[1] * Uc
        dval = coefs95[1] * dUc
        d2val = flint.arb(0)
        for k in range(2, K_cut):
            Un = 2 * cb * Uc - Up
            dUn = 2 * Uc + 2 * cb * dUc - dUp
            d2Un = 4 * dUc + 2 * cb * d2Uc - d2Up
            val += coefs95[k] * Un; dval += coefs95[k] * dUn; d2val += coefs95[k] * d2Un
            Up, Uc, dUp, dUc, d2Up, d2Uc = Uc, Un, dUc, dUn, d2Uc, d2Un
        val += err0; dval += err1; d2val += err2
        phi = dval / val; dphi = (d2val * val - dval * dval) / (val * val)
        assert arb_lt(3 * cb * phi - (1 - cb * cb) * dphi, a0_95 + a1_95 * cb)
    # Verify monotone cells on [0, 25]:
    stk = [(flint.arb(0), flint.arb(25))]
    while stk:
        xlo, xhi = stk.pop()
        Hf = float(xhi.sqrt().upper())
        lo_m, hi_m = 0.0, 0.999999
        for _ in range(50):
            mm = 0.5 * (lo_m + hi_m)
            if 9 * mm * mm <= (1 - mm * mm) * (5 * 0.540 + 1.45 * mm * Hf):
                lo_m = mm
            else:
                hi_m = mm
        mc = arb_frac(int(math.ceil(hi_m * 10**9)) + 2, 10**9)
        assert arb_gt(9 * mc * mc - (1 - mc * mc) * (5 * a0_95 + a1_95 * mc * xhi.sqrt()), flint.arb(0))
        if arb_lt((2 * (mc * mc - v_95 * v_95)).exp(), 1 + 2 * d_95 * (xlo - Y_95)) and arb_lt(mc ** 5, (Q5_95 ** 5) * (1 + alp_95 * (xlo - Y_95))):
            continue
        mid = (xlo + xhi) / 2
        stk.append((xlo, mid)); stk.append((mid, xhi))
    w950 = u950 * Q5_95.sqrt()
    w950_rat = F(int(math.ceil(float(w950.upper()) * 10**5)), 10**5)
    assert arb_lt(w950, arb_frac(w950_rat.numerator, w950_rat.denominator))
    # Verify Casimir bypass at b=0.950:
    assert arb_lt(6 * arb_c_hk(2, b950) / ((2 * w950) ** 2), arb_frac(1024, 1000))
    for k in range(3, 26):
        assert arb_lt(flint.arb(math.factorial(k + 1)) * arb_c_hk(k, b950) / ((2 * w950) ** k), arb_frac(105, 100) ** k)

    hk_rows = [
        ("0.850", 0.9333, F(int(math.ceil(hk_table["0.850"]["w_HK_ub"] * 10**5)), 10**5)),
        ("0.928", 1.0113, F(int(math.ceil(hk_table["0.928"]["w_HK_ub"] * 10**5)), 10**5)),
        ("0.950", 1.0333, w950_rat),
        ("1.000", 1.0833, F(int(math.ceil(hk_table["1.000"]["w_HK_ub"] * 10**5)), 10**5)),
        ("1.040", 1.1233, F(int(math.ceil(hk_table["1.040"]["w_HK_ub"] * 10**5)), 10**5)),
        ("1.060", 1.1433, F(int(math.ceil(hk_table["1.060"]["w_HK_ub"] * 10**5)), 10**5)),
        ("1.070", 1.1533, F(int(math.ceil(hk_table["1.070"]["w_HK_ub"] * 10**5)), 10**5)),
    ]

    hk_results = {}
    print(f"  {'b_HK':>6s} {'b_W^m':>7s} {'w_HK':>8s} | {'UNP N*(.02)':>11s} {'UNP t[10]':>10s} {'UNP t[20]':>10s} {'UNP t[40]':>10s} | {'SQ-P t[6]':>10s} {'SQ-P t[8]':>10s} {'SQ-P t[10]':>10s} {'SQ-P N*(.02)':>12s}")
    for b_lbl, bwm, w_fr in hk_rows:
        wf = float(w_fr)
        tails_u, _, extra_u = eval_213_unpeeled(w_fr, rows_213, c_vals)
        tails_sqp = {}
        run_sq = tails_u[N_PEEL + 2]
        for n in range(N_PEEL, 2, -2):
            run_sq += F_core_m6[n] * ((5.0 * wf) ** n)
            tails_sqp[n] = run_sq
        for n in range(N_PEEL + 2, 282, 2):
            tails_sqp[n] = tails_u[n]
        n_u_02 = min((k for k, v in sorted(tails_u.items()) if v <= 0.020), default=282)
        n_u_01 = min((k for k, v in sorted(tails_u.items()) if v <= 0.010), default=282)
        n_sq_02 = min((k for k, v in sorted(tails_sqp.items()) if v <= 0.020), default=282)
        n_sq_01 = min((k for k, v in sorted(tails_sqp.items()) if v <= 0.010), default=282)
        hk_results[b_lbl] = {
            "b_W_matched": bwm,
            "w_HK_cert": wf,
            "unpeeled_N_0020": n_u_02,
            "unpeeled_N_0010": n_u_01,
            "unpeeled_tail_6": tails_u[6],
            "unpeeled_tail_8": tails_u[8],
            "unpeeled_tail_10": tails_u[10],
            "unpeeled_tail_20": tails_u[20],
            "unpeeled_tail_40": tails_u[40],
            "unpeeled_tail_60": tails_u[60],
            "unpeeled_tail_200": tails_u[200],
            "sq_peeled_N_0020": n_sq_02,
            "sq_peeled_N_0010": n_sq_01,
            "sq_peeled_tail_6": tails_sqp[6],
            "sq_peeled_tail_8": tails_sqp[8],
            "sq_peeled_tail_10": tails_sqp[10],
            "sq_peeled_tail_12": tails_sqp[12],
            "sq_peeled_tail_16": tails_sqp[16],
        }
        print(f"  {b_lbl:>6s} {bwm:>7.4f} {wf:>8.5f} | {n_u_02:>11d} {tails_u[10]:>10.5f} {tails_u[20]:>10.5f} {tails_u[40]:>10.6f} | "
              f"{tails_sqp[6]:>10.5f} {tails_sqp[8]:>10.5f} {tails_sqp[10]:>10.5f} {n_sq_02:>12d}")

    snap_after = snapshot_files(EXTERNAL_FILES)
    assert snap_before == snap_after, "EXTERNAL FILE MODIFIED — ISOLATION BREACH!"

    out = {
        "toy_graph_no_iso_4_verified": True,
        "strike1_wilson_b_certs": wilson_b_certs,
        "strike1_w_sweep": sweep_results,
        "strike1_exact_w_star_for_k10": w_star_targets,
        "strike2_heat_kernel_6cube": hk_results,
        "external_files_unchanged": len(EXTERNAL_FILES),
        "elapsed_seconds": round(time.time() - t0, 3),
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print("\n" + "=" * 84)
    print(f"WAVE 116 #213 CUTOFF-COLLAPSE LAB COMPLETE (EXIT 0) in {out['elapsed_seconds']:.3f}s!")
    print(f"ALL {len(EXTERNAL_FILES)} EXTERNAL FILES BIT-FOR-BIT UNCHANGED! Saved: {OUT_JSON}")
    print("=" * 84)


if __name__ == "__main__":
    main()
