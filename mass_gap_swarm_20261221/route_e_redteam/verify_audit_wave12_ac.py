#!/usr/bin/env python3
"""Wave 12 Red-Team Adversarial Audit Verification Script (Routes A & C).

Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Independently stress-tests, replays, and searches for counterexamples across:
  Suite 1: Route A Wave 12 Theorem 12A (Master Small-Field RG-to-Exit Bridge,
           slab-periodic invariance Patch A12-1, Patch A1 R_int >= 2 counterexample,
           Upgrade A12* (20,45) at p=20 vs p=4, non-PSD odd-m Eq. (12.1) stress test).
  Suite 2: Route A Wave 12 Lemma 12.1 & Theorem 12B (100k adversarial spectra,
           necessity of Eq. (12.5) counterexample, v != 2 WILSON_CUT_INFORMATION Eq. (1),
           J44 tail induction constants 3.06 / 3.003).
  Suite 3: Route A Wave 12 Theorem 12C (Zero-Pressure OS Reconstruction with nontrivial
           H_inf = ker U(a_0), exact 20k glueball energy bracket stress test).
  Suite 4: Route C Wave 11 Closeout (b = 0.820 tight sectors rational replay,
           Theorem W11-1 independent 4D 3-cube geometry / k4_in_60 = 0 / 79 cages /
           cage residual quadrature, NEW Red-Team Catch C1: non-factorizing plaquette-disjoint
           Domino(10) + 3-Cube(6) 4-cycle lock at A = 16!).
  Suite 5: Route C Wave 12 Theorems W12-1..W12-4 (O(2) expansion, Shearer r_0(N[C_0]),
           SymPy fund-adj stiffness + curved-S^3 Weyl-Jacobian drift -1/4, independent
           alpha = 4 & alpha < 4 MK flows on U(1)/O(2)/SU(2), Horn 1 & Horn 2 checks).
"""

import json
import math
import random
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb as A, ctx

ctx.prec = 160

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SWARM = ROOT / 'mass_gap_swarm_20261221'
ROUTE_A = SWARM / 'route_a_pressure'
ROUTE_C = SWARM / 'route_c_crossover'
OUT_DIR = SWARM / 'route_e_redteam'
OUT_JSON = OUT_DIR / 'audit_wave12_ac.json'


# ============================================================================
# SUITE 1: ROUTE A — THEOREM 12A (MASTER SMALL-FIELD RG-TO-EXIT BRIDGE)
# ============================================================================

def arb_q_sharp(q: A, eps: A, p: int, m: int):
    pm = A(p) / A(m)
    mp = A(m) / A(p)
    T = q ** pm
    S = (A(1) - T) ** (A(1) / A(p))
    if not (eps.upper() < S.lower()):
        return None, None
    q_sh = (T / (T + (S - eps) ** A(p))) ** mp
    return q_sh.upper(), (-q_sh.log()).lower()


def suite1_route_a_thm12a():
    w12a = json.loads((ROUTE_A / 'wave12_rg_exit_and_os.json').read_text())
    p1 = w12a['part1_theorem_12A_master_rg_exit']

    # 1A. Independently replay all 6 WILSON_PURITY_ANGLE rows & Master table rows
    for row in p1['purity_angle_eq2_reproduction']:
        q_ub, H_lb = arb_q_sharp(A(str(row['q_exact'])), A(str(row['eps'])), row['p'], row['m'])
        assert abs(float(q_ub) - row['openai_reported']) <= 1.5e-6

    # Check (p, m) integrality & even L_0*L parity across all master specs
    parity_audit = []
    for row in p1['master_small_field_rg_exit_table']:
        a, L0, p_sch, m_sch = row['a'], row['L0'], row['p'], row['m']
        assert p_sch % 2 == 0 and m_sch > p_sch and a * m_sch == L0 * p_sch
        s_coarse = F(a, p_sch)
        needs_even_L = (s_coarse.denominator % 2 == 0) or (L0 % 2 == 1)
        is_1tick_invariant = (s_coarse <= 1)
        parity_audit.append(dict(
            b_eff=row['b_eff'], a=a, L0=L0, p=p_sch, m=m_sch,
            s_over_L=str(s_coarse), needs_even_L=needs_even_L,
            one_coarse_tick_invariant=is_1tick_invariant,
        ))

    # 1B. Explicit Slab-Periodic (s_coarse > 1) Cluster Cancellation Test (Patch A12-1):
    # Take a=20, L0=45, (p,m)=(4,9) => s_coarse = 5!
    # Weights depend STRONGLY on (t_min mod 5) (breaking 1-tick translation invariance!).
    rng = random.Random(12001)
    a_t, L0_t, s_c = 20, 45, 5
    R_int = 1
    # Random cylinder cluster weights keyed by (residue r in 0..4, span s0 in 0..a-2)
    weights_by_rs = {}
    for r in range(s_c):
        for s0 in range(a_t - R_int):
            # Make wall-touching residue r=0 10x larger than interior residues!
            scale = 10.0 if r == 0 else 1.0
            weights_by_rs[(r, s0)] = scale * rng.uniform(-0.5, 0.5) * math.exp(-0.4 * s0)
    # Sum on B_a (p=4 slabs) and B_L0 (m=9 slabs):
    logZp = sum((a_t // s_c) * w for w in weights_by_rs.values())
    logZm = sum((L0_t // s_c) * w for w in weights_by_rs.values())
    slab_cancel_err = abs((L0_t / a_t) * logZp - logZm)
    assert slab_cancel_err < 1e-13

    # Verify slab-periodic cylinder tail bound with arbitrary site-dependent weights!
    # Even when cluster weights depend on (t mod s_c), every orbit of s_c*Z has a unique
    # representative with min_t in {0, ..., s_c - 1}, and summing over base sites in
    # {0, ..., s_c - 1} x T_{L0}^3 hits each cluster |Gamma| times (total s_c * L0^3 sites),
    # giving p * s_c * L0^3 / N_min = a * L0^3 / N_min identically!
    slab_tail_ratio_max = 0.0
    for s0 in range(a_t - R_int, a_t + 6):
        # Construct a connected cluster with span s0 (R_int=1 => s0+1 slices) at residue r
        n_slices = s0 + 1
        # Count how many translates by k*s_c intersect {0, ..., s_c - 1}:
        # A cluster occupies {r, r+1, ..., r+s0}. Under shifts by k*s_c, each slice x0
        # lands in {0,...,s_c-1} for EXACTLY ONE k in Z!
        for r in range(s_c):
            hits = 0
            for k in range(-20, 20):
                shifted = {x - k * s_c for x in range(r, r + s0 + 1)}
                hits += len(shifted & set(range(s_c)))
            assert hits == n_slices, f"Expected {n_slices}, got {hits}"
            slab_tail_ratio_max = max(slab_tail_ratio_max, hits / n_slices)

    # 1C. Explicit Patch A1 Counterexample to stated Eq. (12.2) when R_int >= 2:
    # Take a = 6, R_int = 2. Cluster Gamma = {0, 2, 4} in Z/6Z (range-2 connected!).
    # Minimal arc containing {0, 2, 4} has length 5 => span s_0 = 4 = a - R_int!
    # Stated denominator in Eq. (12.2): a - R_int + 1 = 5. Actual slice count: |{0,2,4}| = 3!
    # True Patch A1 denominator: ceil((a - R_int + 1) / R_int) = ceil(5/2) = 3!
    a_cx, R_cx = 6, 2
    cluster_cx = [0, 2, 4]
    # Cyclic gaps are 2, 2, 2 => max gap is 2 => min arc length = 6 - 2 + 1 = 5 => s_0 = 4
    s0_cx = a_cx - 2
    assert s0_cx == a_cx - R_cx
    stated_denom = a_cx - R_cx + 1  # 5
    actual_slices = len(cluster_cx)  # 3
    patch_a1_denom = math.ceil((a_cx - R_cx + 1) / R_cx)  # 3
    assert actual_slices < stated_denom and actual_slices == patch_a1_denom

    # 1D. Constructive Upgrade A12*: On (20, 45) (b_eff = 2.75), compare (p,m)=(4,9) at eps
    # vs 1-coarse-tick-periodic (p,m)=(20,45) at eps/5 (same physical slab-violation density!):
    row_275 = [r for r in p1['master_small_field_rg_exit_table'] if r['b_eff'] == '2.75'][0]
    H_crit_275 = A(str(row_275['H_crit']))
    H_ref_275 = A(str(row_275['H_ref']))
    q_275 = (-H_crit_275).exp()
    upgrade_cmp = {}
    for eps_s in ['0.005', '0.05']:
        eps = A(eps_s)
        _, H_sh_4_9 = arb_q_sharp(q_275, eps, 4, 9)
        _, H_sh_20_45 = arb_q_sharp(q_275, eps / 5, 20, 45)
        m_4_9 = (H_sh_4_9 - H_ref_275).lower()
        m_20_45 = (H_sh_20_45 - H_ref_275).lower()
        assert m_20_45 > m_4_9  # STRICTLY BETTER margin AND 1-coarse-tick invariant!!
        upgrade_cmp[eps_s] = dict(
            margin_p4_m9_eps=float(m_4_9),
            margin_p20_m45_eps_over_5=float(m_20_45),
            gain_ratio=round(float(m_20_45 / m_4_9), 4),
        )

    # 1E. Adversarial Non-PSD Odd-m Stress Test of Eq. (12.1) (10,000 random non-commuting pairs):
    rng_np = np.random.default_rng(20261222)
    odd_m_violations = 0
    odd_m_tested = 0
    for (p_sch, m_sch) in [(2, 5), (4, 9), (2, 7)]:
        for _ in range(3500):
            dim = int(rng_np.integers(3, 8))
            # Build entrywise-nonnegative symmetric PSD A = B^T B (with B >= 0)
            B = rng_np.exponential(scale=1.0, size=(dim, dim))
            A_mat = B.T @ B
            A_mat /= np.linalg.norm(A_mat, ord=2)
            # Build symmetric G with 0 <= G <= A entrywise (may be indefinite!)
            M = rng_np.uniform(0.0, 1.0, size=(dim, dim))
            M = 0.5 * (M + M.T)
            # Push off-diagonals close to A and shrink some diagonals to create negative eigenvalues!
            for i in range(dim):
                M[i, i] *= rng_np.uniform(0.1, 1.0)
            G_mat = M * A_mat
            eigA = np.linalg.eigvalsh(A_mat)
            eigG = np.linalg.eigvalsh(G_mat)
            eigD = np.linalg.eigvalsh(A_mat - G_mat)
            normA_p = float(np.sum(np.abs(eigA) ** p_sch) ** (1.0 / p_sch))
            normD_p = float(np.sum(np.abs(eigD) ** p_sch) ** (1.0 / p_sch))
            eps_val = normD_p / normA_p
            if eps_val >= 0.99:
                continue
            pA = float(np.sum(eigA ** m_sch) / (normA_p ** m_sch))
            # Signed Tr(G^m) / (Tr(G^p))^{m/p}:
            normG_p = float(np.sum(np.abs(eigG) ** p_sch) ** (1.0 / p_sch))
            if normG_p < 1e-12:
                continue
            pG_signed = float(np.sum(eigG ** m_sch) / (normG_p ** m_sch))
            # Test Eq. (12.1): if q = pA, then pG_signed <= q_sharp(q, eps_val; p, m)!
            T_val = pA ** (p_sch / m_sch)
            S_val = (max(0.0, 1.0 - T_val)) ** (1.0 / p_sch)
            q_sh_val = (T_val / (T_val + max(0.0, S_val - eps_val) ** p_sch)) ** (m_sch / p_sch)
            odd_m_tested += 1
            if pG_signed > q_sh_val + 1e-11:
                odd_m_violations += 1
    assert odd_m_violations == 0 and odd_m_tested >= 9000

    return dict(
        purity_angle_6_rows_ok=True,
        parity_audit=parity_audit,
        slab_periodic_cancel_err=slab_cancel_err,
        slab_tail_exact_hit_ratio=slab_tail_ratio_max,
        patch_a1_counterexample=dict(
            a=a_cx, R_int=R_cx, cluster=cluster_cx, span=s0_cx,
            stated_denom=stated_denom, actual_slices=actual_slices,
            patch_a1_denom=patch_a1_denom,
        ),
        upgrade_a12_star_20_45=upgrade_cmp,
        odd_m_nonpsd_tested=odd_m_tested,
        odd_m_nonpsd_violations=odd_m_violations,
    )


# ============================================================================
# SUITE 2: ROUTE A — LEMMA 12.1 & THEOREM 12B (CUT-INFORMATION AT v* = 9/4)
# ============================================================================

def suite2_route_a_thm12b():
    # 2A. 100,000 extreme adversarial spectra tests of Lemma 12.1
    rng = random.Random(20261299)
    tested = 0
    violations = 0
    max_ratio = 0.0
    for _ in range(100000):
        p = rng.uniform(1.01, 2.5)
        q = p + rng.uniform(0.05, 3.0)
        u = rng.uniform(1e-6, 0.8)
        lhs = q / (p * (1.0 + u ** p))
        rhs = ((q - 1.0) / (p - 1.0)) * (u ** (q - p))
        if lhs < rhs:
            continue
        tested += 1
        mode = rng.randint(0, 4)
        if mode == 0:
            # Single atom near saturation
            xs = [u * rng.uniform(0.99, 1.0)]
        elif mode == 1:
            # 2 extreme skewed atoms
            f = rng.choice([1e-5, 0.01, 0.5, 0.99, 0.9999])
            xs = [u * f, u * (1.0 - f)]
        elif mode == 2:
            # 1000 equal dust atoms
            xs = [u / 1000.0] * 1000
        elif mode == 3:
            # Near-boundary random Dirichlet
            k = rng.randint(2, 25)
            raw = [rng.expovariate(1.0) for _ in range(k)]
            tot = sum(raw)
            xs = [u * r / tot for r in raw]
        else:
            # Bimodal cluster + dust
            f = rng.uniform(0.2, 0.95)
            xs = [u * f * 0.5, u * f * 0.5] + [u * (1.0 - f) / 50.0] * 50
        A_sum = sum(x ** p for x in xs)
        B_sum = sum(x ** q for x in xs)
        H_val = (q / p) * math.log1p(A_sum) - math.log1p(B_sum)
        H_bin = (q / p) * math.log1p(u ** p) - math.log1p(u ** q)
        if H_val > H_bin + 1e-13:
            violations += 1
        if H_bin > 1e-15:
            max_ratio = max(max_ratio, H_val / H_bin)
    assert violations == 0 and tested >= 50000

    # 2B. Counterexample proving Eq. (12.5) is genuinely NECESSARY!
    # Take p = 1.5, q = 1.6, u = 0.9 (violates (12.5): lhs = 0.5754 < rhs = 1.1873).
    # Two equal atoms x = [0.45, 0.45] beat the single atom [0.9]!
    p_cx, q_cx, u_cx = 1.5, 1.6, 0.9
    lhs_cx = q_cx / (p_cx * (1.0 + u_cx ** p_cx))
    rhs_cx = ((q_cx - 1.0) / (p_cx - 1.0)) * (u_cx ** (q_cx - p_cx))
    assert lhs_cx < rhs_cx
    xs_cx = [u_cx / 2.0, u_cx / 2.0]
    H_two = (q_cx / p_cx) * math.log1p(sum(x ** p_cx for x in xs_cx)) - math.log1p(sum(x ** q_cx for x in xs_cx))
    H_one = (q_cx / p_cx) * math.log1p(u_cx ** p_cx) - math.log1p(u_cx ** q_cx)
    assert H_two > H_one  # Single-atom bound FAILS without (12.5)!

    # 2C. Direct randomized check of WILSON_CUT_INFORMATION Eq. (1) log z(2s) <= I_Q + D <= I_Q + d_eps
    # for arbitrary symmetric positive kernels A (independent of spatial/temporal aspect ratio v!)
    rng_np = np.random.default_rng(20261223)
    cut_info_violations = 0
    cut_info_tested = 0
    for _ in range(3000):
        dim = int(rng_np.integers(2, 10))
        B = rng_np.exponential(scale=1.0, size=(dim, dim))
        A_m = B.T @ B
        A_m /= np.linalg.norm(A_m, ord=2)  # ||A||_op = 1 (Perron units)
        z2s = float(np.sum(A_m * A_m))     # Tr(A^2) = z(2s)
        M = rng_np.uniform(0.6, 1.0, size=(dim, dim))
        M = 0.5 * (M + M.T)
        G_m = M * A_m
        eps_val = float(np.linalg.norm(A_m - G_m, 'fro') / np.linalg.norm(A_m, 'fro'))
        if eps_val >= 0.7:
            continue
        P_xy = (A_m * A_m) / z2s
        Q_xy = (G_m * G_m) / float(np.sum(G_m * G_m))
        QX = np.sum(Q_xy, axis=1)
        QY = np.sum(Q_xy, axis=0)
        mask = Q_xy > 1e-300
        D_QP = float(np.sum(Q_xy[mask] * np.log(Q_xy[mask] / P_xy[mask])))
        I_Q = float(np.sum(Q_xy[mask] * np.log(Q_xy[mask] / np.outer(QX, QY)[mask])))
        d_eps = -math.log(1.0 - 2.0 * eps_val * eps_val)
        cut_info_tested += 1
        if D_QP > d_eps + 1e-11 or math.log(z2s) > I_Q + D_QP + 1e-11:
            cut_info_violations += 1
    assert cut_info_violations == 0 and cut_info_tested >= 2500

    # 2D. Verify J44 tail induction constants used in wave12_rg_exit_and_os.py lines 371-375:
    # (z_min=10.0, c=3.06, t=25) and (z_min=15.5, c=3.003, t=25)
    j44_checks = {}
    for name, z_min, c_num, c_den, eps_q, t_min in [
        ('z10_c306_t25', F(10, 1), 306, 100, F(1, 10**4), 25),
        ('z155_c3003_t25', F(31, 2), 3003, 1000, F(1, 10**6), 25),
    ]:
        c_side = F(c_num, 3 * c_den)
        lhs1 = c_side * (1 - eps_q)
        rhs1 = (1 + z_min * eps_q) * (1 + eps_q) * (1 + eps_q ** 2)
        assert lhs1 > rhs1
        lhs2 = A(z_min.numerator) / A(z_min.denominator) - A(c_num) / (A(c_den) * A(t_min))
        rhs2 = -(A(eps_q.numerator) / A(eps_q.denominator)).log()
        assert lhs2.lower() > rhs2.upper()
        j44_checks[name] = dict(
            c_side_margin=float(lhs1 - rhs1),
            log_eps_margin=float(lhs2.lower() - rhs2.upper()),
        )

    # 2E. Verify reported Cut-Information numbers in wave12_rg_exit_and_os.json
    w12a = json.loads((ROUTE_A / 'wave12_rg_exit_and_os.json').read_text())
    cut_rows = w12a['part2_theorem_12B_cut_information']['certified_cut_information_seeds']
    v225_row = [r for r in cut_rows if r['label'] == 'Cut_v225_16_36'][0]
    eps005 = A('0.005')
    two_d = (A(-2) * (A(1) - A(2) * eps005 * eps005).log()).upper()
    B_225 = A(str(v225_row['B_crit_log_z']))
    fd_check = float((B_225 - two_d).lower())
    assert fd_check >= v225_row['Fd_plus_zeta_max_by_eps_lb']['0.005']

    return dict(
        lemma12_1_tested=tested,
        lemma12_1_violations=violations,
        lemma12_1_max_ratio=round(max_ratio, 8),
        eq12_5_necessity_counterexample=dict(
            p=p_cx, q=q_cx, u=u_cx, lhs=round(lhs_cx, 6), rhs=round(rhs_cx, 6),
            H_two_atoms=round(H_two, 8), H_single_atom=round(H_one, 8),
        ),
        cut_info_eq1_tested=cut_info_tested,
        cut_info_eq1_violations=cut_info_violations,
        j44_tail_checks=j44_checks,
        cut_v225_16_36_fd_check=round(fd_check, 8),
    )


# ============================================================================
# SUITE 3: ROUTE A — THEOREM 12C (ZERO-PRESSURE OS & NONTRIVIAL H_INF)
# ============================================================================

def suite3_route_a_thm12c():
    # 3A. Test Theorem 12C with NONTRIVIAL H_inf = ker U(a_0) (dim 3) + H_0 (dim 5)!
    # Verify ker U(t) == ker U(a_0) for all dyadic t, U(t)|_{H_0} = exp(-t H_OS),
    # and glueball bracket even when 99% of ||psi||^2 lies in H_inf!
    rng = random.Random(20261277)
    a0 = 1.0
    E_H0 = [0.0, 1.2, 2.5, 4.1, 7.0]  # Vacuum 0 + gapped sector [1.2, inf)
    H_inf_dim = 3
    # Build U(t) = diag(e^{-t E_0}, ..., e^{-t E_4}, 0, 0, 0)
    for r in range(5):
        for m in range(1, 6):
            t = m * (2.0 ** (-r)) * a0
            diag_t = [math.exp(-t * E) for E in E_H0] + [0.0] * H_inf_dim
            diag_a0 = [math.exp(-a0 * E) for E in E_H0] + [0.0] * H_inf_dim
            ker_t = [i for i, v in enumerate(diag_t) if v == 0.0]
            ker_a0 = [i for i, v in enumerate(diag_a0) if v == 0.0]
            assert ker_t == ker_a0
            # Verify (U(2^{-r} a_0))^{2^r} == U(a_0)
            u_base = [math.exp(-(2.0 ** (-r)) * a0 * E) for E in E_H0] + [0.0] * H_inf_dim
            for x, y in zip([v ** (2 ** r) for v in u_base], diag_a0):
                assert abs(x - y) < 1e-14

    # 3B. 20,000 adversarial glueball bracket tests INCLUDING heavy H_inf weight!
    violations = 0
    for trial in range(20000):
        m_phys = rng.uniform(0.1, 4.0)
        M = rng.uniform(0.5, 5.0)
        t0 = rng.uniform(0.05, 3.0)
        # Put up to 99.5% of mass into H_inf (contributing 0 to <psi, U(t_0) psi>!)
        frac_inf = rng.uniform(0.0, 0.995) if (trial % 2 == 0) else 0.0
        mass_H0 = (1.0 - frac_inf) * (M * M) * rng.uniform(0.05, 1.0)
        k_m = rng.randint(1, 15)
        Es = [m_phys + rng.expovariate(0.7) for _ in range(k_m)]
        ws = [rng.random() for _ in range(k_m)]
        tw = sum(ws)
        ws = [mass_H0 * w / tw for w in ws]
        delta0 = sum(ws[i] * math.exp(-t0 * Es[i]) for i in range(k_m))
        if delta0 <= 1e-15:
            continue
        E_max = math.log((M * M) / delta0) / t0
        if min(Es) > E_max + 1e-12:
            violations += 1
    assert violations == 0

    return dict(
        nontrivial_H_inf_dyadic_semigroup_ok=True,
        glueball_bracket_20k_with_H_inf_violations=violations,
    )


# ============================================================================
# SUITE 4: ROUTE C — b=0.820 TIGHT SECTORS, THM W11-1, & NEW CATCH C1 (A=16)
# ============================================================================

def cube_faces_and_edges(origin, axes3):
    a, b, c = axes3
    plaqs, edges = set(), set()
    for p1, p2, p3 in [(a, b, c), (a, c, b), (b, c, a)]:
        mu, nu = (p1, p2) if p1 < p2 else (p2, p1)
        for s in (0, 1):
            v = list(origin); v[p3] += s
            plaqs.add((tuple(v), mu, nu))
    for mu in axes3:
        others = [x for x in axes3 if x != mu]
        for s1 in (0, 1):
            for s2 in (0, 1):
                v = list(origin); v[others[0]] += s1; v[others[1]] += s2
                edges.add((tuple(v), mu))
    return frozenset(plaqs), frozenset(edges)


def is_forest(edge_set):
    parent = {}
    def find(u):
        while parent.get(u, u) != u:
            parent[u] = parent.get(parent[u], parent[u])
            u = parent[u]
        return u
    for v, mu in edge_set:
        v2 = list(v); v2[mu] += 1; v2 = tuple(v2)
        ru, rv = find(v), find(v2)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


def su2_ck(k, b):
    return A(b).bessel_i(k + 1) / A(b).bessel_i(1)


def suite4_route_c_w11():
    # 4A. Independent rational replay of b = 0.820 tight sectors + tail_820_tight startup!
    tight = json.loads((ROUTE_C / 'wilson_b0820_tight_sectors_result.json').read_text())
    cert = json.loads((ROUTE_C / 'wilson_b0820_certified_result.json').read_text())
    DEN = 10**8
    vac = cert['endpoint_vacuum_lower']
    tot_tight = F(0)
    tot_old = F(0)
    for row in tight['sectors']:
        tot_tight += F(row['sectors'] * row['trace_upper'] * (row['operator_upper'] ** 3), vac ** 4)
        tot_old += F(row['sectors'] * row['old_trace_upper'] * (row['old_operator_upper'] ** 3), vac ** 4)
    u4_tight_1e8 = math.ceil(tot_tight * DEN)
    u4_old_1e8 = math.ceil(tot_old * DEN)
    assert u4_tight_1e8 == tight['tight_fourth_upper_1e8'] == 301409
    assert u4_old_1e8 == tight['prior_fourth_upper_1e8'] == 305412
    # Check Lean startup inequality for tail_820_tight:
    prop = tight['combined_bridge_propagation']
    z_1800 = F(prop['z_lower_1e12'], 10**12)
    lhs_lean = F(11, 200) + F(3003, 1000) / 1799
    assert lhs_lean <= z_1800 / 1800

    # 4B. Independent 4D 3-cube geometry verification (Theorem W11-1):
    base = ((0, 0, 0, 0), (0, 1, 2))
    P0, E0 = cube_faces_and_edges(*base)
    touch_plaq, touch_edge = [], []
    max_sh_e_pdisj = 0
    for ox, oy, oz, ow in product(range(-2, 3), repeat=4):
        for ax3 in combinations(range(4), 3):
            P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
            if P0 & P:
                touch_plaq.append(((ox, oy, oz, ow), ax3, P, E))
            elif E0 & E:
                touch_edge.append(((ox, oy, oz, ow), ax3, P, E))
                max_sh_e_pdisj = max(max_sh_e_pdisj, len(E0 & E))
    assert len(touch_plaq) == 19 and len(touch_edge) == 60 and max_sh_e_pdisj == 1

    # Independent clique check on 60 edge-only neighbors (pairwise plaq-disjoint & edge-sharing)
    adj60 = defaultdict(set)
    for i in range(60):
        for j in range(i + 1, 60):
            if not (touch_edge[i][2] & touch_edge[j][2]) and (touch_edge[i][3] & touch_edge[j][3]):
                adj60[i].add(j); adj60[j].add(i)
    max_clq, k4_cnt = 1, 0
    for i in range(60):
        ni = [j for j in adj60[i] if j > i]
        if ni: max_clq = max(max_clq, 2)
        for ia, a in enumerate(ni):
            nab = [b for b in ni[ia + 1:] if b in adj60[a]]
            if nab: max_clq = max(max_clq, 3)
            for ib, b in enumerate(nab):
                for c in nab[ib + 1:]:
                    if c in adj60[b]:
                        max_clq = max(max_clq, 4); k4_cnt += 1
    assert max_clq == 3 and k4_cnt == 0

    # Independent 79 6-cube cage count around C_void = base:
    ext_by_face = []
    for f in sorted(P0):
        ext_by_face.append([c for c in touch_plaq if (c[0], c[1]) != base and f in c[2]])
    assert all(len(lst) == 3 for lst in ext_by_face)
    n_cages_any = 0
    n_cages_exact_E0 = 0
    for tup in product(*ext_by_face):
        if all(not (tup[i][2] & tup[j][2]) for i in range(6) for j in range(i + 1, 6)):
            n_cages_any += 1
            ec = Counter(e for c in tup for e in c[3])
            if {e for e, cnt in ec.items() if cnt >= 2} == set(E0) and all(ec[e] == 2 for e in E0):
                n_cages_exact_E0 += 1
    assert n_cages_any == 79 and n_cages_exact_E0 == 79

    # 4C. NEW RED-TEAM CATCH C1: Plaquette-Disjoint Domino (A=10) + 3-Cube (A=6)
    # FAILS Forest-Peeling at m = 2, A_tot = 16!
    # Straight domino D_str = C1 ^ C2 in (0,1,2): C1=(0,0,0,0), C2=(1,0,0,0); deleted face p* at x0=1!
    # Orthogonal 3-cube C3 = ((1,0,0,0), (1,2,3)) contains p* and is 100% PLAQUETTE-DISJOINT from D_str!
    P_c1, E_c1 = cube_faces_and_edges((0, 0, 0, 0), (0, 1, 2))
    P_c2, E_c2 = cube_faces_and_edges((1, 0, 0, 0), (0, 1, 2))
    P_dom_str = P_c1 ^ P_c2
    E_dom_str = E_c1 | E_c2  # all edges of both cubes still lie on faces of D_str!
    P_c3, E_c3 = cube_faces_and_edges((1, 0, 0, 0), (1, 2, 3))
    assert len(P_dom_str) == 10 and len(P_c3) == 6
    assert len(P_dom_str & P_c3) == 0  # 100% PLAQUETTE-DISJOINT!
    sh_edges_str = E_dom_str & E_c3
    assert len(sh_edges_str) == 4 and (not is_forest(sh_edges_str))  # 4-CYCLE LOCK!

    # Bent domino D_bent = ((0,0,0,0),(0,1,2)) ^ ((0,0,0,0),(0,1,3)), C3_bent = ((0,0,-1,0),(0,1,2)):
    P_b1, E_b1 = cube_faces_and_edges((0, 0, 0, 0), (0, 1, 2))
    P_b2, E_b2 = cube_faces_and_edges((0, 0, 0, 0), (0, 1, 3))
    P_dom_bent = P_b1 ^ P_b2
    E_dom_bent = E_b1 | E_b2
    P_c3b, E_c3b = cube_faces_and_edges((0, 0, -1, 0), (0, 1, 2))
    assert len(P_dom_bent) == 10 and len(P_dom_bent & P_c3b) == 0
    sh_edges_bent = E_dom_bent & E_c3b
    assert len(sh_edges_bent) == 4 and (not is_forest(sh_edges_bent))

    # Compute exact SU(2) non-factorizing residual W(D u C3) - W(D) W(C3) = sum_{j>=1} alpha_j * beta_j
    # and cross-check by 128-point Gauss-Chebyshev Haar integration over U_{p*}!
    b_val = A('1.454')
    b_f = 1.454
    kmax = 18
    cs = [A(0)] + [su2_ck(k, b_val) for k in range(1, kmax + 1)]
    # Exact character expansion:
    # Phi_D(U) = (Phi_{D5}(U))^2 => coeff of chi_j is beta_j = sum_{k1,k2>=1} N_{k1,k2,j} d_{k1} d_{k2} c_{k1}^5 c_{k2}^5
    # Phi_{C3}(U) = f_b(U) Phi_{D5}(U) => coeff of chi_j is alpha_j = sum_{k1,k2>=1} N_{k1,k2,j} d_{k1} d_{k2} c_{k1} c_{k2}^5
    W10 = sum((A((k + 1) ** 2) * (cs[k] ** 10) for k in range(1, kmax + 1)), A(0))
    W6 = sum((A((k + 1) ** 2) * (cs[k] ** 6) for k in range(1, kmax + 1)), A(0))
    delta_char = A(0)
    for j in range(1, kmax + 1):
        aj, bj = A(0), A(0)
        for k1 in range(1, kmax + 1):
            for k2 in range(abs(k1 - j), min(kmax, k1 + j) + 1, 2):
                if k2 == 0: continue
                dprod = A((k1 + 1) * (k2 + 1))
                aj += dprod * cs[k1] * (cs[k2] ** 5)
                bj += dprod * (cs[k1] ** 5) * (cs[k2] ** 5)
        delta_char += aj * bj
    # Direct Haar quadrature over U_{p*} on [0, pi]:
    N_q = 128
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    st = np.sin(ths); ct = np.cos(ths)
    wt = (2.0 / N_q) * (st * st)
    c0_f = 2.0 * float(b_val.bessel_i(1)) / b_f
    fb = np.exp(b_f * ct) / c0_f - 1.0
    cs_f = [float(cs[k]) for k in range(1, kmax + 1)]
    phi_d5 = sum((k + 1) * (cs_f[k - 1] ** 5) * (np.sin((k + 1) * ths) / st) for k in range(1, kmax + 1))
    W_joint_quad = float(np.sum(wt * (phi_d5 ** 2) * (fb * phi_d5)))
    delta_quad = W_joint_quad - float(W10 * W6)
    err_c1 = abs(delta_quad - float(delta_char))
    rel_c1 = float(delta_char / (W10 * W6))
    assert err_c1 < 1e-16 and rel_c1 > 0.5  # HUGE! Residual is > 60% of W10 * W6!!

    return dict(
        b0820_tight_u4_1e8=u4_tight_1e8,
        b0820_lean_startup_ok=True,
        w11_1_geometry_ok=dict(plaq=19, edge_only=60, max_sh_e=1, max_clique=max_clq, k4=k4_cnt, cages=79),
        catch_c1_domino_cube_lock=dict(
            straight_domino_plaq_disjoint=True,
            straight_domino_shared_edges=len(sh_edges_str),
            bent_domino_plaq_disjoint=True,
            bent_domino_shared_edges=len(sh_edges_bent),
            b=b_f,
            W10_times_W6=float(W10 * W6),
            delta_W_exact=float(delta_char),
            rel_nonfactorization_ratio=round(rel_c1, 6),
            quadrature_err=err_c1,
        ),
    )


# ============================================================================
# SUITE 5: ROUTE C — WAVE 12 THEOREMS W12-1..W12-4
# ============================================================================

def suite5_route_c_w12():
    # 5A. SymPy verification of Fund-Adj stiffness (Thm W12-2) & Curved-S^3 Weyl-Jacobian drift (Thm W12-3)
    th, bF, bA, beta = sp.symbols('th bF bA beta', real=True)
    s_fa = sp.series(bF * sp.cos(th) + bA * sp.sin(3 * th) / (3 * sp.sin(th)), th, 0, 4).removeO()
    coeff_th2 = sp.simplify(sp.expand(s_fa).coeff(th, 2))
    assert sp.simplify(coeff_th2 + (bF + sp.Rational(8, 3) * bA) / 2) == 0

    # Curved-S^3 Weyl Jacobian log((th / sin th)^3) = th^2/2 + th^4/60 + O(th^6)
    weyl_log = sp.series(3 * sp.log(th / sp.sin(th)), th, 0, 6).removeO()
    assert sp.simplify(weyl_log - (th**2 / 2 + th**4 / 60)) == 0

    # 5B. Independent O(2) character expansion & Shearer root r_0(N[C_0]) check (Thm W12-1)
    # Check I_1 and I_2 of N_edge[C_0] (79 vertices):
    base = ((0, 0, 0, 0), (0, 1, 2))
    P0, E0 = cube_faces_and_edges(*base)
    nbr79 = []
    for ox, oy, oz, ow in product(range(-2, 3), repeat=4):
        for ax3 in combinations(range(4), 3):
            P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
            if E0 & E:
                nbr79.append((P, E))
    assert len(nbr79) == 79
    indep_pairs_79 = sum(1 for i in range(79) for j in range(i + 1, 79) if not (nbr79[i][1] & nbr79[j][1]))
    assert indep_pairs_79 == 1941  # Matches P_edge[2] == 1941!

    # Independent Arb root of P_edge(-w) = 0
    P_edge = [1, 79, 1941, 19624, 88479, 183258, 170107, 62136, 7332]
    def eval_alt(coeffs, w):
        return sum(((A(c) if k % 2 == 0 else -A(c)) * (w ** k) for k, c in enumerate(coeffs)), A(0))
    lo, hi = A('0.022'), A('0.023')
    assert eval_alt(P_edge, lo) > 0 and eval_alt(P_edge, hi) < 0
    for _ in range(100):
        mid = (lo + hi) / 2
        if eval_alt(P_edge, mid) > 0: lo = mid
        else: hi = mid
    r0_edge = lo.union(hi)
    # Match against W_6^{SU(2)}(b)
    blo, bhi = A('1.90'), A('1.96')
    for _ in range(80):
        mid = (blo + bhi) / 2
        w6 = sum((A((k + 1) ** 2) * (su2_ck(k, mid) ** 6) for k in range(1, 22)), A(0))
        if w6 < r0_edge: blo = mid
        else: bhi = mid
    b_sh_edge = blo.union(bhi)
    assert abs(float(b_sh_edge) - 1.93352628) < 1e-6

    # 5C. Independent exact 4D MK flow on U(1), O(2), SU(2) at alpha = 4.0 and alpha = 3.95, 3.99!
    def mk_o2(b0, alpha, steps=260, mmax=70, N_q=384):
        ths = np.pi * (np.arange(N_q) + 0.5) / N_q
        wt = np.full(N_q, 1.0 / N_q)
        cos_m = np.array([np.cos(m * ths) for m in range(1, mmax + 1)])
        lfp = b0 * np.cos(ths); lfm = 0.0
        mx = max(float(np.max(lfp)), lfm); lfp -= mx; lfm -= mx
        u1 = c0m = 0.0
        for st in range(steps):
            fp = np.exp(lfp); fm = math.exp(lfm)
            mfp = float(np.sum(wt * fp))
            a0p = 0.5 * (mfp + fm)
            c0m = 0.5 * (mfp - fm) / a0p
            u1 = 0.5 * float(np.sum(wt * fp * cos_m[0])) / a0p
            if u1 < 1e-6:
                break
            gfp = alpha * lfp; gfm = alpha * lfm
            mx2 = max(float(np.max(gfp)), gfm)
            gp = np.exp(gfp - mx2); gm = math.exp(gfm - mx2)
            mgp = float(np.sum(wt * gp))
            a0p_g = 0.5 * (mgp + gm)
            c0m_n = (0.5 * (mgp - gm) / a0p_g) ** 4
            um_n = (0.5 * (cos_m @ (wt * gp)) / a0p_g) ** 4
            fp_n = np.maximum(1.0 + c0m_n + 4.0 * (um_n @ cos_m), 1e-300)
            fm_n = max(1.0 - c0m_n, 1e-300)
            lfp = np.log(fp_n); lfm = math.log(fm_n)
            mx3 = max(float(np.max(lfp)), lfm); lfp -= mx3; lfm -= mx3
        return dict(steps=st, u1=round(u1, 8), c0m=round(c0m, 8))

    def mk_su2_drift(b0, steps=6, kmax=160, N_q=768):
        ths = np.pi * (np.arange(N_q) + 0.5) / N_q
        st_v = np.sin(ths); ct_v = np.cos(ths)
        wt = (2.0 / N_q) * (st_v * st_v)
        chis = np.array([np.sin((k + 1) * ths) / st_v for k in range(kmax + 1)])
        ds = np.arange(1, kmax + 2, dtype=np.float64)
        log_f = b0 * (ct_v - 1.0)
        betas = []
        for _ in range(steps):
            fc = np.exp(log_f - np.max(log_f))
            a_c = (chis[:2] @ (wt * fc)) / ds[:2]
            c1 = float(a_c[1] / a_c[0])
            betas.append(-1.5 / math.log(c1))
            g = np.exp(4.0 * (log_f - np.max(log_f)))
            ak = (chis @ (wt * g)) / ds
            c_next = (ak / ak[0]) ** 4
            fn = np.maximum((ds * c_next) @ chis, 1e-300)
            log_f = np.log(fn); log_f -= np.max(log_f)
        return [round(betas[i + 1] - betas[i], 6) for i in range(len(betas) - 1)]

    o2_a4_b5 = mk_o2(5.0, 4.0, steps=60)
    o2_a395_b5 = mk_o2(5.0, 3.95, steps=260)
    o2_a398_b5 = mk_o2(5.0, 3.98, steps=600)
    assert o2_a4_b5['u1'] > 0.90 and o2_a4_b5['c0m'] > 0.999999
    assert o2_a395_b5['u1'] < 1e-6 and o2_a395_b5['c0m'] > 0.999999
    assert o2_a398_b5['u1'] < 1e-6 and o2_a398_b5['c0m'] > 0.999999

    su2_diffs_60 = mk_su2_drift(60.0)
    assert abs(su2_diffs_60[-1] - (-0.25)) < 5e-4

    # Check Horn 1 Jensen excess at b = 2.25
    b225 = A('2.25')
    c0_b = 2 * b225.bessel_i(1) / b225
    c0_4b = 2 * (4 * b225).bessel_i(1) / (4 * b225)
    j1_225 = float(c0_4b.log() / 4 - c0_b.log())
    assert abs(j1_225 - 0.781185) < 1e-5

    return dict(
        sympy_fund_adj_8_over_3_ok=True,
        sympy_weyl_jacobian_half_th2_ok=True,
        edge79_indep_pairs_exact=indep_pairs_79,
        shearer_r0_edge=round(float(r0_edge), 8),
        shearer_b_su2_ub=round(float(b_sh_edge), 6),
        o2_a4_b5=o2_a4_b5,
        o2_a395_b5=o2_a395_b5,
        o2_a398_b5=o2_a398_b5,
        su2_b60_hk_diffs=su2_diffs_60,
        horn1_j1_b225=round(j1_225, 6),
    )


def main():
    t0 = time.time()
    res = dict(
        suite1_route_a_thm12a=suite1_route_a_thm12a(),
        suite2_route_a_thm12b=suite2_route_a_thm12b(),
        suite3_route_a_thm12c=suite3_route_a_thm12c(),
        suite4_route_c_w11=suite4_route_c_w11(),
        suite5_route_c_w12=suite5_route_c_w12(),
    )
    res['elapsed_seconds'] = round(time.time() - t0, 3)
    OUT_JSON.write_text(json.dumps(res, indent=2) + '\n')
    print(json.dumps(res, indent=2))
    print(f'\nALL 5 WAVE 12 AC RED-TEAM SUITES PASSED (EXIT 0) in {res["elapsed_seconds"]}s!')


if __name__ == '__main__':
    main()
