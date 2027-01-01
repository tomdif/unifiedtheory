/-
Formal Lean 4.28.0 certification of Wave 5 Red-Team-audited breakthroughs across
Route A Wave 4 (`route_a_pressure/WAVE4_ADJOINT_SEED.md`),
Route A Wave 3 (`route_a_pressure/WAVE3_ATTACK.md` + `route_e_redteam/AUDIT_ROUTE_A_WAVE3.md`),
Route C Wave 3 (`route_c_crossover/WAVE3_ATTACK.md`), and
Route D Wave 4 (`route_d_rg_bridge/WAVE4_EFFECTIVE_B0.md`):

  PART I — Route A Wave 4 (`WAVE4_ADJOINT_SEED.md` §2 — Theorem 4.1):
    - Exact variance-to-cluster identity: sum p_i (p_i - u)^2 = rho u^2;
    - Part 1 (Cauchy–Schwarz Peak-Gap Bound): (p_0 / (1 - p_0))(p_0 - u)^2 <= rho u^2
      and unconditional eta = (p_0 - u)/u <= sqrt((1/u - 1) rho);
    - Part 2 (Exact Linear-in-rho Rank-Locking Identity & Symmetric Optimum):
        * k_theta - 1/u = (1/u^2) sum_{i in S} (p_i - u)^2 - (1/u) sum_{i in T} p_i (2 - p_i/u),
        * -((2 - theta)/(1 - theta)^2)(rho/u) <= k_theta - 1/u <= (1/theta)(rho/u),
        * symmetric optimum theta_* = 1 - 1/sqrt(2) giving |k_{theta_*} - 1/u| <= (2 + sqrt 2)(rho/u),
        * exact integer-lock corollary rho < u / (2(2 + sqrt 2)) => |k_{theta_*} - 1/u| < 1/2;
    - Part 3 (Exact Asymmetric K1381 Seed Bounds at theta = 1/2);
    - Part 4 (Exact Mode-A Matching Lower-Bound Witness & k = 8 Denominator 1792 < 9^4).

  PART II — Route A Wave 3 (`WAVE3_ATTACK.md` + `AUDIT_ROUTE_A_WAVE3.md`):
    - Theorem 2.2: General-r shorter-clock crossing step + exact SOS certificates at
      r = 7/5 (Delta_th > 0.472062 > 45/136, gain > +42.66%), r = 3/2 (Delta_th > 0.46058),
      and baseline r = 2 (Delta_th = 45/136);
    - Lemma 2.2: Automatic consistency ((r v - u)/(r^2 - 1) <= b_lo <= u => v/r <= u),
      exact endpoint concavity 1 + (r - 1) theta < r^(-theta)(1 + (r^2 - 1) theta), and
      complete slope monotonicity partial_beta Phi_r < 0 => Phi_r(beta_true) <= Phi_r(b_lo);
    - Theorem 1.1: 5-line pointwise tangent inequality + finite-partition convex-duality
      swap coupling upper bound (Eq. 13);
    - Theorem 3.2: Constructive 4D O(2) F_2^4 cohomology (zero native_decide!):
      w = 0 gives 1 flat twist; EVERY w != 0 gives exact Koszul exactness
      (exists a, w ^ a = omega <-> w ^ omega = 0), exact cardinality 8 of flat twists,
      and exact cardinality 56 of monopole-carrying non-flat twists.

  PART III — Route C Wave 3 (`route_c_crossover/WAVE3_ATTACK.md` Thms W3-2C & W3-2B):
    - Finite-sum Law of Total Variance and Cauchy–Schwarz Covariance Inequality;
    - Theorem W3-2C: Abstract Two-Scale Block-Decomposition Poincare Inequality
      (sharp anisotropic, max, and Eq. 2.7 unified forms);
    - Theorem W3-2B: Log-Upgraded Kent–Bessel / Ambient Poincare Transfer Core and
      KT-4 Bare-UV Bakry–Emery No-Go.

  PART IV — Route D Wave 4 (`route_d_rg_bridge/WAVE4_EFFECTIVE_B0.md`):
    - Lemma 2: Exact HasDerivAt + Riccati ODE defect identity D(g_c), strict upper barrier
      D(g_{1/8}) > 0 (all b > 0), strict lower barrier D(g_{1/4}) < 0 (all b >= 4, hence b >= 20),
      and exact b >= 20 log-ratio cumulant bounds certifying 2 log(1/g_{1/4}) <= 1.026818/b and
      cancellation-free 8 log(1/g_{1/4}) - (8/3) log(1/(g_{1/4}^(-1) - 2/b)) <= 3.024680/b^3;
    - Lemma 4: Exact One-Sided Cantelli Inequality for finite discrete probability laws
      (upper & lower tails), k-sigma Cantelli corollary, and combined Cantelli-Chebyshev window;
    - Lemma 5: Wave 4 explicit exponent margin 2.608188 < 2.65 < 3 pi^2 / 11 (> 0.041 margin).

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real

namespace MassGapSwarm.RouteF.SwarmWave5

/-! ============================================================================
    PART I: ROUTE A WAVE 4 (`route_a_pressure/WAVE4_ADJOINT_SEED.md` §2)
    Theorem 4.1 — Asymptotically Sharp Variance-to-Cluster & Linear Rank-Locking
    ============================================================================ -/

/-! ### Section 1.1: Exact Variance Identity & Cauchy–Schwarz Peak-Gap Bound -/

/-- **Route A Wave 4, Theorem 4.1 (Variance Identity):**
For any finite probability vector `p : ι → ℝ` on `s : Finset ι` (`p i ≥ 0`, `∑ p i = 1`)
with purity `u := ∑ p i ^ 2 > 0` and excess ratio `ρ := (∑ p i ^ 3) / u ^ 2 - 1`:
1. `∑ i ∈ s, p i * (p i - u) ^ 2 = ρ * u ^ 2`;
2. `0 ≤ ρ` and `u ≤ 1`. -/
theorem variance_cluster_identity
    {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    (∑ i ∈ s, p i * (p i - u) ^ 2 = ρ * u ^ 2) ∧ (0 ≤ ρ) ∧ (u ≤ 1) := by
  intro u ρ
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have h_id : ∑ i ∈ s, p i * (p i - u) ^ 2 = ρ * u ^ 2 := by
    have h_exp : ∑ i ∈ s, p i * (p i - u) ^ 2 =
        (∑ i ∈ s, p i ^ 3) - 2 * u * (∑ i ∈ s, p i ^ 2) + u ^ 2 * (∑ i ∈ s, p i) := by
      have h1 : ∀ i ∈ s, p i * (p i - u) ^ 2 =
          p i ^ 3 - 2 * u * p i ^ 2 + u ^ 2 * p i := fun i _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h_exp, hp_sum]
    change (∑ i ∈ s, p i ^ 3) - 2 * u * u + u ^ 2 * 1 = ((∑ i ∈ s, p i ^ 3) / u ^ 2 - 1) * u ^ 2
    field_simp [hu_ne]
    ring
  have h_var_nn : 0 ≤ ∑ i ∈ s, p i * (p i - u) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp_nn i hi) (sq_nonneg _))
  have hρ_nn : 0 ≤ ρ := by
    have h1 : 0 ≤ ρ * u ^ 2 := by linarith only [h_id, h_var_nn]
    exact nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hu_pos)
  have hu_le1 : u ≤ 1 := by
    have hpi_le1 : ∀ i ∈ s, p i ≤ 1 := fun i hi => by
      have hle : p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum hp_nn hi
      linarith only [hle, hp_sum]
    have hsq : ∀ i ∈ s, p i ^ 2 ≤ p i := fun i hi => by
      have h0 := hp_nn i hi
      have h1 := hpi_le1 i hi
      nlinarith only [h0, h1]
    calc u = ∑ i ∈ s, p i ^ 2 := rfl
      _ ≤ ∑ i ∈ s, p i := Finset.sum_le_sum hsq
      _ = 1 := hp_sum
  exact ⟨h_id, hρ_nn, hu_le1⟩

/-- **Route A Wave 4, Theorem 4.1 Part 1a (Exact Cauchy–Schwarz Peak-Gap Bound for `p₀ < 1`):**
If `i₀ ∈ s` attains the maximum `p₀ := p i₀ < 1`, then
`(p₀ / (1 - p₀)) * (p₀ - u) ^ 2 ≤ ρ * u ^ 2`. -/
theorem variance_cluster_peak_gap_strict
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (i₀ : ι)
    (hi₀ : i₀ ∈ s) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hp_max : ∀ i ∈ s, p i ≤ p i₀) (hp₀_lt1 : p i₀ < 1)
    (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    (p i₀ / (1 - p i₀)) * (p i₀ - u) ^ 2 ≤ ρ * u ^ 2 := by
  intro u ρ
  have hvar := (variance_cluster_identity s p hp_nn hp_sum hu_pos).1
  set s' : Finset ι := s.erase i₀
  have h_sum_s' : ∑ i ∈ s', p i = 1 - p i₀ := by
    have hadd := Finset.add_sum_erase s p hi₀
    linarith only [hadd, hp_sum]
  have h_sq_s' : ∑ i ∈ s', p i ^ 2 = u - p i₀ ^ 2 := by
    have hadd := Finset.add_sum_erase s (fun i => p i ^ 2) hi₀
    change p i₀ ^ 2 + ∑ i ∈ s', p i ^ 2 = u at hadd
    linarith only [hadd]
  have h_lin_s' : ∑ i ∈ s', p i * (u - p i) = p i₀ * (p i₀ - u) := by
    have h1 : ∀ i ∈ s', p i * (u - p i) = u * p i - p i ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h_sum_s', h_sq_s']
    ring
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq s'
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * (u - p i))
  have h_lhs_cs : ∑ i ∈ s', Real.sqrt (p i) * (Real.sqrt (p i) * (u - p i)) =
      p i₀ * (p i₀ - u) := by
    have h1 : ∀ i ∈ s', Real.sqrt (p i) * (Real.sqrt (p i) * (u - p i)) = p i * (u - p i) := by
      intro i hi
      have hnn := hp_nn i (Finset.mem_of_mem_erase hi)
      rw [← mul_assoc, Real.mul_self_sqrt hnn]
    rw [Finset.sum_congr rfl h1, h_lin_s']
  have h_r1_cs : ∑ i ∈ s', Real.sqrt (p i) ^ 2 = 1 - p i₀ := by
    have h1 : ∀ i ∈ s', Real.sqrt (p i) ^ 2 = p i := fun i hi =>
      Real.sq_sqrt (hp_nn i (Finset.mem_of_mem_erase hi))
    rw [Finset.sum_congr rfl h1, h_sum_s']
  have h_r2_cs : ∑ i ∈ s', (Real.sqrt (p i) * (u - p i)) ^ 2 =
      ∑ i ∈ s', p i * (p i - u) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hnn := hp_nn i (Finset.mem_of_mem_erase hi)
    rw [mul_pow, Real.sq_sqrt hnn]
    ring
  rw [h_lhs_cs, h_r1_cs, h_r2_cs] at h_cs
  have h1mp_pos : 0 < 1 - p i₀ := by linarith only [hp₀_lt1]
  have h_tail_ge : p i₀ ^ 2 * (p i₀ - u) ^ 2 / (1 - p i₀) ≤
      ∑ i ∈ s', p i * (p i - u) ^ 2 := by
    rw [div_le_iff₀ h1mp_pos]
    have hsq_eq : (p i₀ * (p i₀ - u)) ^ 2 = p i₀ ^ 2 * (p i₀ - u) ^ 2 := by ring
    linarith only [h_cs, hsq_eq]
  have h_split : ∑ i ∈ s, p i * (p i - u) ^ 2 =
      p i₀ * (p i₀ - u) ^ 2 + ∑ i ∈ s', p i * (p i - u) ^ 2 :=
    (Finset.add_sum_erase s (fun i => p i * (p i - u) ^ 2) hi₀).symm
  have hp₀_nn : 0 ≤ p i₀ := hp_nn i₀ hi₀
  have _ := hp_max i₀ hi₀
  have h_combine : p i₀ * (p i₀ - u) ^ 2 + p i₀ ^ 2 * (p i₀ - u) ^ 2 / (1 - p i₀) =
      (p i₀ / (1 - p i₀)) * (p i₀ - u) ^ 2 := by
    have hne : 1 - p i₀ ≠ 0 := ne_of_gt h1mp_pos
    field_simp [hne]
    ring
  linarith only [hvar, h_split, h_tail_ge, h_combine, hp₀_nn]

/-- **Route A Wave 4, Theorem 4.1 Part 1b (Unconditional Peak-Gap Bound):**
For any finite probability vector with `i₀ ∈ s` attaining `p₀ = max p_i`:
1. `u ≤ p₀`;
2. `(p₀ - u) ^ 2 ≤ (1 / u - 1) * ρ * u ^ 2`;
3. `η := (p₀ - u) / u ≤ √((1 / u - 1) * ρ)`. -/
theorem variance_cluster_peak_gap
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (i₀ : ι)
    (hi₀ : i₀ ∈ s) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hp_max : ∀ i ∈ s, p i ≤ p i₀) (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    (u ≤ p i₀) ∧
    ((p i₀ - u) ^ 2 ≤ (1 / u - 1) * ρ * u ^ 2) ∧
    ((p i₀ - u) / u ≤ Real.sqrt ((1 / u - 1) * ρ)) := by
  intro u ρ
  have ⟨_, hρ_nn, hu_le1⟩ := variance_cluster_identity s p hp_nn hp_sum hu_pos
  have hu_le_p0 : u ≤ p i₀ := by
    calc u = ∑ i ∈ s, p i ^ 2 := rfl
      _ ≤ ∑ i ∈ s, p i₀ * p i := Finset.sum_le_sum (fun i hi => by
          have h1 := hp_nn i hi
          have h2 := hp_max i hi
          nlinarith only [h1, h2])
      _ = p i₀ * ∑ i ∈ s, p i := by rw [← Finset.mul_sum]
      _ = p i₀ := by rw [hp_sum, mul_one]
  have hp0_le1 : p i₀ ≤ 1 := by
    have hle : p i₀ ≤ ∑ j ∈ s, p j := Finset.single_le_sum hp_nn hi₀
    linarith only [hle, hp_sum]
  have h_sq_bound : (p i₀ - u) ^ 2 ≤ (1 / u - 1) * ρ * u ^ 2 := by
    rcases eq_or_lt_of_le hp0_le1 with hp0_eq1 | hp0_lt1
    · have hu_eq1 : u = 1 := by
        have h_s'_zero : ∀ i ∈ s.erase i₀, p i = 0 := by
          have hsum_s' : ∑ i ∈ s.erase i₀, p i = 0 := by
            have hadd := Finset.add_sum_erase s p hi₀
            linarith only [hadd, hp_sum, hp0_eq1]
          exact fun i hi => (Finset.sum_eq_zero_iff_of_nonneg
            (fun j hj => hp_nn j (Finset.mem_of_mem_erase hj))).mp hsum_s' i hi
        have hsq_s' : ∑ i ∈ s.erase i₀, p i ^ 2 = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [h_s'_zero i hi]; norm_num)
        have hadd := Finset.add_sum_erase s (fun i => p i ^ 2) hi₀
        change p i₀ ^ 2 + ∑ i ∈ s.erase i₀, p i ^ 2 = u at hadd
        rw [hp0_eq1, hsq_s'] at hadd
        linarith only [hadd]
      rw [hp0_eq1, hu_eq1]
      norm_num
    · have hstrict := variance_cluster_peak_gap_strict s p i₀ hi₀ hp_nn hp_sum hp_max hp0_lt1 hu_pos
      have hp0_pos : 0 < p i₀ := lt_of_lt_of_le hu_pos hu_le_p0
      have h1mp_pos : 0 < 1 - p i₀ := by linarith only [hp0_lt1]
      have h_mon : u / (1 - u) ≤ p i₀ / (1 - p i₀) := by
        have h1mu_pos : 0 < 1 - u := by linarith only [hu_le_p0, hp0_lt1]
        rw [div_le_div_iff₀ h1mu_pos h1mp_pos]
        nlinarith only [hu_le_p0]
      have hstep : (u / (1 - u)) * (p i₀ - u) ^ 2 ≤ ρ * u ^ 2 := by
        calc (u / (1 - u)) * (p i₀ - u) ^ 2
            ≤ (p i₀ / (1 - p i₀)) * (p i₀ - u) ^ 2 :=
              mul_le_mul_of_nonneg_right h_mon (sq_nonneg _)
          _ ≤ ρ * u ^ 2 := hstrict
      have h1mu_pos : 0 < 1 - u := by linarith only [hu_le_p0, hp0_lt1]
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
      have h_mul : (p i₀ - u) ^ 2 ≤ ((1 - u) / u) * (ρ * u ^ 2) := by
        have hpos : 0 < (1 - u) / u := div_pos h1mu_pos hu_pos
        have h2 := mul_le_mul_of_nonneg_left hstep (le_of_lt hpos)
        have hlhs : ((1 - u) / u) * ((u / (1 - u)) * (p i₀ - u) ^ 2) = (p i₀ - u) ^ 2 := by
          field_simp [hu_ne, h1mu_ne]
        linarith only [h2, hlhs]
      have hrhs_eq : ((1 - u) / u) * (ρ * u ^ 2) = (1 / u - 1) * ρ * u ^ 2 := by
        field_simp [hu_ne]
      linarith only [h_mul, hrhs_eq]
  have h_eta : (p i₀ - u) / u ≤ Real.sqrt ((1 / u - 1) * ρ) := by
    have hsq : ((p i₀ - u) / u) ^ 2 ≤ (1 / u - 1) * ρ := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hu_pos)]
      exact h_sq_bound
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (div_nonneg (by linarith only [hu_le_p0]) (le_of_lt hu_pos))] at hle
    exact hle
  exact ⟨hu_le_p0, h_sq_bound, h_eta⟩

/-! ### Section 1.2: Exact Linear-in-`ρ` Rank-Locking & Symmetric Optimum `θ_* = 1 - 1/√2` -/

/-- **Route A Wave 4, Theorem 4.1 Part 2a (Exact Rank-Locking Identity):**
For any threshold `θ ∈ (0, 1)`, let `S := s.filter (fun i => θ * u ≤ p i)` and
`T := s.filter (fun i => p i < θ * u)`. Then identically:
`(S.card : ℝ) - 1 / u = (1 / u ^ 2) * ∑ i ∈ S, (p i - u) ^ 2 - (1 / u) * ∑ i ∈ T, p i * (2 - p i / u)`. -/
theorem variance_cluster_rank_identity
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (θ : ℝ)
    (hp_sum : ∑ i ∈ s, p i = 1) (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let S := s.filter (fun i => θ * u ≤ p i)
    let T := s.filter (fun i => p i < θ * u)
    (S.card : ℝ) - 1 / u =
      (1 / u ^ 2) * (∑ i ∈ S, (p i - u) ^ 2) -
      (1 / u) * (∑ i ∈ T, p i * (2 - p i / u)) := by
  intro u S T
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hT_eq : T = s.filter (fun i => ¬(θ * u ≤ p i)) := by
    ext i
    simp [T, not_le]
  have hsum_p : (∑ i ∈ S, p i) + (∑ i ∈ T, p i) = 1 := by
    rw [hT_eq, Finset.sum_filter_add_sum_filter_not, hp_sum]
  have hsum_sq : (∑ i ∈ S, p i ^ 2) + (∑ i ∈ T, p i ^ 2) = u := by
    rw [hT_eq, Finset.sum_filter_add_sum_filter_not]
  have hS_exp : ∑ i ∈ S, (p i - u) ^ 2 =
      (∑ i ∈ S, p i ^ 2) - 2 * u * (∑ i ∈ S, p i) + (S.card : ℝ) * u ^ 2 := by
    have h1 : ∀ i ∈ S, (p i - u) ^ 2 = p i ^ 2 - 2 * u * p i + u ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hT_exp : ∑ i ∈ T, p i * (2 - p i / u) =
      2 * (∑ i ∈ T, p i) - (1 / u) * (∑ i ∈ T, p i ^ 2) := by
    have h1 : ∀ i ∈ T, p i * (2 - p i / u) = 2 * p i - (1 / u) * p i ^ 2 := fun i _ => by
      field_simp [hu_ne]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hS_exp, hT_exp]
  have hSp : ∑ i ∈ S, p i = 1 - ∑ i ∈ T, p i := by linarith only [hsum_p]
  have hSsq : ∑ i ∈ S, p i ^ 2 = u - ∑ i ∈ T, p i ^ 2 := by linarith only [hsum_sq]
  rw [hSp, hSsq]
  field_simp [hu_ne]
  ring

/-- **Route A Wave 4, Theorem 4.1 Part 2b (Exact Linear-in-`ρ` Rank-Locking Bounds):**
For EVERY threshold `θ ∈ (0, 1)`, letting `S := s.filter (fun i => θ * u ≤ p i)`:
`-((2 - θ) / (1 - θ) ^ 2) * (ρ / u) ≤ (S.card : ℝ) - 1 / u ≤ (1 / θ) * (ρ / u)`. -/
theorem variance_cluster_linear_rank_locking
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    let S := s.filter (fun i => θ * u ≤ p i)
    (-((2 - θ) / (1 - θ) ^ 2) * (ρ / u) ≤ (S.card : ℝ) - 1 / u) ∧
    ((S.card : ℝ) - 1 / u ≤ (1 / θ) * (ρ / u)) := by
  intro u ρ S
  set T := s.filter (fun i => p i < θ * u)
  have h_id := variance_cluster_rank_identity s p θ hp_sum hu_pos
  have hvar := (variance_cluster_identity s p hp_nn hp_sum hu_pos).1
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_lt1]
  have h1mθ_ne : 1 - θ ≠ 0 := ne_of_gt h1mθ_pos
  have hS_sub : S ⊆ s := Finset.filter_subset _ _
  have hT_sub : T ⊆ s := Finset.filter_subset _ _
  -- Nonnegativity of the two sums
  have hS_sum_nn : 0 ≤ (1 / u ^ 2) * ∑ i ∈ S, (p i - u) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hT_sum_nn : 0 ≤ (1 / u) * ∑ i ∈ T, p i * (2 - p i / u) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun i hi => ?_))
    have hi_s : i ∈ s := hT_sub hi
    have hpi_lt : p i < θ * u := (Finset.mem_filter.mp hi).2
    have h_div_lt : p i / u < θ := (div_lt_iff₀ hu_pos).mpr hpi_lt
    have h2m : 0 ≤ 2 - p i / u := by linarith only [h_div_lt, hθ_lt1]
    exact mul_nonneg (hp_nn i hi_s) h2m
  -- Upper bound: (1/u^2) ∑_S (p_i - u)^2 ≤ (1/θ) * (ρ / u)
  have h_upper : (S.card : ℝ) - 1 / u ≤ (1 / θ) * (ρ / u) := by
    have hS_le : ∑ i ∈ S, (p i - u) ^ 2 ≤
        (1 / (θ * u)) * ∑ i ∈ S, p i * (p i - u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hpi_ge : θ * u ≤ p i := (Finset.mem_filter.mp hi).2
      have hratio : 1 ≤ p i / (θ * u) := (one_le_div (mul_pos hθ_pos hu_pos)).mpr hpi_ge
      have hsq : 0 ≤ (p i - u) ^ 2 := sq_nonneg _
      calc (p i - u) ^ 2 = 1 * (p i - u) ^ 2 := by ring
        _ ≤ (p i / (θ * u)) * (p i - u) ^ 2 := mul_le_mul_of_nonneg_right hratio hsq
        _ = (1 / (θ * u)) * (p i * (p i - u) ^ 2) := by ring
    have hS_le_full : ∑ i ∈ S, p i * (p i - u) ^ 2 ≤ ρ * u ^ 2 := by
      rw [← hvar]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        (fun i hi _ => mul_nonneg (hp_nn i hi) (sq_nonneg _))
    have h1 : (1 / u ^ 2) * ∑ i ∈ S, (p i - u) ^ 2 ≤ (1 / θ) * (ρ / u) := by
      calc (1 / u ^ 2) * ∑ i ∈ S, (p i - u) ^ 2
          ≤ (1 / u ^ 2) * ((1 / (θ * u)) * ∑ i ∈ S, p i * (p i - u) ^ 2) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ (1 / u ^ 2) * ((1 / (θ * u)) * (ρ * u ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hS_le_full (by positivity)) (by positivity)
        _ = (1 / θ) * (ρ / u) := by field_simp [hu_ne, hθ_ne]
    linarith only [h_id, hT_sum_nn, h1]
  -- Lower bound: (1/u) ∑_T p_i (2 - p_i/u) ≤ ((2 - θ)/(1 - θ)^2) * (ρ / u)
  have h_lower : -((2 - θ) / (1 - θ) ^ 2) * (ρ / u) ≤ (S.card : ℝ) - 1 / u := by
    have hT_le : ∑ i ∈ T, p i * (2 - p i / u) ≤
        ((2 - θ) / ((1 - θ) ^ 2 * u ^ 2)) * ∑ i ∈ T, p i * (p i - u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi_s : i ∈ s := hT_sub hi
      have hpi_nn : 0 ≤ p i := hp_nn i hi_s
      have hpi_lt : p i < θ * u := (Finset.mem_filter.mp hi).2
      set t := p i / u
      have ht_nn : 0 ≤ t := div_nonneg hpi_nn (le_of_lt hu_pos)
      have ht_lt : t < θ := (div_lt_iff₀ hu_pos).mpr hpi_lt
      -- Elementary polynomial identity: (2 - θ)(1 - t)^2 - (2 - t)(1 - θ)^2
      -- = (θ - t) * ((1 - t)*(1 - θ) + (1 - t) + (1 - θ)) ≥ 0!
      have hpoly : (2 - t) * (1 - θ) ^ 2 ≤ (2 - θ) * (1 - t) ^ 2 := by
        have hdiff : (2 - θ) * (1 - t) ^ 2 - (2 - t) * (1 - θ) ^ 2 =
            (θ - t) * ((1 - t) * (1 - θ) + (1 - t) + (1 - θ)) := by ring
        have h1mt : 0 < 1 - t := by linarith only [ht_lt, hθ_lt1]
        have hθmt : 0 < θ - t := by linarith only [ht_lt]
        have hfac : 0 < (1 - t) * (1 - θ) + (1 - t) + (1 - θ) := by nlinarith only [h1mt, h1mθ_pos]
        have hprod : 0 ≤ (θ - t) * ((1 - t) * (1 - θ) + (1 - t) + (1 - θ)) :=
          mul_nonneg (le_of_lt hθmt) (le_of_lt hfac)
        linarith only [hdiff, hprod]
      have h2t_le : 2 - t ≤ ((2 - θ) / (1 - θ) ^ 2) * (1 - t) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos h1mθ_pos)]
        exact hpoly
      have hmul := mul_le_mul_of_nonneg_left h2t_le hpi_nn
      have hrhs_eq : p i * (((2 - θ) / (1 - θ) ^ 2) * (1 - t) ^ 2) =
          ((2 - θ) / ((1 - θ) ^ 2 * u ^ 2)) * (p i * (p i - u) ^ 2) := by
        change p i * (((2 - θ) / (1 - θ) ^ 2) * (1 - p i / u) ^ 2) = _
        field_simp [hu_ne, h1mθ_ne]
        ring
      linarith only [hmul, hrhs_eq]
    have hT_le_full : ∑ i ∈ T, p i * (p i - u) ^ 2 ≤ ρ * u ^ 2 := by
      rw [← hvar]
      exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub
        (fun i hi _ => mul_nonneg (hp_nn i hi) (sq_nonneg _))
    have h2 : (1 / u) * ∑ i ∈ T, p i * (2 - p i / u) ≤
        ((2 - θ) / (1 - θ) ^ 2) * (ρ / u) := by
      have hfac_nn : 0 ≤ (2 - θ) / ((1 - θ) ^ 2 * u ^ 2) :=
        div_nonneg (by linarith only [hθ_lt1]) (by positivity)
      calc (1 / u) * ∑ i ∈ T, p i * (2 - p i / u)
          ≤ (1 / u) * (((2 - θ) / ((1 - θ) ^ 2 * u ^ 2)) * ∑ i ∈ T, p i * (p i - u) ^ 2) :=
            mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ ≤ (1 / u) * (((2 - θ) / ((1 - θ) ^ 2 * u ^ 2)) * (ρ * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le_full hfac_nn) (by positivity)
        _ = ((2 - θ) / (1 - θ) ^ 2) * (ρ / u) := by field_simp [hu_ne, h1mθ_ne]
    linarith only [h_id, hS_sum_nn, h2]
  exact ⟨h_lower, h_upper⟩

/-- **Route A Wave 4, Theorem 4.1 Part 2c (Symmetric Optimum `θ_* = 1 - 1 / √2`):**
At `θ_* := 1 - 1 / √2`, both upper and lower rank-locking prefactors equal `2 + √2`, yielding
`|(S_*.card : ℝ) - 1 / u| ≤ (2 + √2) * (ρ / u)`. -/
theorem variance_cluster_theta_star_sym
    {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    let θs : ℝ := 1 - 1 / Real.sqrt 2
    let Ss := s.filter (fun i => θs * u ≤ p i)
    (0 < θs ∧ θs < 1) ∧
    (1 / θs = 2 + Real.sqrt 2) ∧
    ((2 - θs) / (1 - θs) ^ 2 = 2 + Real.sqrt 2) ∧
    (|(Ss.card : ℝ) - 1 / u| ≤ (2 + Real.sqrt 2) * (ρ / u)) := by
  intro u ρ θs Ss
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith only [hsq2, hrt2_pos]
  have hθ_pos : 0 < θs := by
    have h1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hrt2_pos).mpr hrt2_gt1
    linarith only [h1]
  have hθ_lt1 : θs < 1 := by
    have h1 : 0 < 1 / Real.sqrt 2 := div_pos one_pos hrt2_pos
    linarith only [h1]
  have hrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hrt2_pos
  have hθ_ne : θs ≠ 0 := ne_of_gt hθ_pos
  have h_inv : 1 / θs = 2 + Real.sqrt 2 := by
    rw [div_eq_iff hθ_ne]
    change 1 = (2 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2)
    have h1 : (2 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) =
        2 + Real.sqrt 2 - 2 / Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 2 := by ring
    have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hrt2_ne]; linarith only [hsq2]
    have h3 : Real.sqrt 2 / Real.sqrt 2 = 1 := div_self hrt2_ne
    linarith only [h1, h2, h3]
  have h_lo_const : (2 - θs) / (1 - θs) ^ 2 = 2 + Real.sqrt 2 := by
    have h1m : 1 - θs = 1 / Real.sqrt 2 := by ring
    have h2m : 2 - θs = 1 + 1 / Real.sqrt 2 := by ring
    rw [h1m, h2m]
    have hden : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, hsq2]
    rw [hden]
    have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hrt2_ne]; linarith only [hsq2]
    calc (1 + 1 / Real.sqrt 2) / (1 / 2) = 2 + 2 / Real.sqrt 2 := by ring
      _ = 2 + Real.sqrt 2 := by rw [h2]
  have ⟨hlo, hhi⟩ := variance_cluster_linear_rank_locking s p hθ_pos hθ_lt1 hp_nn hp_sum hu_pos
  rw [h_lo_const] at hlo
  rw [h_inv] at hhi
  rw [neg_mul] at hlo
  have habs : |(Ss.card : ℝ) - 1 / u| ≤ (2 + Real.sqrt 2) * (ρ / u) :=
    abs_le.mpr ⟨hlo, hhi⟩
  exact ⟨⟨hθ_pos, hθ_lt1⟩, h_inv, h_lo_const, habs⟩

/-- **Route A Wave 4, Theorem 4.1 Corollary (Exact Integer-Lock Threshold):**
Whenever `ρ < u / (2 * (2 + √2))`, the cluster count `k_{θ_*}` satisfies
`|(k_{θ_*} : ℝ) - 1 / u| < 1 / 2` (so `k_{θ_*}` is the unique integer within `1/2` of `1/u`). -/
theorem variance_cluster_integer_lock
    {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hu_pos : 0 < ∑ i ∈ s, p i ^ 2)
    (hρ_small : ((∑ i ∈ s, p i ^ 3) / (∑ i ∈ s, p i ^ 2) ^ 2 - 1) <
      (∑ i ∈ s, p i ^ 2) / (2 * (2 + Real.sqrt 2))) :
    let u := ∑ i ∈ s, p i ^ 2
    let θs : ℝ := 1 - 1 / Real.sqrt 2
    let Ss := s.filter (fun i => θs * u ≤ p i)
    |(Ss.card : ℝ) - 1 / u| < 1 / 2 := by
  intro u θs Ss
  have habs := (variance_cluster_theta_star_sym s p hp_nn hp_sum hu_pos).2.2.2
  have hc_pos : 0 < 2 + Real.sqrt 2 := by positivity
  have h1 : (2 + Real.sqrt 2) * (((∑ i ∈ s, p i ^ 3) / u ^ 2 - 1) / u) < 1 / 2 := by
    have h2 : ((∑ i ∈ s, p i ^ 3) / u ^ 2 - 1) / u < 1 / (2 * (2 + Real.sqrt 2)) := by
      rw [div_lt_iff₀ hu_pos]
      have hmul : 1 / (2 * (2 + Real.sqrt 2)) * u = u / (2 * (2 + Real.sqrt 2)) := by ring
      rw [hmul]
      exact hρ_small
    have h3 := mul_lt_mul_of_pos_left h2 hc_pos
    have hrhs : (2 + Real.sqrt 2) * (1 / (2 * (2 + Real.sqrt 2))) = 1 / 2 := by
      have hne : 2 + Real.sqrt 2 ≠ 0 := ne_of_gt hc_pos
      field_simp [hne]
    linarith only [h3, hrhs]
  linarith only [habs, h1]

/-! ### Section 1.3: Exact Asymmetric K1381 Seed Bounds at `θ = 1/2` & Mode-A Sharpness -/

/-- **Route A Wave 4, Theorem 4.1 Part 3 (Exact Asymmetric K1381 Seed Bounds at `θ = 1/2`):**
Setting `k := (s.filter (fun i => (1/2) * u ≤ p i)).card`, `z₁ := 1 / p₀`, `z₂ := u / p₀ ^ 2`,
and `η_bar := √((1 / u - 1) * ρ)`:
1. `k - z₁ ≤ (1 / u) * (η_bar / (1 + η_bar)) + 2 * (ρ / u)`;
2. `k - z₂ ≤ (1 / u) * ((2 * η_bar + η_bar ^ 2) / (1 + η_bar) ^ 2) + 2 * (ρ / u)`;
3. `z₁ - k ≤ 6 * (ρ / u)` and `z₂ - k ≤ 6 * (ρ / u)`. -/
theorem variance_cluster_asymmetric_K1381
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (i₀ : ι)
    (hi₀ : i₀ ∈ s) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hp_max : ∀ i ∈ s, p i ≤ p i₀) (hu_pos : 0 < ∑ i ∈ s, p i ^ 2) :
    let u := ∑ i ∈ s, p i ^ 2
    let ρ := (∑ i ∈ s, p i ^ 3) / u ^ 2 - 1
    let k : ℝ := ((s.filter (fun i => (1 / 2 : ℝ) * u ≤ p i)).card : ℝ)
    let z₁ := 1 / p i₀
    let z₂ := u / p i₀ ^ 2
    let η_bar := Real.sqrt ((1 / u - 1) * ρ)
    (k - z₁ ≤ (1 / u) * (η_bar / (1 + η_bar)) + 2 * (ρ / u)) ∧
    (k - z₂ ≤ (1 / u) * ((2 * η_bar + η_bar ^ 2) / (1 + η_bar) ^ 2) + 2 * (ρ / u)) ∧
    (z₁ - k ≤ 6 * (ρ / u)) ∧
    (z₂ - k ≤ 6 * (ρ / u)) := by
  intro u ρ k z₁ z₂ η_bar
  have ⟨hu_le_p0, _, hη_le⟩ := variance_cluster_peak_gap s p i₀ hi₀ hp_nn hp_sum hp_max hu_pos
  have ⟨hlo, hhi⟩ := variance_cluster_linear_rank_locking s p
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hp_nn hp_sum hu_pos
  have hlo' : -6 * (ρ / u) ≤ k - 1 / u := by
    have hc : -((2 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ 2) = -6 := by norm_num
    rw [hc] at hlo
    exact hlo
  have hhi' : k - 1 / u ≤ 2 * (ρ / u) := by
    have hc : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hc] at hhi
    exact hhi
  set η := (p i₀ - u) / u
  have hη_nn : 0 ≤ η := div_nonneg (by linarith only [hu_le_p0]) (le_of_lt hu_pos)
  have hη_bar_nn : 0 ≤ η_bar := Real.sqrt_nonneg _
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hp0_pos : 0 < p i₀ := lt_of_lt_of_le hu_pos hu_le_p0
  have hp0_ne : p i₀ ≠ 0 := ne_of_gt hp0_pos
  have hp0_eq : p i₀ = u * (1 + η) := by
    change p i₀ = u * (1 + (p i₀ - u) / u)
    field_simp [hu_ne]; ring
  have h1pη_pos : 0 < 1 + η := by linarith only [hη_nn]
  have h1pηb_pos : 0 < 1 + η_bar := by linarith only [hη_bar_nn]
  have h1pη_ne : 1 + η ≠ 0 := ne_of_gt h1pη_pos
  -- Exact expressions for 1/u - z₁ and 1/u - z₂
  have hz1_diff : 1 / u - z₁ = (1 / u) * (η / (1 + η)) := by
    change 1 / u - 1 / p i₀ = _
    rw [hp0_eq]
    field_simp [hu_ne, h1pη_ne]
    ring
  have hz2_diff : 1 / u - z₂ = (1 / u) * ((2 * η + η ^ 2) / (1 + η) ^ 2) := by
    change 1 / u - u / p i₀ ^ 2 = _
    rw [hp0_eq]
    field_simp [hu_ne, h1pη_ne]
    ring
  -- Monotonicity of x/(1+x) and (2x+x^2)/(1+x)^2 = 1 - 1/(1+x)^2
  have hmon1 : η / (1 + η) ≤ η_bar / (1 + η_bar) := by
    rw [div_le_div_iff₀ h1pη_pos h1pηb_pos]
    nlinarith only [hη_le]
  have hmon2 : (2 * η + η ^ 2) / (1 + η) ^ 2 ≤ (2 * η_bar + η_bar ^ 2) / (1 + η_bar) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1pη_pos) (sq_pos_of_pos h1pηb_pos)]
    have h1 : (2 * η_bar + η_bar ^ 2) * (1 + η) ^ 2 - (2 * η + η ^ 2) * (1 + η_bar) ^ 2 =
        (η_bar - η) * (2 + η + η_bar) := by ring
    nlinarith only [h1, hη_le, hη_nn, hη_bar_nn]
  have h1u_nn : 0 ≤ 1 / u := by positivity
  have h1u_z1_nn : 0 ≤ 1 / u - z₁ := by
    rw [hz1_diff]
    exact mul_nonneg h1u_nn (div_nonneg hη_nn (le_of_lt h1pη_pos))
  have h1u_z2_nn : 0 ≤ 1 / u - z₂ := by
    rw [hz2_diff]
    exact mul_nonneg h1u_nn (div_nonneg (by nlinarith only [hη_nn]) (sq_nonneg _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_sub := mul_le_mul_of_nonneg_left hmon1 h1u_nn
    linarith only [hhi', hz1_diff, h_sub]
  · have h_sub := mul_le_mul_of_nonneg_left hmon2 h1u_nn
    linarith only [hhi', hz2_diff, h_sub]
  · linarith only [hlo', h1u_z1_nn]
  · linarith only [hlo', h1u_z2_nn]

/-- **Route A Wave 4, Theorem 4.1 Part 4 (Exact Mode-A Matching Lower-Bound Witness):**
For any `k ≥ 2` and `0 < δ < 1 / k`, the `k`-state vector `p₀ = 1/k + δ`,
`p_j = 1/k - δ / (k - 1)` (`j ≥ 1`) satisfies:
1. `∑ p = 1` and `∀ i, 0 < p i`;
2. `u = 1 / k + (k / (k - 1)) * δ ^ 2`;
3. `∑ p ^ 3 - u ^ 2 = (δ ^ 2 / (k - 1) ^ 2) * ((k - 1) + k * (k - 2) * δ - k ^ 2 * δ ^ 2)`;
4. `k - 1 / p₀ = k ^ 2 * δ / (1 + k * δ)` and
   `k - u / p₀ ^ 2 = k ^ 2 * δ * (2 + ((k - 2) / (k - 1)) * k * δ) / (1 + k * δ) ^ 2`;
5. At `k = 8`, the Mode-A asymptotic denominator is `4 * 8 ^ 2 * (8 - 1) = 1792 < 9 ^ 4`. -/
theorem variance_cluster_modeA_sharpness
    (k : ℕ) (hk : 2 ≤ k) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / (k : ℝ)) :
    let kr : ℝ := (k : ℝ)
    let p : Fin k → ℝ := fun i => if i.val = 0 then 1 / kr + δ else 1 / kr - δ / (kr - 1)
    let u := ∑ i : Fin k, p i ^ 2
    let p₀ := 1 / kr + δ
    (∑ i : Fin k, p i = 1) ∧
    (∀ i : Fin k, 0 < p i) ∧
    (u = 1 / kr + (kr / (kr - 1)) * δ ^ 2) ∧
    ((∑ i : Fin k, p i ^ 3) - u ^ 2 =
      (δ ^ 2 / (kr - 1) ^ 2) * ((kr - 1) + kr * (kr - 2) * δ - kr ^ 2 * δ ^ 2)) ∧
    (kr - 1 / p₀ = kr ^ 2 * δ / (1 + kr * δ)) ∧
    (kr - u / p₀ ^ 2 =
      kr ^ 2 * δ * (2 + ((kr - 2) / (kr - 1)) * kr * δ) / (1 + kr * δ) ^ 2) ∧
    (4 * (8 : ℕ) ^ 2 * (8 - 1) = 1792 ∧ 1792 < (9 : ℕ) ^ 4) := by
  intro kr p u p₀
  have hkr_ge2 : (2 : ℝ) ≤ kr := by change (2 : ℝ) ≤ (k : ℝ); exact_mod_cast hk
  have hkr_pos : 0 < kr := by linarith only [hkr_ge2]
  have hkr_ne : kr ≠ 0 := ne_of_gt hkr_pos
  have hkm1_pos : 0 < kr - 1 := by linarith only [hkr_ge2]
  have hkm1_ne : kr - 1 ≠ 0 := ne_of_gt hkm1_pos
  have hk_pos_nat : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk_pos_nat⟩
  have h_sum_split : ∀ (f : ℝ → ℝ),
      ∑ i : Fin k, f (p i) = f (1 / kr + δ) + (kr - 1) * f (1 / kr - δ / (kr - 1)) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : p i0 = 1 / kr + δ := by simp [p, i0]
    rw [h0]
    have hrest : ∀ i ∈ (Finset.univ : Finset (Fin k)).erase i0,
        f (p i) = f (1 / kr - δ / (kr - 1)) := by
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hval_ne : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [p, hval_ne]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin k)).erase i0).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsum1 : ∑ i : Fin k, p i = 1 := by
    have h := h_sum_split id
    simp only [id_eq] at h
    rw [h]
    field_simp [hkr_ne, hkm1_ne]
    ring
  have hpos : ∀ i : Fin k, 0 < p i := by
    intro i
    by_cases h0 : i.val = 0
    · simp only [p, h0, ↓reduceIte]
      positivity
    · simp only [p, h0, ↓reduceIte]
      have h1 : δ / (kr - 1) < (1 / kr) / (kr - 1) := div_lt_div_of_pos_right hδ_lt hkm1_pos
      have h2 : (1 / kr) / (kr - 1) ≤ 1 / kr := by
        rw [div_le_iff₀ hkm1_pos]
        nlinarith only [hkr_ge2, hkr_pos, div_pos one_pos hkr_pos]
      linarith only [h1, h2]
  have hu_eq : u = 1 / kr + (kr / (kr - 1)) * δ ^ 2 := by
    have h := h_sum_split (fun x => x ^ 2)
    change u = _ at h
    rw [h]
    field_simp [hkr_ne, hkm1_ne]
    ring
  have hcube_diff : (∑ i : Fin k, p i ^ 3) - u ^ 2 =
      (δ ^ 2 / (kr - 1) ^ 2) * ((kr - 1) + kr * (kr - 2) * δ - kr ^ 2 * δ ^ 2) := by
    have h3 := h_sum_split (fun x => x ^ 3)
    rw [h3, hu_eq]
    field_simp [hkr_ne, hkm1_ne]
    ring
  have hp0_ne : p₀ ≠ 0 := ne_of_gt (by positivity)
  have h1pkδ_ne : 1 + kr * δ ≠ 0 := ne_of_gt (by positivity)
  have hz1 : kr - 1 / p₀ = kr ^ 2 * δ / (1 + kr * δ) := by
    change kr - 1 / (1 / kr + δ) = _
    have hden : 1 / kr + δ ≠ 0 := ne_of_gt (by positivity)
    field_simp [hkr_ne, hden, h1pkδ_ne]
    ring
  have hz2 : kr - u / p₀ ^ 2 =
      kr ^ 2 * δ * (2 + ((kr - 2) / (kr - 1)) * kr * δ) / (1 + kr * δ) ^ 2 := by
    rw [hu_eq]
    change kr - (1 / kr + (kr / (kr - 1)) * δ ^ 2) / (1 / kr + δ) ^ 2 = _
    have hden : 1 / kr + δ ≠ 0 := ne_of_gt (by positivity)
    field_simp [hkr_ne, hkm1_ne, hden, h1pkδ_ne]
    ring
  exact ⟨hsum1, hpos, hu_eq, hcube_diff, hz1, hz2, by norm_num⟩

/-! ============================================================================
    PART II: ROUTE A WAVE 3 (`WAVE3_ATTACK.md` + `AUDIT_ROUTE_A_WAVE3.md`)
    Theorems 2.2, Lemma 2.2, Theorem 1.1, and Theorem 3.2 (4D O(2) Cohomology)
    ============================================================================ -/

/-! ### Section 2.1: Theorem 2.2 — Shorter-Clock Eq. (14) (`r = 7/5` +42.67% to `0.472062`) -/

/-- The general-`r` shorter-clock crossing ratio `M(r, u)` from `WAVE3_ATTACK.md` §2.3. -/
def shorterClockRatio (r u : ℝ) : ℝ :=
  ((1 - u + r * u) ^ 3 - (r ^ 3 - 1 / r) * u ^ 3) / (1 - (1 - 1 / r) * u ^ 3)

/-- **Route A Wave 3, Theorem 2.2 (General-`r` Crossing Algebra):**
For any `r > 1`, `u ∈ [0, 1]`, `M > 0`, `A ≥ 0`, if `shorterClockRatio r u ≤ M` and
`(1 - (1 - 1/r) * u ^ 3) * X ≤ ((1 - u + r * u) ^ 3 - (r ^ 3 - 1/r) * u ^ 3) * A`,
then `X ≤ M * A`. -/
theorem shorter_clock_crossing_step
    {r u M X A : ℝ} (hr : 1 < r) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hA_nn : 0 ≤ A) (hM : shorterClockRatio r u ≤ M)
    (hineq : (1 - (1 - 1 / r) * u ^ 3) * X ≤
      ((1 - u + r * u) ^ 3 - (r ^ 3 - 1 / r) * u ^ 3) * A) :
    X ≤ M * A := by
  have hr_pos : 0 < r := by linarith only [hr]
  have hden_pos : 0 < 1 - (1 - 1 / r) * u ^ 3 := by
    have hinv_pos : 0 < 1 / r := div_pos one_pos hr_pos
    have hinv_lt1 : 1 / r < 1 := (div_lt_one hr_pos).mpr hr
    have hu3_le1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    have h1 : (1 - 1 / r) * u ^ 3 ≤ (1 - 1 / r) * 1 :=
      mul_le_mul_of_nonneg_left hu3_le1 (by linarith only [hinv_lt1])
    linarith only [h1, hinv_pos]
  have hnum_le : ((1 - u + r * u) ^ 3 - (r ^ 3 - 1 / r) * u ^ 3) ≤
      M * (1 - (1 - 1 / r) * u ^ 3) := by
    exact (div_le_iff₀ hden_pos).mp hM
  have h1 : (1 - (1 - 1 / r) * u ^ 3) * X ≤ (1 - (1 - 1 / r) * u ^ 3) * (M * A) := by
    calc (1 - (1 - 1 / r) * u ^ 3) * X
        ≤ ((1 - u + r * u) ^ 3 - (r ^ 3 - 1 / r) * u ^ 3) * A := hineq
      _ ≤ (M * (1 - (1 - 1 / r) * u ^ 3)) * A := mul_le_mul_of_nonneg_right hnum_le hA_nn
      _ = (1 - (1 - 1 / r) * u ^ 3) * (M * A) := by ring
  exact le_of_mul_le_mul_left h1 hden_pos

/-- **Route A Wave 3, Theorem 2.2 (Certified `r = 7/5` +42.67% Breakthrough to `0.472062`):**
Via exact positive sum-of-squares polynomial decomposition on `u ∈ [0, 1]`:
1. `∀ u ∈ [0, 1], shorterClockRatio (7 / 5) u ≤ 1566937 / 1000000`;
2. The certified shorter-clock threshold `Δ_th(7/5) := (1 - (5/7)^4) / (1566937 / 1000000)`
   strictly exceeds `472062 / 1000000 > 45 / 136`, beating the `WILSON_COARSE_PRESSURE.md`
   Eq. (14) baseline `45 / 136` by strictly more than `+42.66%`. -/
theorem routeA_thm2_2_r75_cert :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      shorterClockRatio (7 / 5) u ≤ 1566937 / 1000000) ∧
    ((472062 / 1000000 : ℝ) < (1 - (5 / 7 : ℝ) ^ 4) / (1566937 / 1000000)) ∧
    ((45 / 136 : ℝ) < 472062 / 1000000) ∧
    ((4266 / 10000 : ℝ) <
      ((1 - (5 / 7 : ℝ) ^ 4) / (1566937 / 1000000)) / (45 / 136) - 1) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro u hu0 hu1
  unfold shorterClockRatio
  have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
  have hden_pos : 0 < 1 - (1 - 1 / (7 / 5 : ℝ)) * u ^ 3 := by
    have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith only [hu3]
  rw [div_le_iff₀ hden_pos]
  have hsos : (1566937 / 1000000 : ℝ) * (1 - (1 - 1 / (7 / 5 : ℝ)) * u ^ 3) -
      ((1 - u + (7 / 5 : ℝ) * u) ^ 3 - ((7 / 5 : ℝ) ^ 3 - 1 / (7 / 5 : ℝ)) * u ^ 3) =
      ((1788729595521 / 1250000000000 : ℝ) * (1 - u) +
       (3686252095521 / 1250000000000 : ℝ) * u) * (u - 3147169 / 5000000) ^ 2 +
      (31515417382918719 / 31250000000000000000000000 : ℝ) * (1 - u) +
      (4024562142750418719 / 31250000000000000000000000 : ℝ) * u := by ring
  have hrhs_nn : 0 ≤ ((1788729595521 / 1250000000000 : ℝ) * (1 - u) +
       (3686252095521 / 1250000000000 : ℝ) * u) * (u - 3147169 / 5000000) ^ 2 +
      (31515417382918719 / 31250000000000000000000000 : ℝ) * (1 - u) +
      (4024562142750418719 / 31250000000000000000000000 : ℝ) * u := by positivity
  linarith only [hsos, hrhs_nn]

/-- **Route A Wave 3, Theorem 2.2 (Certified `r = 3/2` and Baseline `r = 2` SOS Bounds):**
1. At `r = 3/2`: `∀ u ∈ [0, 1], shorterClockRatio (3/2) u ≤ 17423 / 10000` and
   `Δ_th(3/2) > 46058 / 100000 > 45 / 136`;
2. At `r = 2`: `∀ u ∈ [0, 1], shorterClockRatio 2 u ≤ 17 / 6` and
   `Δ_th(2) = (1 - (1/2)^4) / (17 / 6) = 45 / 136`. -/
theorem routeA_thm2_2_r32_and_r2_certs :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → shorterClockRatio (3 / 2) u ≤ 17423 / 10000) ∧
    ((46058 / 100000 : ℝ) < (1 - (2 / 3 : ℝ) ^ 4) / (17423 / 10000)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → shorterClockRatio 2 u ≤ 17 / 6) ∧
    ((1 - (1 / 2 : ℝ) ^ 4) / (17 / 6) = 45 / 136) := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · intro u hu0 hu1
    unfold shorterClockRatio
    have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
    have hden_pos : 0 < 1 - (1 - 1 / (3 / 2 : ℝ)) * u ^ 3 := by
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
      linarith only [hu3]
    rw [div_le_iff₀ hden_pos]
    have hsos : (17423 / 10000 : ℝ) * (1 - (1 - 1 / (3 / 2 : ℝ)) * u ^ 3) -
        ((1 - u + (3 / 2 : ℝ) * u) ^ 3 - ((3 / 2 : ℝ) ^ 3 - 1 / (3 / 2 : ℝ)) * u ^ 3) =
        ((679801769 / 375000000 : ℝ) * (1 - u) +
         (476921423 / 125000000 : ℝ) * u) * (u - 15997 / 25000) ^ 2 +
        (12564487608079 / 234375000000000000 : ℝ) * (1 - u) +
        (15195063595579 / 234375000000000000 : ℝ) * u := by ring
    have hrhs_nn : 0 ≤ ((679801769 / 375000000 : ℝ) * (1 - u) +
         (476921423 / 125000000 : ℝ) * u) * (u - 15997 / 25000) ^ 2 +
        (12564487608079 / 234375000000000000 : ℝ) * (1 - u) +
        (15195063595579 / 234375000000000000 : ℝ) * u := by positivity
    linarith only [hsos, hrhs_nn]
  · intro u hu0 hu1
    unfold shorterClockRatio
    have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
    have hden_pos : 0 < 1 - (1 - 1 / (2 : ℝ)) * u ^ 3 := by
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
      linarith only [hu3]
    rw [div_le_iff₀ hden_pos]
    have hsos : (17 / 6 : ℝ) * (1 - (1 - 1 / (2 : ℝ)) * u ^ 3) -
        ((1 - u + (2 : ℝ) * u) ^ 3 - ((2 : ℝ) ^ 3 - 1 / (2 : ℝ)) * u ^ 3) =
        ((11801 / 3000 : ℝ) * (1 - u) + (9017 / 1000 : ℝ) * u) * (u - 341 / 500) ^ 2 +
        (2767919 / 750000000 : ℝ) * (1 - u) + (3623669 / 750000000 : ℝ) * u := by ring
    have hrhs_nn : 0 ≤ ((11801 / 3000 : ℝ) * (1 - u) + (9017 / 1000 : ℝ) * u) *
        (u - 341 / 500) ^ 2 + (2767919 / 750000000 : ℝ) * (1 - u) +
        (3623669 / 750000000 : ℝ) * u := by positivity
    linarith only [hsos, hrhs_nn]

/-! ### Section 2.2: Lemma 2.2 — Slope Monotonicity & Automatic Consistency -/

/-- **Route A Wave 3, Lemma 2.2 (Automatic Consistency, `AUDIT_ROUTE_A_WAVE3.md` §2):**
If `r > 1` and `(r * v - u) / (r ^ 2 - 1) ≤ b_lo ≤ u`, then automatically `v / r ≤ u`. -/
theorem routeA_lem2_2_automatic_consistency
    {r u v b_lo : ℝ} (hr : 1 < r)
    (hlo : (r * v - u) / (r ^ 2 - 1) ≤ b_lo) (hbu : b_lo ≤ u) :
    v / r ≤ u := by
  have hr_pos : 0 < r := by linarith only [hr]
  have hr2m1_pos : 0 < r ^ 2 - 1 := by nlinarith only [hr]
  have h1 : (r * v - u) / (r ^ 2 - 1) ≤ u := le_trans hlo hbu
  have h2 : r * v - u ≤ u * (r ^ 2 - 1) := (div_le_iff₀ hr2m1_pos).mp h1
  have h3 : r * v ≤ r ^ 2 * u := by linarith only [h2]
  rw [div_le_iff₀ hr_pos]
  nlinarith only [h3, hr_pos]

/-- **Route A Wave 3, Lemma 2.2 (Strict Endpoint Concavity Inequality):**
For ALL `r > 1` and ALL `θ ∈ (0, 1)`:
`1 + (r - 1) * θ < r ^ (-θ) * (1 + (r ^ 2 - 1) * θ)`. -/
theorem routeA_lem2_2_endpoint_slope_ineq
    {r θ : ℝ} (hr : 1 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 + (r - 1) * θ < r ^ (-θ) * (1 + (r ^ 2 - 1) * θ) := by
  have hr_pos : 0 < r := by linarith only [hr]
  have hrm1_pos : 0 < r - 1 := by linarith only [hr]
  have hr2m1_pos : 0 < r ^ 2 - 1 := by nlinarith only [hr]
  set g : ℝ → ℝ := fun x =>
    Real.log (1 + (r ^ 2 - 1) * x) - Real.log (1 + (r - 1) * x) - x * Real.log r
  set g' : ℝ → ℝ := fun x =>
    (r ^ 2 - 1) / (1 + (r ^ 2 - 1) * x) - (r - 1) / (1 + (r - 1) * x) - Real.log r
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hA_pos : 0 < 1 + (r ^ 2 - 1) * x := by nlinarith only [hr2m1_pos, hx.1]
    have hB_pos : 0 < 1 + (r - 1) * x := by nlinarith only [hrm1_pos, hx.1]
    have h1 : HasDerivAt (fun t => 1 + (r ^ 2 - 1) * t) (r ^ 2 - 1) x := by
      simpa using (hasDerivAt_id x).const_mul (r ^ 2 - 1) |>.const_add 1
    have h2 : HasDerivAt (fun t => 1 + (r - 1) * t) (r - 1) x := by
      simpa using (hasDerivAt_id x).const_mul (r - 1) |>.const_add 1
    have h3 : HasDerivAt (fun t => t * Real.log r) (Real.log r) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log r)
    have hlog1 := (h1.log (ne_of_gt hA_pos))
    have hlog2 := (h2.log (ne_of_gt hB_pos))
    exact (hlog1.sub hlog2).sub h3
  have hg'_strictAnti : StrictAntiOn g' (Set.Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
    · -- ContinuousOn g' [0, 1]
      refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const
      · exact continuousOn_const.div (by fun_prop) (fun x hx => ne_of_gt (by nlinarith only [hr2m1_pos, hx.1]))
      · exact continuousOn_const.div (by fun_prop) (fun x hx => ne_of_gt (by nlinarith only [hrm1_pos, hx.1]))
    · intro x hx
      rw [interior_Icc] at hx
      have hA_pos : 0 < 1 + (r ^ 2 - 1) * x := by nlinarith only [hr2m1_pos, hx.1]
      have hB_pos : 0 < 1 + (r - 1) * x := by nlinarith only [hrm1_pos, hx.1]
      have h1 : HasDerivAt (fun t => (r ^ 2 - 1) / (1 + (r ^ 2 - 1) * t))
          (-((r ^ 2 - 1) * (r ^ 2 - 1)) / (1 + (r ^ 2 - 1) * x) ^ 2) x := by
        have hd : HasDerivAt (fun t => 1 + (r ^ 2 - 1) * t) (r ^ 2 - 1) x := by
          simpa using (hasDerivAt_id x).const_mul (r ^ 2 - 1) |>.const_add 1
        simpa [neg_mul] using (hasDerivAt_const x (r ^ 2 - 1)).div hd (ne_of_gt hA_pos)
      have h2 : HasDerivAt (fun t => (r - 1) / (1 + (r - 1) * t))
          (-((r - 1) * (r - 1)) / (1 + (r - 1) * x) ^ 2) x := by
        have hd : HasDerivAt (fun t => 1 + (r - 1) * t) (r - 1) x := by
          simpa using (hasDerivAt_id x).const_mul (r - 1) |>.const_add 1
        simpa [neg_mul] using (hasDerivAt_const x (r - 1)).div hd (ne_of_gt hB_pos)
      have hg'' : HasDerivAt g'
          (-((r ^ 2 - 1) * (r ^ 2 - 1)) / (1 + (r ^ 2 - 1) * x) ^ 2 -
           (-((r - 1) * (r - 1)) / (1 + (r - 1) * x) ^ 2) - 0) x :=
        (h1.sub h2).sub (hasDerivAt_const x (Real.log r))
      rw [hg''.deriv]
      have hA_ne : 1 + (r ^ 2 - 1) * x ≠ 0 := ne_of_gt hA_pos
      have hB_ne : 1 + (r - 1) * x ≠ 0 := ne_of_gt hB_pos
      have hA2_ne : (1 + (r ^ 2 - 1) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hA_ne
      have hB2_ne : (1 + (r - 1) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hB_ne
      have hfrac : -((r ^ 2 - 1) * (r ^ 2 - 1)) / (1 + (r ^ 2 - 1) * x) ^ 2 -
          -((r - 1) * (r - 1)) / (1 + (r - 1) * x) ^ 2 - 0 =
          ((r - 1) ^ 2 * ((1 + (r ^ 2 - 1) * x) ^ 2 - ((r + 1) * (1 + (r - 1) * x)) ^ 2)) /
          ((1 + (r ^ 2 - 1) * x) ^ 2 * (1 + (r - 1) * x) ^ 2) := by
        rw [sub_zero, div_sub_div _ _ hA2_ne hB2_ne]
        congr 1; ring
      rw [hfrac]
      refine div_neg_of_neg_of_pos ?_ (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hB_pos))
      have hdiff_neg : (1 + (r ^ 2 - 1) * x) - (r + 1) * (1 + (r - 1) * x) = -r := by ring
      have hsum_pos : 0 < (1 + (r ^ 2 - 1) * x) + (r + 1) * (1 + (r - 1) * x) := by
        nlinarith only [hA_pos, hB_pos, hr_pos]
      have hsq_neg : (1 + (r ^ 2 - 1) * x) ^ 2 - ((r + 1) * (1 + (r - 1) * x)) ^ 2 < 0 := by
        nlinarith only [hdiff_neg, hsum_pos, hr_pos]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hrm1_pos) hsq_neg
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by
    have hA : 1 + (r ^ 2 - 1) * 1 = r ^ 2 := by ring
    have hB : 1 + (r - 1) * 1 = r := by ring
    simp only [g, hA, hB, one_mul, Real.log_pow]
    ring
  have hθ_pos_g : 0 < g θ := by
    -- By MVT on [0, θ] and [θ, 1], g' strictly decreasing gives g(θ)/θ = g'(c₁) > g'(c₂) = -g(θ)/(1 - θ)
    have hcont_g : ContinuousOn g (Set.Icc 0 1) :=
      fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ1]
    obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope g g' hθ0
      (hcont_g.mono (Set.Icc_subset_Icc_right (le_of_lt hθ1)))
      (fun x hx => hg_deriv x ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hθ1)⟩)
    obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope g g' hθ1
      (hcont_g.mono (Set.Icc_subset_Icc_left (le_of_lt hθ0)))
      (fun x hx => hg_deriv x ⟨le_of_lt (lt_trans hθ0 hx.1), le_of_lt hx.2⟩)
    rw [hg0, sub_zero, sub_zero] at hslope1
    rw [hg1, zero_sub] at hslope2
    have hc₁_mem : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc₁.1, le_of_lt (lt_trans hc₁.2 hθ1)⟩
    have hc₂_mem : c₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (lt_trans hθ0 hc₂.1), le_of_lt hc₂.2⟩
    have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hlt : g' c₂ < g' c₁ := hg'_strictAnti hc₁_mem hc₂_mem hc₁_lt_c₂
    rw [hslope1, hslope2, neg_div] at hlt
    have hsum_pos : 0 < g θ / θ + g θ / (1 - θ) := by linarith only [hlt]
    have hfact : g θ / θ + g θ / (1 - θ) = g θ / (θ * (1 - θ)) := by
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
      have h1m_ne : 1 - θ ≠ 0 := ne_of_gt h1mθ_pos
      field_simp [hθ_ne, h1m_ne]; ring
    rw [hfact] at hsum_pos
    exact pos_of_mul_pos_left (by
      have hmul := (lt_div_iff₀ (mul_pos hθ0 h1mθ_pos)).mp hsum_pos
      simpa using hmul) (by norm_num : (0 : ℝ) ≤ 1)
  -- Exponentiate g θ > 0!
  have hA_pos : 0 < 1 + (r ^ 2 - 1) * θ := by nlinarith only [hr2m1_pos, hθ0]
  have hB_pos : 0 < 1 + (r - 1) * θ := by nlinarith only [hrm1_pos, hθ0]
  have hlog_lt : Real.log (1 + (r - 1) * θ) < Real.log (r ^ (-θ) * (1 + (r ^ 2 - 1) * θ)) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hr_pos _)) (ne_of_gt hA_pos),
      Real.log_rpow hr_pos]
    change 0 < Real.log (1 + (r ^ 2 - 1) * θ) - Real.log (1 + (r - 1) * θ) - θ * Real.log r at hθ_pos_g
    linarith only [hθ_pos_g]
  exact (Real.log_lt_log_iff hB_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _) hA_pos)).mp hlog_lt

/-- The 1D remainder log-convexity bound `Φ_r(β; u, v, s)` of Route A Wave 3 Lemma 2.2. -/
def remainderLogCvxBound (r u v s β : ℝ) : ℝ :=
  let θ := (s - 1) / (r - 1)
  β * s + (u - β) ^ (1 - θ) * (v - r * β) ^ θ

/-- **Route A Wave 3, Lemma 2.2 (Complete Slope Monotonicity Theorem):**
For ALL `r > 1`, `s ∈ (1, r)`, `u > 0`, `v > 0`:
1. On `[max 0 ((r * v - u) / (r ^ 2 - 1)), v / r)` (whenever `(r * v - u) / (r ^ 2 - 1) ≤ u`),
   the derivative of `β ↦ Φ_r(β; u, v, s)` is strictly negative;
2. Consequently, whenever `u_true ≤ u`, `v_true ≤ v`, `0 ≤ b_lo`, `(r * v - u)/(r ^ 2 - 1) ≤ b_lo`,
   `b_lo ≤ β_true`, `β_true ≤ v_true / r`, and `β_true ≤ u_true`, we have
   `Φ_r(β_true; u_true, v_true, s) ≤ Φ_r(β_true; u, v, s) ≤ Φ_r(b_lo; u, v, s)`. -/
theorem routeA_lem2_2_slope_monotonicity
    {r s u v u_true v_true b_lo β_true : ℝ}
    (hr : 1 < r) (hs1 : 1 < s) (hsr : s < r)
    (hu_le : u_true ≤ u) (hv_le : v_true ≤ v)
    (hlo_bound : (r * v - u) / (r ^ 2 - 1) ≤ b_lo)
    (hlo_le_β : b_lo ≤ β_true)
    (hβ_le_vr : β_true ≤ v_true / r) (hβ_le_ut : β_true ≤ u_true) :
    (remainderLogCvxBound r u_true v_true s β_true ≤
      remainderLogCvxBound r u v s β_true) ∧
    (remainderLogCvxBound r u v s β_true ≤
      remainderLogCvxBound r u v s b_lo) := by
  have hr_pos : 0 < r := by linarith only [hr]
  have hrm1_pos : 0 < r - 1 := by linarith only [hr]
  have hr2m1_pos : 0 < r ^ 2 - 1 := by nlinarith only [hr]
  set θ := (s - 1) / (r - 1)
  have hθ0 : 0 < θ := div_pos (by linarith only [hs1]) hrm1_pos
  have hθ1 : θ < 1 := (div_lt_one hrm1_pos).mpr (by linarith only [hsr])
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ1]
  have hs_eq : s = 1 + (r - 1) * θ := by
    have hne : r - 1 ≠ 0 := ne_of_gt hrm1_pos
    change s = 1 + (r - 1) * ((s - 1) / (r - 1))
    field_simp [hne]; ring
  -- Part 1: Monotonicity in (u, v)
  have h_uv_mon : remainderLogCvxBound r u_true v_true s β_true ≤
      remainderLogCvxBound r u v s β_true := by
    unfold remainderLogCvxBound
    have hut_nn : 0 ≤ u_true - β_true := by linarith only [hβ_le_ut]
    have hvt_nn : 0 ≤ v_true - r * β_true := by
      have h1 : r * β_true ≤ v_true := by
        have h2 := (le_div_iff₀ hr_pos).mp hβ_le_vr
        linarith only [h2]
      linarith only [h1]
    have h1 : (u_true - β_true) ^ (1 - θ) ≤ (u - β_true) ^ (1 - θ) :=
      Real.rpow_le_rpow hut_nn (by linarith only [hu_le]) (le_of_lt h1mθ_pos)
    have h2 : (v_true - r * β_true) ^ θ ≤ (v - r * β_true) ^ θ :=
      Real.rpow_le_rpow hvt_nn (by linarith only [hv_le]) (le_of_lt hθ0)
    have h3 : 0 ≤ (u_true - β_true) ^ (1 - θ) := Real.rpow_nonneg hut_nn _
    have h4 : 0 ≤ (v - r * β_true) ^ θ := Real.rpow_nonneg (by linarith only [hvt_nn, hv_le]) _
    have hprod : (u_true - β_true) ^ (1 - θ) * (v_true - r * β_true) ^ θ ≤
        (u - β_true) ^ (1 - θ) * (v - r * β_true) ^ θ :=
      calc (u_true - β_true) ^ (1 - θ) * (v_true - r * β_true) ^ θ
          ≤ (u_true - β_true) ^ (1 - θ) * (v - r * β_true) ^ θ :=
            mul_le_mul_of_nonneg_left h2 h3
        _ ≤ (u - β_true) ^ (1 - θ) * (v - r * β_true) ^ θ :=
            mul_le_mul_of_nonneg_right h1 h4
    linarith only [hprod]
  -- Part 2: Antitonicity in β on [b_lo, β_true] via strictly negative derivative on (b_lo, β_true)
  have h_β_anti : remainderLogCvxBound r u v s β_true ≤
      remainderLogCvxBound r u v s b_lo := by
    have hbu : b_lo ≤ u := le_trans hlo_le_β (le_trans hβ_le_ut hu_le)
    have hvr_le_u : v / r ≤ u := routeA_lem2_2_automatic_consistency hr hlo_bound hbu
    have hβ_le_vr' : β_true ≤ v / r :=
      le_trans hβ_le_vr (div_le_div_of_nonneg_right hv_le (le_of_lt hr_pos))
    -- Auxiliary: t ↦ (1 - θ) t^θ + r θ t^(θ - 1) is strictly decreasing on (0, 1/r]
    have h_t_min : ∀ t : ℝ, 0 < t → t ≤ 1 / r →
        r ^ (-θ) * (1 + (r ^ 2 - 1) * θ) ≤ (1 - θ) * t ^ θ + r * θ * t ^ (θ - 1) := by
      intro t ht_pos ht_le
      set ψ : ℝ → ℝ := fun x => (1 - θ) * x ^ θ + r * θ * x ^ (θ - 1)
      have hψ_at_inv : ψ (1 / r) = r ^ (-θ) * (1 + (r ^ 2 - 1) * θ) := by
        simp only [ψ]
        have h1 : (1 / r) ^ θ = r ^ (-θ) := by
          rw [one_div, Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
        have h2 : (1 / r) ^ (θ - 1) = r * r ^ (-θ) := by
          rw [one_div, Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
          have hexp : -(θ - 1) = 1 + (-θ) := by ring
          rw [hexp, Real.rpow_add hr_pos, Real.rpow_one]
        rw [h1, h2]
        ring
      rw [← hψ_at_inv]
      have hψ_anti : AntitoneOn ψ (Set.Icc t (1 / r)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t (1 / r)) ?_ ?_ ?_
        · intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1
          have h1 : ContinuousAt (fun y => (1 - θ) * y ^ θ) x :=
            continuousAt_const.mul (Real.continuousAt_rpow_const x θ (Or.inl (ne_of_gt hx_pos)))
          have h2 : ContinuousAt (fun y => r * θ * y ^ (θ - 1)) x :=
            continuousAt_const.mul (Real.continuousAt_rpow_const x (θ - 1) (Or.inl (ne_of_gt hx_pos)))
          exact (h1.add h2).continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans ht_pos hx.1
          have h1 := ((hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx_pos)) (p := θ)).const_mul (1 - θ)
          have h2 := ((hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx_pos)) (p := θ - 1)).const_mul (r * θ)
          exact (h1.add h2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans ht_pos hx.1
          have hx_lt_r : x < r := by
            have h1r_lt1 : 1 / r < 1 := (div_lt_one hr_pos).mpr hr
            linarith only [hx.2, h1r_lt1, hr]
          have h1 : HasDerivAt (fun y => (1 - θ) * y ^ θ) ((1 - θ) * (θ * x ^ (θ - 1) * 1)) x := by
            convert ((hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx_pos)) (p := θ)).const_mul (1 - θ) using 1
            simp only [id_eq]; ring
          have h2 : HasDerivAt (fun y => r * θ * y ^ (θ - 1))
              (r * θ * ((θ - 1) * x ^ (θ - 1 - 1) * 1)) x := by
            convert ((hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx_pos)) (p := θ - 1)).const_mul (r * θ) using 1
            simp only [id_eq]; ring
          have hd : HasDerivAt ψ
              ((1 - θ) * (θ * x ^ (θ - 1) * 1) + r * θ * ((θ - 1) * x ^ (θ - 1 - 1) * 1)) x :=
            h1.add h2
          rw [hd.deriv]
          have hexp1 : x ^ (θ - 1) = x * x ^ (θ - 2) := by
            have he : θ - 1 = 1 + (θ - 2) := by ring
            rw [he, Real.rpow_add hx_pos, Real.rpow_one]
          have hfact : (1 - θ) * (θ * x ^ (θ - 1) * 1) + r * θ * ((θ - 1) * x ^ (θ - 1 - 1) * 1) =
              θ * (1 - θ) * x ^ (θ - 2) * (x - r) := by
            have hsub : θ - 1 - 1 = θ - 2 := by ring
            rw [hsub, hexp1]
            ring
          rw [hfact]
          have hpos : 0 < θ * (1 - θ) * x ^ (θ - 2) :=
            mul_pos (mul_pos hθ0 h1mθ_pos) (Real.rpow_pos_of_pos hx_pos _)
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (by linarith only [hx_lt_r])
      exact hψ_anti (Set.left_mem_Icc.mpr ht_le) (Set.right_mem_Icc.mpr ht_le) ht_le
    -- Now prove AntitoneOn (remainderLogCvxBound r u v s) (Icc b_lo β_true)
    have hΦ_anti : AntitoneOn (remainderLogCvxBound r u v s) (Set.Icc b_lo β_true) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc b_lo β_true) ?_ ?_ ?_
      · -- ContinuousOn (since 1 - θ ≥ 0 and θ ≥ 0)
        unfold remainderLogCvxBound
        have hc1 : Continuous (fun β : ℝ => β * s) := continuous_id.mul continuous_const
        have hc2 : Continuous (fun β : ℝ => (u - β) ^ (1 - θ)) :=
          (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (le_of_lt h1mθ_pos))
        have hc3 : Continuous (fun β : ℝ => (v - r * β) ^ θ) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
            (fun _ => Or.inr (le_of_lt hθ0))
        exact (hc1.add (hc2.mul hc3)).continuousOn
      · -- DifferentiableOn on Ioo b_lo β_true
        intro β hβ
        rw [interior_Icc] at hβ
        have hvβ_pos : 0 < v - r * β := by
          have h1 : β < v / r := lt_of_lt_of_le hβ.2 hβ_le_vr'
          have h2 : r * β < v := by
            have h3 := (lt_div_iff₀ hr_pos).mp h1
            linarith only [h3]
          linarith only [h2]
        have huβ_pos : 0 < u - β := by
          have h1 : β < v / r := lt_of_lt_of_le hβ.2 hβ_le_vr'
          linarith only [h1, hvr_le_u]
        have hd0 : HasDerivAt (fun x => x * s) s β := by simpa using (hasDerivAt_id β).mul_const s
        have hd1 : HasDerivAt (fun x => (u - x) ^ (1 - θ))
            ((1 - θ) * (u - β) ^ (1 - θ - 1) * (-1)) β := by
          have hsub : HasDerivAt (fun x => u - x) (-1) β := by
            simpa using (hasDerivAt_const β u).sub (hasDerivAt_id β)
          convert hsub.rpow_const (Or.inl (ne_of_gt huβ_pos)) (p := 1 - θ) using 1; ring
        have hd2 : HasDerivAt (fun x => (v - r * x) ^ θ)
            (θ * (v - r * β) ^ (θ - 1) * (-r)) β := by
          have hsub : HasDerivAt (fun x => v - r * x) (-r) β := by
            simpa using (hasDerivAt_const β v).sub ((hasDerivAt_id β).const_mul r)
          convert hsub.rpow_const (Or.inl (ne_of_gt hvβ_pos)) (p := θ) using 1; ring
        exact (hd0.add (hd1.mul hd2)).differentiableAt.differentiableWithinAt
      · -- deriv ≤ 0 on Ioo b_lo β_true (actually strictly < 0!)
        intro β hβ
        rw [interior_Icc] at hβ
        have hvβ_pos : 0 < v - r * β := by
          have h1 : β < v / r := lt_of_lt_of_le hβ.2 hβ_le_vr'
          have h2 := (lt_div_iff₀ hr_pos).mp h1
          linarith only [h2]
        have huβ_pos : 0 < u - β := by
          have h1 : β < v / r := lt_of_lt_of_le hβ.2 hβ_le_vr'
          linarith only [h1, hvr_le_u]
        have hd0 : HasDerivAt (fun x => x * s) s β := by simpa using (hasDerivAt_id β).mul_const s
        have hd1 : HasDerivAt (fun x => (u - x) ^ (1 - θ))
            ((1 - θ) * (u - β) ^ (1 - θ - 1) * (-1)) β := by
          have hsub : HasDerivAt (fun x => u - x) (-1) β := by
            simpa using (hasDerivAt_const β u).sub (hasDerivAt_id β)
          convert hsub.rpow_const (Or.inl (ne_of_gt huβ_pos)) (p := 1 - θ) using 1; ring
        have hd2 : HasDerivAt (fun x => (v - r * x) ^ θ)
            (θ * (v - r * β) ^ (θ - 1) * (-r)) β := by
          have hsub : HasDerivAt (fun x => v - r * x) (-r) β := by
            simpa using (hasDerivAt_const β v).sub ((hasDerivAt_id β).const_mul r)
          convert hsub.rpow_const (Or.inl (ne_of_gt hvβ_pos)) (p := θ) using 1; ring
        have hd : HasDerivAt (fun x => x * s + (u - x) ^ (1 - θ) * (v - r * x) ^ θ)
            (s + ((1 - θ) * (u - β) ^ (1 - θ - 1) * (-1) * (v - r * β) ^ θ +
              (u - β) ^ (1 - θ) * (θ * (v - r * β) ^ (θ - 1) * (-r)))) β :=
          hd0.add (hd1.mul hd2)
        change deriv (fun x => x * s + (u - x) ^ (1 - θ) * (v - r * x) ^ θ) β ≤ 0
        rw [hd.deriv]
        set t := (v - r * β) / (u - β)
        have ht_pos : 0 < t := div_pos hvβ_pos huβ_pos
        have ht_le : t ≤ 1 / r := by
          rw [div_le_div_iff₀ huβ_pos hr_pos]
          have hβ_ge : (r * v - u) / (r ^ 2 - 1) ≤ β := le_trans hlo_bound (le_of_lt hβ.1)
          have hmul : r * v - u ≤ β * (r ^ 2 - 1) := (div_le_iff₀ hr2m1_pos).mp hβ_ge
          nlinarith only [hmul]
        have ht_pow1 : (u - β) ^ (1 - θ - 1) * (v - r * β) ^ θ = t ^ θ := by
          have hsub : 1 - θ - 1 = -θ := by ring
          rw [hsub, Real.rpow_neg (le_of_lt huβ_pos),
            Real.div_rpow (le_of_lt hvβ_pos) (le_of_lt huβ_pos)]
          ring
        have ht_pow2 : (u - β) ^ (1 - θ) * (v - r * β) ^ (θ - 1) = t ^ (θ - 1) := by
          have hsub : 1 - θ = -(θ - 1) := by ring
          rw [hsub, Real.rpow_neg (le_of_lt huβ_pos),
            Real.div_rpow (le_of_lt hvβ_pos) (le_of_lt huβ_pos)]
          ring
        have hderiv_eq : s + ((1 - θ) * (u - β) ^ (1 - θ - 1) * -1 * (v - r * β) ^ θ +
            (u - β) ^ (1 - θ) * (θ * (v - r * β) ^ (θ - 1) * -r)) =
            s - ((1 - θ) * t ^ θ + r * θ * t ^ (θ - 1)) := by
          calc s + ((1 - θ) * (u - β) ^ (1 - θ - 1) * -1 * (v - r * β) ^ θ +
              (u - β) ^ (1 - θ) * (θ * (v - r * β) ^ (θ - 1) * -r))
              = s - ((1 - θ) * ((u - β) ^ (1 - θ - 1) * (v - r * β) ^ θ) +
                r * θ * ((u - β) ^ (1 - θ) * (v - r * β) ^ (θ - 1))) := by ring
            _ = s - ((1 - θ) * t ^ θ + r * θ * t ^ (θ - 1)) := by rw [ht_pow1, ht_pow2]
        rw [hderiv_eq]
        have h_strict := routeA_lem2_2_endpoint_slope_ineq hr hθ0 hθ1
        have h_min := h_t_min t ht_pos ht_le
        linarith only [hs_eq, h_strict, h_min]
    exact hΦ_anti (Set.left_mem_Icc.mpr hlo_le_β) (Set.right_mem_Icc.mpr hlo_le_β) hlo_le_β
  exact ⟨h_uv_mon, h_β_anti⟩

/-! ### Section 2.3: Theorem 1.1 — 8-Cell Convex-Duality Swap Coupling Eq. (13) -/

/-- **Route A Wave 3, Theorem 1.1 (Pointwise 5-Line Convex-Duality Tangent Step):**
For all real `c, L, lam` with `c ≤ L`, setting `x := max c lam`:
`exp (-x / 2) - (1 / 2) * exp (-lam / 2) * (L - x) ≤ exp (-L / 2)`. -/
theorem routeA_thm1_1_tangent_step
    {c L lam : ℝ} (hcL : c ≤ L) :
    let x := max c lam
    Real.exp (-x / 2) - (1 / 2) * Real.exp (-lam / 2) * (L - x) ≤ Real.exp (-L / 2) := by
  intro x
  have hconv : Real.exp (-x / 2) * (1 - (L - x) / 2) ≤ Real.exp (-L / 2) := by
    have h1 := Real.add_one_le_exp (-(L - x) / 2)
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-x / 2)))
    have hlhs : Real.exp (-x / 2) * (-(L - x) / 2 + 1) =
        Real.exp (-x / 2) * (1 - (L - x) / 2) := by ring
    have hrhs : Real.exp (-x / 2) * Real.exp (-(L - x) / 2) = Real.exp (-L / 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    linarith only [hmul, hlhs, hrhs]
  by_cases hcl : c ≤ lam
  · have hx : x = lam := max_eq_right hcl
    rw [hx] at hconv ⊢
    linarith only [hconv]
  · push_neg at hcl
    have hx : x = c := max_eq_left (le_of_lt hcl)
    have hLmx_nn : 0 ≤ L - x := by rw [hx]; linarith only [hcL]
    have hexp_le : Real.exp (-x / 2) ≤ Real.exp (-lam / 2) := by
      rw [hx]
      exact Real.exp_le_exp.mpr (by linarith only [hcl])
    have hstep : Real.exp (-x / 2) - (1 / 2) * Real.exp (-lam / 2) * (L - x) ≤
        Real.exp (-x / 2) * (1 - (L - x) / 2) := by
      nlinarith only [hexp_le, hLmx_nn]
    linarith only [hstep, hconv]

/-- **Route A Wave 3, Theorem 1.1 (Multi-Cell Convex-Duality Swap Coupling Eq. (13)):**
For any finite partition `s : Finset ι` (e.g., the 8 cells of `ℤ₂³`), weights `P k ≥ 0`,
cell floors `c k ≤ L k`, average bound `∑ P k * L k ≤ I₀`, and `∑ P k * exp (-L k / 2) ≤ A`:
for every dual multiplier `lam : ℝ`,
`(∑ k ∈ s, P k * exp (-(max (c k) lam) / 2)) - (1 / 2) * exp (-lam / 2) * (I₀ - ∑ k ∈ s, P k * max (c k) lam) ≤ A`. -/
theorem routeA_thm1_1_convex_duality_swap
    {ι : Type*} (s : Finset ι) (P c L : ι → ℝ) {I₀ A : ℝ}
    (hP_nn : ∀ k ∈ s, 0 ≤ P k)
    (hcL : ∀ k ∈ s, c k ≤ L k)
    (hI₀ : ∑ k ∈ s, P k * L k ≤ I₀)
    (hA : ∑ k ∈ s, P k * Real.exp (-L k / 2) ≤ A) (lam : ℝ) :
    (∑ k ∈ s, P k * Real.exp (-(max (c k) lam) / 2)) -
      (1 / 2) * Real.exp (-lam / 2) * (I₀ - ∑ k ∈ s, P k * max (c k) lam) ≤ A := by
  have hsum : ∑ k ∈ s, P k * (Real.exp (-(max (c k) lam) / 2) -
      (1 / 2) * Real.exp (-lam / 2) * (L k - max (c k) lam)) ≤
      ∑ k ∈ s, P k * Real.exp (-L k / 2) :=
    Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (routeA_thm1_1_tangent_step (hcL k hk)) (hP_nn k hk))
  have hexp : ∑ k ∈ s, P k * (Real.exp (-(max (c k) lam) / 2) -
      (1 / 2) * Real.exp (-lam / 2) * (L k - max (c k) lam)) =
      (∑ k ∈ s, P k * Real.exp (-(max (c k) lam) / 2)) -
      (1 / 2) * Real.exp (-lam / 2) *
        ((∑ k ∈ s, P k * L k) - (∑ k ∈ s, P k * max (c k) lam)) := by
    have h1 : ∀ k ∈ s, P k * (Real.exp (-(max (c k) lam) / 2) -
        (1 / 2) * Real.exp (-lam / 2) * (L k - max (c k) lam)) =
        P k * Real.exp (-(max (c k) lam) / 2) -
        ((1 / 2) * Real.exp (-lam / 2)) * (P k * L k - P k * max (c k) lam) := fun k _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-lam / 2) := by positivity
  have hmono : (1 / 2) * Real.exp (-lam / 2) *
      ((∑ k ∈ s, P k * L k) - (∑ k ∈ s, P k * max (c k) lam)) ≤
      (1 / 2) * Real.exp (-lam / 2) * (I₀ - ∑ k ∈ s, P k * max (c k) lam) :=
    mul_le_mul_of_nonneg_left (by linarith only [hI₀]) hcoef_nn
  linarith only [hsum, hexp, hmono, hA]

/-! ### Section 2.4: Theorem 3.2 — 4D `O(2)` Exact 8-Flat-Twist Cohomology & Koszul Exactness -/

/-- Exterior product `w ∧ a : Λ²(𝔽₂⁴)` for `w, a : Fin 4 → Bool`,
ordered as `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def o2Wedge11 (w a : Fin 4 → Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => xor (w 0 && a 1) (w 1 && a 0)
  | ⟨1, _⟩ => xor (w 0 && a 2) (w 2 && a 0)
  | ⟨2, _⟩ => xor (w 0 && a 3) (w 3 && a 0)
  | ⟨3, _⟩ => xor (w 1 && a 2) (w 2 && a 1)
  | ⟨4, _⟩ => xor (w 1 && a 3) (w 3 && a 1)
  | ⟨5, _⟩ => xor (w 2 && a 3) (w 3 && a 2)

/-- Exterior product `w ∧ ω : Λ³(𝔽₂⁴)` for `w : Fin 4 → Bool` and `ω : Fin 6 → Bool`,
ordered by omitted index `0 ↦ (1,2,3)`, `1 ↦ (0,2,3)`, `2 ↦ (0,1,3)`, `3 ↦ (0,1,2)`. -/
def o2Wedge12 (w : Fin 4 → Bool) (ω : Fin 6 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => xor (xor (w 1 && ω 5) (w 2 && ω 4)) (w 3 && ω 3)
  | ⟨1, _⟩ => xor (xor (w 0 && ω 5) (w 2 && ω 2)) (w 3 && ω 1)
  | ⟨2, _⟩ => xor (xor (w 0 && ω 4) (w 1 && ω 2)) (w 3 && ω 0)
  | ⟨3, _⟩ => xor (xor (w 0 && ω 3) (w 1 && ω 1)) (w 2 && ω 0)

/-- Explicit contraction section `ι_k(ω) : Fin 4 → Bool` satisfying `ι_k(ω)(k) = false`. -/
def o2Contract (k : Fin 4) (ω : Fin 6 → Bool) : Fin 4 → Bool :=
  match k with
  | ⟨0, _⟩ => ![false, ω 0, ω 1, ω 2]
  | ⟨1, _⟩ => ![ω 0, false, ω 3, ω 4]
  | ⟨2, _⟩ => ![ω 1, ω 3, false, ω 5]
  | ⟨3, _⟩ => ![ω 2, ω 4, ω 5, false]

private lemma bool_wedge_cube_zero (x y z u v t : Bool) :
    xor (xor (x && xor (y && t) (z && v)) (y && xor (x && t) (z && u)))
      (z && xor (x && v) (y && u)) = false := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases t <;> rfl

private lemma bool_xor_eq_false_imp0 (a b c : Bool)
    (h : xor (xor a b) c = false) : xor b c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_xor_eq_false_imp1 (a b c : Bool)
    (h : xor (xor a b) c = false) : xor a c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_xor_eq_false_imp2 (a b c : Bool)
    (h : xor (xor a b) c = false) : xor a b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma o2Contract_self_false (k : Fin 4) (ω : Fin 6 → Bool) :
    o2Contract k ω k = false := by
  fin_cases k <;> rfl

private lemma o2Contract_left_inv {w : Fin 4 → Bool} {k : Fin 4}
    (hwk : w k = true) (a : Fin 4 → Bool) (hak : a k = false) :
    o2Contract k (o2Wedge11 w a) = a := by
  funext i
  fin_cases k
  · have hw0 : w 0 = true := hwk
    have ha0 : a 0 = false := hak
    fin_cases i <;> simp [o2Contract, o2Wedge11, hw0, ha0]
  · have hw1 : w 1 = true := hwk
    have ha1 : a 1 = false := hak
    fin_cases i <;> simp [o2Contract, o2Wedge11, hw1, ha1]
  · have hw2 : w 2 = true := hwk
    have ha2 : a 2 = false := hak
    fin_cases i <;> simp [o2Contract, o2Wedge11, hw2, ha2]
  · have hw3 : w 3 = true := hwk
    have ha3 : a 3 = false := hak
    fin_cases i <;> simp [o2Contract, o2Wedge11, hw3, ha3]

private lemma o2Contract_right_inv {w : Fin 4 → Bool} {k : Fin 4}
    (hwk : w k = true) {ω : Fin 6 → Bool}
    (hclosed : o2Wedge12 w ω = fun _ => false) :
    o2Wedge11 w (o2Contract k ω) = ω := by
  have h0 : xor (xor (w 1 && ω 5) (w 2 && ω 4)) (w 3 && ω 3) = false := congr_fun hclosed 0
  have h1 : xor (xor (w 0 && ω 5) (w 2 && ω 2)) (w 3 && ω 1) = false := congr_fun hclosed 1
  have h2 : xor (xor (w 0 && ω 4) (w 1 && ω 2)) (w 3 && ω 0) = false := congr_fun hclosed 2
  have h3 : xor (xor (w 0 && ω 3) (w 1 && ω 1)) (w 2 && ω 0) = false := congr_fun hclosed 3
  funext j
  fin_cases k
  · -- k = 0, w 0 = true
    have hw0 : w 0 = true := hwk
    rw [hw0] at h1 h2 h3
    simp only [Bool.true_and] at h1 h2 h3
    fin_cases j
    · simp [o2Wedge11, o2Contract, hw0]
    · simp [o2Wedge11, o2Contract, hw0]
    · simp [o2Wedge11, o2Contract, hw0]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_one, Matrix.cons_val_two]
      exact bool_xor_eq_false_imp0 (ω 3) (w 1 && ω 1) (w 2 && ω 0) h3
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_one, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp0 (ω 4) (w 1 && ω 2) (w 3 && ω 0) h2
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_two, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp0 (ω 5) (w 2 && ω 2) (w 3 && ω 1) h1
  · -- k = 1, w 1 = true
    have hw1 : w 1 = true := hwk
    rw [hw1] at h0 h2 h3
    simp only [Bool.true_and] at h0 h2 h3
    fin_cases j
    · simp [o2Wedge11, o2Contract, hw1]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_two]
      exact bool_xor_eq_false_imp1 (w 0 && ω 3) (ω 1) (w 2 && ω 0) h3
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp1 (w 0 && ω 4) (ω 2) (w 3 && ω 0) h2
    · simp [o2Wedge11, o2Contract, hw1]
    · simp [o2Wedge11, o2Contract, hw1]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_two, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp0 (ω 5) (w 2 && ω 4) (w 3 && ω 3) h0
  · -- k = 2, w 2 = true
    have hw2 : w 2 = true := hwk
    rw [hw2] at h0 h1 h3
    simp only [Bool.true_and] at h0 h1 h3
    fin_cases j
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact bool_xor_eq_false_imp2 (w 0 && ω 3) (w 1 && ω 1) (ω 0) h3
    · simp [o2Wedge11, o2Contract, hw2]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp1 (w 0 && ω 5) (ω 2) (w 3 && ω 1) h1
    · simp [o2Wedge11, o2Contract, hw2]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_one, Matrix.cons_val_three]
      exact bool_xor_eq_false_imp1 (w 1 && ω 5) (ω 4) (w 3 && ω 3) h0
    · simp [o2Wedge11, o2Contract, hw2]
  · -- k = 3, w 3 = true
    have hw3 : w 3 = true := hwk
    rw [hw3] at h0 h1 h2
    simp only [Bool.true_and] at h0 h1 h2
    fin_cases j
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact bool_xor_eq_false_imp2 (w 0 && ω 4) (w 1 && ω 2) (ω 0) h2
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_zero, Matrix.cons_val_two]
      exact bool_xor_eq_false_imp2 (w 0 && ω 5) (w 2 && ω 2) (ω 1) h1
    · simp [o2Wedge11, o2Contract, hw3]
    · simp only [o2Wedge11, o2Contract, Matrix.cons_val_one, Matrix.cons_val_two]
      exact bool_xor_eq_false_imp2 (w 1 && ω 5) (w 2 && ω 4) (ω 3) h0
    · simp [o2Wedge11, o2Contract, hw3]
    · simp [o2Wedge11, o2Contract, hw3]

/-- **Route A Wave 3, Theorem 3.2(i) (Trivial Winding `w = 0` Gives Exactly `1` Flat Twist):**
For `w = 0 ∈ 𝔽₂⁴`, the flat-twist subspace `{0 ∧ α : α ∈ 𝔽₂⁴}` is `{0}`, of cardinality `1`. -/
theorem o2_wedge11_zero_card :
    (Finset.univ.image (o2Wedge11 (fun _ => false))).card = 1 := by
  have himg : Finset.univ.image (o2Wedge11 (fun _ => false)) = {fun _ => false} := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      funext j
      fin_cases j <;> rfl
    · rintro rfl
      refine ⟨fun _ => false, ?_⟩
      funext j
      fin_cases j <;> rfl
  rw [himg, Finset.card_singleton]

/-- **Route A Wave 3, Theorem 3.2(iii) (Constructive Koszul Exactness on `𝔽₂⁴`):**
For EVERY nonzero `w : Fin 4 → Bool` and EVERY 2-form `ω : Fin 6 → Bool`:
`(∃ α : Fin 4 → Bool, w ∧ α = ω) ↔ w ∧ ω = 0`
(proving that every non-flat twist carries a nonzero Dirac monopole worldline `w ∧ ω ≠ 0`!). -/
theorem o2_koszul_exactness
    (w : Fin 4 → Bool) (hw : w ≠ fun _ => false) (ω : Fin 6 → Bool) :
    (∃ α : Fin 4 → Bool, o2Wedge11 w α = ω) ↔ o2Wedge12 w ω = fun _ => false := by
  constructor
  · rintro ⟨α, rfl⟩
    funext m
    fin_cases m
    · exact bool_wedge_cube_zero (w 1) (w 2) (w 3) (α 1) (α 2) (α 3)
    · exact bool_wedge_cube_zero (w 0) (w 2) (w 3) (α 0) (α 2) (α 3)
    · exact bool_wedge_cube_zero (w 0) (w 1) (w 3) (α 0) (α 1) (α 3)
    · exact bool_wedge_cube_zero (w 0) (w 1) (w 2) (α 0) (α 1) (α 2)
  · intro hclosed
    have hex : ∃ k : Fin 4, w k = true := by
      by_contra h
      push_neg at h
      apply hw
      funext k
      cases hwk : w k with
      | false => rfl
      | true => exact absurd hwk (h k)
    rcases hex with ⟨k, hwk⟩
    exact ⟨o2Contract k ω, o2Contract_right_inv hwk hclosed⟩

private def o2Drop (k : Fin 4) (a : Fin 4 → Bool) : Fin 3 → Bool :=
  match k with
  | ⟨0, _⟩ => ![a 1, a 2, a 3]
  | ⟨1, _⟩ => ![a 0, a 2, a 3]
  | ⟨2, _⟩ => ![a 0, a 1, a 3]
  | ⟨3, _⟩ => ![a 0, a 1, a 2]

private def o2InsertFalse (k : Fin 4) (b : Fin 3 → Bool) : Fin 4 → Bool :=
  match k with
  | ⟨0, _⟩ => ![false, b 0, b 1, b 2]
  | ⟨1, _⟩ => ![b 0, false, b 1, b 2]
  | ⟨2, _⟩ => ![b 0, b 1, false, b 2]
  | ⟨3, _⟩ => ![b 0, b 1, b 2, false]

private lemma o2InsertFalse_self (k : Fin 4) (b : Fin 3 → Bool) :
    o2InsertFalse k b k = false := by
  fin_cases k <;> rfl

private lemma o2Drop_o2InsertFalse (k : Fin 4) (b : Fin 3 → Bool) :
    o2Drop k (o2InsertFalse k b) = b := by
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private lemma o2InsertFalse_o2Drop (k : Fin 4) (a : Fin 4 → Bool) (hak : a k = false) :
    o2InsertFalse k (o2Drop k a) = a := by
  funext i
  fin_cases k
  · have ha0 : a 0 = false := hak
    fin_cases i <;> simp [o2InsertFalse, o2Drop, ha0]
  · have ha1 : a 1 = false := hak
    fin_cases i <;> simp [o2InsertFalse, o2Drop, ha1]
  · have ha2 : a 2 = false := hak
    fin_cases i <;> simp [o2InsertFalse, o2Drop, ha2]
  · have ha3 : a 3 = false := hak
    fin_cases i <;> simp [o2InsertFalse, o2Drop, ha3]

/-- **Route A Wave 3, Theorem 3.2(ii) (Exact Cardinality `8` of Flat Twists & `56` Monopole Twists):**
For EVERY nonzero `w : Fin 4 → Bool`:
1. The flat-twist subspace `{w ∧ α : α ∈ 𝔽₂⁴}` has **exact cardinality `8`** (canceling the `1/8`
   prefactor in `Z^*_{O(2)}` identically!);
2. The non-flat monopole-carrying twists `{ω : Λ²(𝔽₂⁴) | w ∧ ω ≠ 0}` have **exact cardinality `56`**. -/
theorem o2_flat_twist_card_eight
    (w : Fin 4 → Bool) (hw : w ≠ fun _ => false) :
    (Finset.univ.image (o2Wedge11 w)).card = 8 ∧
    (Finset.univ.filter (fun ω : Fin 6 → Bool => o2Wedge12 w ω ≠ fun _ => false)).card = 56 := by
  have hex : ∃ k : Fin 4, w k = true := by
    by_contra h
    push_neg at h
    apply hw
    funext k
    cases hwk : w k with
    | false => rfl
    | true => exact absurd hwk (h k)
  rcases hex with ⟨k, hwk⟩
  set S₀ : Finset (Fin 4 → Bool) := Finset.univ.filter (fun a => a k = false)
  have himg_eq : Finset.univ.image (o2Wedge11 w) = S₀.image (o2Wedge11 w) := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S₀, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      have hclosed := (o2_koszul_exactness w hw (o2Wedge11 w a)).mp ⟨a, rfl⟩
      exact ⟨o2Contract k (o2Wedge11 w a), o2Contract_self_false k _,
        o2Contract_right_inv hwk hclosed⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
  have hinj : Set.InjOn (o2Wedge11 w) (S₀ : Set (Fin 4 → Bool)) := by
    intro a ha b hb hab
    have hak : a k = false := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hbk : b k = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have h1 := o2Contract_left_inv hwk a hak
    have h2 := o2Contract_left_inv hwk b hbk
    rw [← h1, ← h2, hab]
  have hS0_card : S₀.card = 8 := by
    have hbij : S₀.card = (Finset.univ : Finset (Fin 3 → Bool)).card := by
      refine Finset.card_bij (fun a _ => o2Drop k a) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        have hak : a k = false := (Finset.mem_filter.mp ha).2
        have hbk : b k = false := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        rw [← o2InsertFalse_o2Drop k a hak, ← o2InsertFalse_o2Drop k b hbk, hab]
      · intro b _
        exact ⟨o2InsertFalse k b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, o2InsertFalse_self k b⟩,
          o2Drop_o2InsertFalse k b⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hcard8 : (Finset.univ.image (o2Wedge11 w)).card = 8 := by
    rw [himg_eq, Finset.card_image_of_injOn hinj, hS0_card]
  have hflat_eq : Finset.univ.filter (fun ω : Fin 6 → Bool => o2Wedge12 w ω = fun _ => false) =
      Finset.univ.image (o2Wedge11 w) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact (o2_koszul_exactness w hw ω).symm
  have htot : (Finset.univ.filter (fun ω : Fin 6 → Bool => o2Wedge12 w ω = fun _ => false)).card +
      (Finset.univ.filter (fun ω : Fin 6 → Bool => o2Wedge12 w ω ≠ fun _ => false)).card = 64 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6 → Bool))) (p := fun ω => o2Wedge12 w ω = fun _ => false)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
    simpa [ne_eq] using hsplit
  rw [hflat_eq, hcard8] at htot
  exact ⟨hcard8, by omega⟩

/-! ============================================================================
    PART III: ROUTE C WAVE 3 (`route_c_crossover/WAVE3_ATTACK.md` W3-2C & W3-2B)
    ============================================================================ -/

/-! ### Section 3.1: Finite Law of Total Variance, Covariance CS, & Two-Scale Poincaré -/

/-- **Finite Law of Total Variance (Used in Theorem W3-2C):**
For a finite joint probability law `w : α → β → ℝ` on `sx × sy` with marginals
`py y := ∑ x ∈ sx, w x y`, conditional means `gbar y := (∑ x ∈ sx, w x y * g x y) / py y`
(with `py y > 0` for `y ∈ sy`), and total mean `μ := ∑ y ∈ sy, ∑ x ∈ sx, w x y * g x y`:
`∑ y ∈ sy, ∑ x ∈ sx, w x y * (g x y - μ) ^ 2 =
  (∑ y ∈ sy, ∑ x ∈ sx, w x y * (g x y - gbar y) ^ 2) +
  (∑ y ∈ sy, py y * (gbar y - μ) ^ 2)`. -/
theorem finite_law_total_variance
    {α β : Type*} (sx : Finset α) (sy : Finset β) (w g : α → β → ℝ)
    (hpy_ne : ∀ y ∈ sy, ∑ x ∈ sx, w x y ≠ 0) :
    let py : β → ℝ := fun y => ∑ x ∈ sx, w x y
    let gbar : β → ℝ := fun y => (∑ x ∈ sx, w x y * g x y) / py y
    let μ : ℝ := ∑ y ∈ sy, ∑ x ∈ sx, w x y * g x y
    ∑ y ∈ sy, ∑ x ∈ sx, w x y * (g x y - μ) ^ 2 =
      (∑ y ∈ sy, ∑ x ∈ sx, w x y * (g x y - gbar y) ^ 2) +
      (∑ y ∈ sy, py y * (gbar y - μ) ^ 2) := by
  intro py gbar μ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have hpy_nz : py y ≠ 0 := hpy_ne y hy
  have hcross : ∑ x ∈ sx, w x y * (g x y - gbar y) = 0 := by
    have h1 : ∀ x ∈ sx, w x y * (g x y - gbar y) = w x y * g x y - gbar y * w x y :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ x ∈ sx, w x y * g x y) - ((∑ x ∈ sx, w x y * g x y) / py y) * py y = 0
    rw [div_mul_cancel₀ _ hpy_nz, sub_self]
  have hsplit : ∀ x ∈ sx, w x y * (g x y - μ) ^ 2 =
      w x y * (g x y - gbar y) ^ 2 +
      2 * (gbar y - μ) * (w x y * (g x y - gbar y)) +
      (gbar y - μ) ^ 2 * w x y := fun x _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  change (∑ x ∈ sx, w x y * (g x y - gbar y) ^ 2) + (gbar y - μ) ^ 2 * py y =
    (∑ x ∈ sx, w x y * (g x y - gbar y) ^ 2) + py y * (gbar y - μ) ^ 2
  ring

/-- **Finite Cauchy–Schwarz Covariance Inequality (Used in Theorem W3-2C Mixing Step):**
For any finite nonnegative weights `w : α → ℝ` on `s : Finset α` and reals `g, h : α → ℝ`,
`μg, μh : ℝ`:
`(∑ x ∈ s, w x * (g x - μg) * (h x - μh)) ^ 2 ≤
  (∑ x ∈ s, w x * (g x - μg) ^ 2) * (∑ x ∈ s, w x * (h x - μh) ^ 2)`. -/
theorem finite_cov_sq_le_var_mul_var
    {α : Type*} (s : Finset α) (w g h : α → ℝ) (μg μh : ℝ)
    (hw_nn : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * (g x - μg) * (h x - μh)) ^ 2 ≤
      (∑ x ∈ s, w x * (g x - μg) ^ 2) * (∑ x ∈ s, w x * (h x - μh) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun x => Real.sqrt (w x) * (g x - μg))
    (fun x => Real.sqrt (w x) * (h x - μh))
  have hlhs : ∑ x ∈ s, (Real.sqrt (w x) * (g x - μg)) * (Real.sqrt (w x) * (h x - μh)) =
      ∑ x ∈ s, w x * (g x - μg) * (h x - μh) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hsq := Real.mul_self_sqrt (hw_nn x hx)
    calc (Real.sqrt (w x) * (g x - μg)) * (Real.sqrt (w x) * (h x - μh))
        = (Real.sqrt (w x) * Real.sqrt (w x)) * (g x - μg) * (h x - μh) := by ring
      _ = w x * (g x - μg) * (h x - μh) := by rw [hsq]
  have hr1 : ∑ x ∈ s, (Real.sqrt (w x) * (g x - μg)) ^ 2 =
      ∑ x ∈ s, w x * (g x - μg) ^ 2 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [mul_pow, Real.sq_sqrt (hw_nn x hx)]
  have hr2 : ∑ x ∈ s, (Real.sqrt (w x) * (h x - μh)) ^ 2 =
      ∑ x ∈ s, w x * (h x - μh) ^ 2 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [mul_pow, Real.sq_sqrt (hw_nn x hx)]
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

/-- **Route C Wave 3, Theorem W3-2C (Abstract Two-Scale Block-Decomposition Poincaré Inequality):**
Given:
- Law of total variance `Var_g = E_Var_cond + Var_gbar`,
- UV fiber Poincaré `E_Var_cond ≤ lam_UV * E_grad_z`,
- IR coarse Poincaré `Var_gbar ≤ lam_IR * E_grad_gbar`,
- Mixing commutator bound `E_grad_gbar ≤ 2 * E_grad_y + 2 * kappa_mix_sq * E_Var_cond`,
with all parameters nonnegative, we prove all three forms in `WAVE3_ATTACK.md` Eq. (2.7):
1. Sharp anisotropic form:
   `Var_g ≤ lam_UV * (1 + 2 * lam_IR * kappa_mix_sq) * E_grad_z + 2 * lam_IR * E_grad_y`;
2. Tight max form:
   `Var_g ≤ max (2 * lam_IR) (lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq) * (E_grad_z + E_grad_y)`;
3. Unified Eq. (2.7) form:
   `Var_g ≤ (lam_UV + 2 * lam_IR * (1 + lam_UV * kappa_mix_sq)) * (E_grad_z + E_grad_y)`. -/
theorem routeC_thmW3_2C_two_scale_poincare
    {Var_g E_Var_cond Var_gbar E_grad_z E_grad_y E_grad_gbar
      lam_UV lam_IR kappa_mix_sq : ℝ}
    (hGz_nn : 0 ≤ E_grad_z) (hGy_nn : 0 ≤ E_grad_y)
    (hUV_nn : 0 ≤ lam_UV) (hIR_nn : 0 ≤ lam_IR) (hk_nn : 0 ≤ kappa_mix_sq)
    (htot : Var_g = E_Var_cond + Var_gbar)
    (hUV : E_Var_cond ≤ lam_UV * E_grad_z)
    (hIR : Var_gbar ≤ lam_IR * E_grad_gbar)
    (hmix : E_grad_gbar ≤ 2 * E_grad_y + 2 * kappa_mix_sq * E_Var_cond) :
    (Var_g ≤ lam_UV * (1 + 2 * lam_IR * kappa_mix_sq) * E_grad_z + 2 * lam_IR * E_grad_y) ∧
    (Var_g ≤ max (2 * lam_IR) (lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq) *
      (E_grad_z + E_grad_y)) ∧
    (Var_g ≤ (lam_UV + 2 * lam_IR * (1 + lam_UV * kappa_mix_sq)) *
      (E_grad_z + E_grad_y)) := by
  have h1 : Var_g ≤ lam_UV * (1 + 2 * lam_IR * kappa_mix_sq) * E_grad_z + 2 * lam_IR * E_grad_y := by
    have hstep1 : Var_gbar ≤ 2 * lam_IR * E_grad_y + 2 * lam_IR * kappa_mix_sq * E_Var_cond := by
      have hmul := mul_le_mul_of_nonneg_left hmix hIR_nn
      linarith only [hIR, hmul]
    have hstep2 : (1 + 2 * lam_IR * kappa_mix_sq) * E_Var_cond ≤
        (1 + 2 * lam_IR * kappa_mix_sq) * (lam_UV * E_grad_z) := by
      have hcoef : 0 ≤ 1 + 2 * lam_IR * kappa_mix_sq := by nlinarith only [hIR_nn, hk_nn]
      exact mul_le_mul_of_nonneg_left hUV hcoef
    nlinarith only [htot, hstep1, hstep2]
  have h2 : Var_g ≤ max (2 * lam_IR) (lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq) *
      (E_grad_z + E_grad_y) := by
    set M := max (2 * lam_IR) (lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq)
    have hM1 : 2 * lam_IR ≤ M := le_max_left _ _
    have hM2 : lam_UV * (1 + 2 * lam_IR * kappa_mix_sq) ≤ M := by
      have heq : lam_UV * (1 + 2 * lam_IR * kappa_mix_sq) =
          lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq := by ring
      rw [heq]
      exact le_max_right _ _
    have hz := mul_le_mul_of_nonneg_right hM2 hGz_nn
    have hy := mul_le_mul_of_nonneg_right hM1 hGy_nn
    linarith only [h1, hz, hy]
  have h3 : Var_g ≤ (lam_UV + 2 * lam_IR * (1 + lam_UV * kappa_mix_sq)) *
      (E_grad_z + E_grad_y) := by
    have hM_le : max (2 * lam_IR) (lam_UV + 2 * lam_IR * lam_UV * kappa_mix_sq) ≤
        lam_UV + 2 * lam_IR * (1 + lam_UV * kappa_mix_sq) := by
      apply max_le
      · have hprod_nn : 0 ≤ 2 * lam_IR * (lam_UV * kappa_mix_sq) := by positivity
        linarith only [hUV_nn, hprod_nn]
      · nlinarith only [hIR_nn]
    have hsum_nn : 0 ≤ E_grad_z + E_grad_y := add_nonneg hGz_nn hGy_nn
    exact le_trans h2 (mul_le_mul_of_nonneg_right hM_le hsum_nn)
  exact ⟨h1, h2, h3⟩

/-! ### Section 3.2: Theorem W3-2B — Log-Upgraded Kent–Bessel Core & KT-4 Bare-UV No-Go -/

/-- **Route C Wave 3, Theorem W3-2B (Log-Upgraded Kent–Bessel / Ambient Poincaré Transfer Core):**
If `0 < q₁`, `0 < a`, `0 ≤ I_wt ≤ I_KB`, and `q₁ ^ 2 * I_KB ≤ 1 - q₁ ^ 2`, then
`(1 / (2 * a)) * log (1 + I_wt) ≤ (1 / (2 * a)) * log (1 + I_KB) ≤ -(1 / a) * log q₁`. -/
theorem routeC_thmW3_2B_log_upgraded_kb
    {a q₁ I_wt I_KB : ℝ}
    (ha : 0 < a) (hq₁ : 0 < q₁) (hwt_nn : 0 ≤ I_wt) (hwt_le : I_wt ≤ I_KB)
    (hKB : q₁ ^ 2 * I_KB ≤ 1 - q₁ ^ 2) :
    ((1 / (2 * a)) * Real.log (1 + I_wt) ≤ (1 / (2 * a)) * Real.log (1 + I_KB)) ∧
    ((1 / (2 * a)) * Real.log (1 + I_KB) ≤ -(1 / a) * Real.log q₁) := by
  have h1pwt_pos : 0 < 1 + I_wt := by linarith only [hwt_nn]
  have h1pKB_pos : 0 < 1 + I_KB := by linarith only [hwt_nn, hwt_le]
  have hcoef_nn : 0 ≤ 1 / (2 * a) := by positivity
  have hpart1 : (1 / (2 * a)) * Real.log (1 + I_wt) ≤ (1 / (2 * a)) * Real.log (1 + I_KB) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log h1pwt_pos (by linarith only [hwt_le])) hcoef_nn
  have hpart2 : (1 / (2 * a)) * Real.log (1 + I_KB) ≤ -(1 / a) * Real.log q₁ := by
    have hprod : q₁ ^ 2 * (1 + I_KB) ≤ 1 := by linarith only [hKB]
    have hinv : 1 + I_KB ≤ (q₁ ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sq_pos_of_pos hq₁)]
      linarith only [hprod]
    have hlog := Real.log_le_log h1pKB_pos hinv
    rw [Real.log_inv, Real.log_pow] at hlog
    push_cast at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hcoef_nn
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hrhs : (1 / (2 * a)) * -(2 * Real.log q₁) = -(1 / a) * Real.log q₁ := by
      field_simp [ha_ne]
    linarith only [hmul, hrhs]
  exact ⟨hpart1, hpart2⟩

/-- **Route C Wave 3, Theorem W3-2B(3) (KT-4 Bare-UV Bakry–Émery No-Go):**
If `(1 / (2 * a)) * log (1 + K_int / b) ≤ m_phys` with `a > 0`, `b > 0`, `K_int ≥ 0`,
then `K_int ≤ b * (exp (2 * m_phys * a) - 1)`. -/
theorem routeC_thmW3_2B_bare_uv_nogo
    {a b K_int m_phys : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K_int)
    (hgap : (1 / (2 * a)) * Real.log (1 + K_int / b) ≤ m_phys) :
    K_int ≤ b * (Real.exp (2 * m_phys * a) - 1) := by
  have h2a_pos : 0 < 2 * a := by linarith only [ha]
  have hlog_le : Real.log (1 + K_int / b) ≤ 2 * m_phys * a := by
    have h1 := mul_le_mul_of_nonneg_left hgap (le_of_lt h2a_pos)
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hlhs : 2 * a * ((1 / (2 * a)) * Real.log (1 + K_int / b)) = Real.log (1 + K_int / b) := by
      field_simp [ha_ne]
    linarith only [h1, hlhs]
  have hexp_le : 1 + K_int / b ≤ Real.exp (2 * m_phys * a) := by
    have hpos : 0 < 1 + K_int / b := by positivity
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_le
  have hdiv : K_int / b ≤ Real.exp (2 * m_phys * a) - 1 := by linarith only [hexp_le]
  have hmul := (div_le_iff₀ hb).mp hdiv
  linarith only [hmul]

/-! ============================================================================
    PART IV: ROUTE D WAVE 4 (`route_d_rg_bridge/WAVE4_EFFECTIVE_B0.md`)
    Riccati ODE Barriers (`b ≥ 20`), Cumulant Cancellation, Cantelli & Margin
    ============================================================================ -/

/-! ### Section 4.1: Lemma 2 — Exact 4-Line Riccati ODE Polynomial Barriers & `b ≥ 20` Cumulants -/

/-- The Riccati barrier ansatz `g_c(b) := 1 - 1/(2b) - 1/(8b^2) - c/b^3`. -/
def gRic (c b : ℝ) : ℝ :=
  1 - 1 / (2 * b) - 1 / (8 * b ^ 2) - c / b ^ 3

/-- Exact derivative `g_c'(b) = 1/(2b^2) + 1/(4b^3) + 3c/b^4`. -/
def gRicDeriv (c b : ℝ) : ℝ :=
  1 / (2 * b ^ 2) + 1 / (4 * b ^ 3) + 3 * c / b ^ 4

/-- **Route D Wave 4, Lemma 2 (Exact Riccati Derivative & Defect Polynomial Identity):**
For all `c : ℝ` and `b ≠ 0`:
1. `HasDerivAt (gRic c) (gRicDeriv c b) b`;
2. `D(g_c)(b) := g_c'(b) - (1 - g_c(b) / b - g_c(b) ^ 2) =
    (1 / 4 - 2 * c) / b ^ 3 + (3 * c + 1 / 64) / b ^ 4 + c / (4 * b ^ 5) + c ^ 2 / b ^ 6`. -/
theorem riccati_defect_identity (c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (gRic c) (gRicDeriv c b) b ∧
    (gRicDeriv c b - (1 - gRic c b / b - (gRic c b) ^ 2) =
      (1 / 4 - 2 * c) / b ^ 3 + (3 * c + 1 / 64) / b ^ 4 + c / (4 * b ^ 5) + c ^ 2 / b ^ 6) := by
  constructor
  · unfold gRic gRicDeriv
    have h1 : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-1 / (2 * b ^ 2)) b := by
      have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 b := by
        simpa using (hasDerivAt_id b).const_mul (2 : ℝ)
      have hdiv := (hasDerivAt_const b (1 : ℝ)).div hd (mul_ne_zero (by norm_num) hb)
      convert hdiv using 1
      field_simp [hb]; ring
    have h2 : HasDerivAt (fun x : ℝ => 1 / (8 * x ^ 2)) (-1 / (4 * b ^ 3)) b := by
      have hd : HasDerivAt (fun x : ℝ => 8 * x ^ 2) (16 * b) b := by
        have hp := (hasDerivAt_pow 2 b).const_mul (8 : ℝ)
        convert hp using 1; ring
      have hdiv := (hasDerivAt_const b (1 : ℝ)).div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
      convert hdiv using 1
      field_simp [hb]; ring
    have h3 : HasDerivAt (fun x : ℝ => c / x ^ 3) (-3 * c / b ^ 4) b := by
      have hd : HasDerivAt (fun x : ℝ => x ^ 3) (3 * b ^ 2) b := by
        simpa using hasDerivAt_pow 3 b
      have hdiv := (hasDerivAt_const b c).div hd (pow_ne_zero 3 hb)
      convert hdiv using 1
      field_simp [hb]; ring
    have htot := (((hasDerivAt_const b (1 : ℝ)).sub h1).sub h2).sub h3
    convert htot using 1
    ring
  · unfold gRic gRicDeriv
    field_simp [hb]
    ring

/-- **Route D Wave 4, Lemma 2 (Strict Riccati Upper Barrier at `c = 1/8` for ALL `b > 0`):**
`D(g_{1/8})(b) = 25/(64 b^4) + 1/(32 b^5) + 1/(64 b^6) > 0`, i.e.,
`g_{1/8}'(b) > 1 - g_{1/8}(b)/b - g_{1/8}(b)^2` for ALL `b > 0`
(strict ODE supersolution / upper barrier preventing `r₁(b)` from crossing above `g_{1/8}(b)`). -/
theorem riccati_upper_barrier_c_eighth {b : ℝ} (hb : 0 < b) :
    (gRicDeriv (1 / 8) b - (1 - gRic (1 / 8) b / b - (gRic (1 / 8) b) ^ 2) =
      25 / (64 * b ^ 4) + 1 / (32 * b ^ 5) + 1 / (64 * b ^ 6)) ∧
    (1 - gRic (1 / 8) b / b - (gRic (1 / 8) b) ^ 2 < gRicDeriv (1 / 8) b) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hid := (riccati_defect_identity (1 / 8) hb_ne).2
  have heq : gRicDeriv (1 / 8) b - (1 - gRic (1 / 8) b / b - (gRic (1 / 8) b) ^ 2) =
      25 / (64 * b ^ 4) + 1 / (32 * b ^ 5) + 1 / (64 * b ^ 6) := by
    rw [hid]
    field_simp [hb_ne]
    ring
  have hpos : 0 < 25 / (64 * b ^ 4) + 1 / (32 * b ^ 5) + 1 / (64 * b ^ 6) := by positivity
  exact ⟨heq, by linarith only [heq, hpos]⟩

/-- **Route D Wave 4, Lemma 2 (Strict Riccati Lower Barrier at `c = 1/4` for ALL `b ≥ 4`):**
`D(g_{1/4})(b) = -1/(4 b^3) + 49/(64 b^4) + 1/(16 b^5) + 1/(16 b^6) < 0` for ALL `b ≥ 4`
(in particular ALL `b ≥ 20`), with explicit margin `≤ -(1/20) / b^3` for `b ≥ 4` and
`≤ -(21/100) / b^3` for `b ≥ 20` (strict ODE subsolution / lower barrier preventing `r₁(b)`
from crossing below `g_{1/4}(b)`). -/
theorem riccati_lower_barrier_c_quarter {b : ℝ} (hb : 4 ≤ b) :
    (gRicDeriv (1 / 4) b - (1 - gRic (1 / 4) b / b - (gRic (1 / 4) b) ^ 2) =
      -1 / (4 * b ^ 3) + 49 / (64 * b ^ 4) + 1 / (16 * b ^ 5) + 1 / (16 * b ^ 6)) ∧
    (gRicDeriv (1 / 4) b - (1 - gRic (1 / 4) b / b - (gRic (1 / 4) b) ^ 2) ≤ -(1 / 20) / b ^ 3) ∧
    (gRicDeriv (1 / 4) b < 1 - gRic (1 / 4) b / b - (gRic (1 / 4) b) ^ 2) := by
  have hb_pos : 0 < b := by linarith only [hb]
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hid := (riccati_defect_identity (1 / 4) hb_ne).2
  have heq : gRicDeriv (1 / 4) b - (1 - gRic (1 / 4) b / b - (gRic (1 / 4) b) ^ 2) =
      -1 / (4 * b ^ 3) + 49 / (64 * b ^ 4) + 1 / (16 * b ^ 5) + 1 / (16 * b ^ 6) := by
    rw [hid]
    field_simp [hb_ne]
    ring
  have hmargin : -1 / (4 * b ^ 3) + 49 / (64 * b ^ 4) + 1 / (16 * b ^ 5) + 1 / (16 * b ^ 6) ≤
      -(1 / 20) / b ^ 3 := by
    have hpoly : -1 / (4 * b ^ 3) + 49 / (64 * b ^ 4) + 1 / (16 * b ^ 5) + 1 / (16 * b ^ 6) -
        (-(1 / 20) / b ^ 3) =
        (-64 * b ^ 3 + 245 * b ^ 2 + 20 * b + 20) / (320 * b ^ 6) := by
      field_simp [hb_ne]; ring
    have hnum_neg : -64 * b ^ 3 + 245 * b ^ 2 + 20 * b + 20 ≤ 0 := by
      have h1 : -64 * b ^ 3 + 245 * b ^ 2 + 20 * b + 20 =
          -64 * (b - 4) ^ 3 - 523 * (b - 4) ^ 2 - 1092 * (b - 4) - 76 := by ring
      have hbm4 : 0 ≤ b - 4 := by linarith only [hb]
      have h2 : 0 ≤ 64 * (b - 4) ^ 3 + 523 * (b - 4) ^ 2 + 1092 * (b - 4) + 76 := by positivity
      linarith only [h1, h2]
    have hdiv_le : (-64 * b ^ 3 + 245 * b ^ 2 + 20 * b + 20) / (320 * b ^ 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_neg (by positivity)
    linarith only [hpoly, hdiv_le]
  have hneg_rhs : -(1 / 20 : ℝ) / b ^ 3 < 0 := by
    refine div_neg_of_neg_of_pos (by norm_num) (pow_pos hb_pos 3)
  exact ⟨heq, by linarith only [heq, hmargin], by linarith only [heq, hmargin, hneg_rhs]⟩

/-- Elementary order-4 Taylor sandwich for `-log (1 - x)` on `x ∈ [0, 1)`:
`x + x^2/2 + x^3/3 ≤ -log (1 - x) ≤ x + x^2/2 + x^3/3 + x^4 / (4 * (1 - x))`. -/
private lemma neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x)) ∧
    (-Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (4 * (1 - x))) := by
  constructor
  · -- f(t) = -log(1 - t) - (t + t^2/2 + t^3/3) has f'(t) = t^3 / (1 - t) ≥ 0
    set f : ℝ → ℝ := fun t => -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3)
    have hf0 : f 0 = 0 := by simp [f]
    have hf_mon : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · intro t ht
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
        have h1 : ContinuousAt (fun s => -Real.log (1 - s)) t :=
          ((continuousAt_const.sub continuousAt_id).log
            (ne_of_gt (by simp only [id_eq]; linarith only [ht1]))).neg
        have h2 : ContinuousAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) t := by fun_prop
        exact (h1.sub h2).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hx1
        have hd1 : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - t)) t := by
          have hs : HasDerivAt (fun s => 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          convert (hs.log (ne_of_gt (by linarith only [ht1]))).neg using 1
          ring
        have hd2 : HasDerivAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
          have h1 := hasDerivAt_id t
          have h2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
          have h3 : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
            convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
          exact (h1.add h2).add h3
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hx1
        have h1mt : 0 < 1 - t := by linarith only [ht1]
        have hd1 : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - t)) t := by
          have hs : HasDerivAt (fun s => 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          convert (hs.log (ne_of_gt h1mt)).neg using 1; ring
        have hd2 : HasDerivAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
          have h1 := hasDerivAt_id t
          have h2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
          have h3 : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
            convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
          exact (h1.add h2).add h3
        have hdf : HasDerivAt f (1 / (1 - t) - (1 + t + t ^ 2)) t := hd1.sub hd2
        rw [hdf.deriv]
        have heq : 1 / (1 - t) - (1 + t + t ^ 2) = t ^ 3 / (1 - t) := by
          have hne : 1 - t ≠ 0 := ne_of_gt h1mt
          field_simp [hne]; ring
        rw [heq]
        have ht0 : 0 ≤ t := le_of_lt ht.1
        positivity
    have hle := hf_mon (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    rw [hf0] at hle
    change 0 ≤ -Real.log (1 - x) - (x + x ^ 2 / 2 + x ^ 3 / 3) at hle
    linarith only [hle]
  · -- h(t) = (t + t^2/2 + t^3/3 + t^4/(4*(1-t))) + log(1 - t) has h'(t) = t^4 / (4*(1-t)^2) ≥ 0
    set h : ℝ → ℝ := fun t => (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / (4 * (1 - t))) + Real.log (1 - t)
    have hh0 : h 0 = 0 := by simp [h]
    have hh_mon : MonotoneOn h (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · intro t ht
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
        have h1mt_ne : 1 - t ≠ 0 := ne_of_gt (by linarith only [ht1])
        have h1 : ContinuousAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) t := by fun_prop
        have h2 : ContinuousAt (fun s => s ^ 4 / (4 * (1 - s))) t :=
          (continuousAt_id.pow 4).div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
            (mul_ne_zero (by norm_num) h1mt_ne)
        have h3 : ContinuousAt (fun s => Real.log (1 - s)) t :=
          (continuousAt_const.sub continuousAt_id).log h1mt_ne
        exact ((h1.add h2).add h3).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hx1
        have h1mt : 0 < 1 - t := by linarith only [ht1]
        have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
        have hd1 : HasDerivAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
          have ha := hasDerivAt_id t
          have hb : HasDerivAt (fun s => s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
          have hc : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
            convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
          exact (ha.add hb).add hc
        have hd2 : HasDerivAt (fun s => s ^ 4 / (4 * (1 - s)))
            ((4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * (-4)) / (4 * (1 - t)) ^ 2) t := by
          have hp : HasDerivAt (fun s => s ^ 4) (4 * t ^ 3) t := by
            simpa using hasDerivAt_pow 4 t
          have hq : HasDerivAt (fun s => 4 * (1 - s)) (-4) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (4 : ℝ)
          exact hp.div hq (mul_ne_zero (by norm_num) h1mt_ne)
        have hd3 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
          have hs : HasDerivAt (fun s => 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          exact hs.log h1mt_ne
        exact ((hd1.add hd2).add hd3).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hx1
        have h1mt : 0 < 1 - t := by linarith only [ht1]
        have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
        have hd1 : HasDerivAt (fun s => s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
          have ha := hasDerivAt_id t
          have hb : HasDerivAt (fun s => s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
          have hc : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
            convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
          exact (ha.add hb).add hc
        have hd2 : HasDerivAt (fun s => s ^ 4 / (4 * (1 - s)))
            ((4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * (-4)) / (4 * (1 - t)) ^ 2) t := by
          have hp : HasDerivAt (fun s => s ^ 4) (4 * t ^ 3) t := by
            simpa using hasDerivAt_pow 4 t
          have hq : HasDerivAt (fun s => 4 * (1 - s)) (-4) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (4 : ℝ)
          exact hp.div hq (mul_ne_zero (by norm_num) h1mt_ne)
        have hd3 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
          have hs : HasDerivAt (fun s => 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          exact hs.log h1mt_ne
        have hdh : HasDerivAt h
            (1 + t + t ^ 2 + (4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * -4) / (4 * (1 - t)) ^ 2 +
              -1 / (1 - t)) t := (hd1.add hd2).add hd3
        rw [hdh.deriv]
        have heq : 1 + t + t ^ 2 +
            (4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * -4) / (4 * (1 - t)) ^ 2 + -1 / (1 - t) =
            t ^ 4 / (4 * (1 - t) ^ 2) := by
          field_simp [h1mt_ne]; ring
        rw [heq]
        positivity
    have hle := hh_mon (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    rw [hh0] at hle
    change 0 ≤ (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (4 * (1 - x))) + Real.log (1 - x) at hle
    linarith only [hle]

/-- **Route D Wave 4, Lemma 2 (Certified `b ≥ 20` Riccati Log-Ratio Cumulant Bounds):**
For ALL `b ≥ 20`, setting `r1_lo := gRic (1/4) b`, `r1_hi := gRic (1/8) b`, and
`r2_hi := r1_lo⁻¹ - 2 / b`:
1. `0 < r1_lo < r1_hi < 1` and `0 < r2_hi < 1`;
2. `2 * log (1 / r1_lo) ≤ (1026818 / 1000000) / b`;
3. Exact cancellation of both `b⁻¹` and `b⁻²` terms certifies the variance bound
   `8 * log (1 / r1_lo) - (8 / 3) * log (1 / r2_hi) ≤ (3024680 / 1000000) / b ^ 3`. -/
theorem riccati_b20_cumulant_bounds {b : ℝ} (hb : 20 ≤ b) :
    let r1_lo := gRic (1 / 4) b
    let r1_hi := gRic (1 / 8) b
    let r2_hi := r1_lo⁻¹ - 2 / b
    (0 < r1_lo ∧ r1_lo < r1_hi ∧ r1_hi < 1) ∧
    (0 < r2_hi ∧ r2_hi < 1) ∧
    (2 * Real.log (1 / r1_lo) ≤ (1026818 / 1000000 : ℝ) / b) ∧
    (8 * Real.log (1 / r1_lo) - (8 / 3) * Real.log (1 / r2_hi) ≤
      (3024680 / 1000000 : ℝ) / b ^ 3) := by
  intro r1_lo r1_hi r2_hi
  have hb_pos : 0 < b := by linarith only [hb]
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  set u : ℝ := 1 / b
  have hu_pos : 0 < u := div_pos one_pos hb_pos
  have hu_le : u ≤ 1 / 20 := by
    change 1 / b ≤ 1 / 20
    rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 20)]
    linarith only [hb]
  -- Powers of u bounded by (1/20)^k
  have hu2_le : u ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith only [hu_pos, hu_le]
  have hu3_le : u ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := by nlinarith only [hu_pos, hu_le, hu2_le]
  have hu4_le : u ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := by nlinarith only [hu_pos, hu_le, hu3_le]
  have hu5_le : u ^ 5 ≤ (1 / 20 : ℝ) ^ 5 := by nlinarith only [hu_pos, hu_le, hu4_le]
  have hu6_le : u ^ 6 ≤ (1 / 20 : ℝ) ^ 6 := by nlinarith only [hu_pos, hu_le, hu5_le]
  have hu7_le : u ^ 7 ≤ (1 / 20 : ℝ) ^ 7 := by nlinarith only [hu_pos, hu_le, hu6_le]
  have hu8_le : u ^ 8 ≤ (1 / 20 : ℝ) ^ 8 := by nlinarith only [hu_pos, hu_le, hu7_le]
  have hu9_le : u ^ 9 ≤ (1 / 20 : ℝ) ^ 9 := by nlinarith only [hu_pos, hu_le, hu8_le]
  set x1 : ℝ := u / 2 + u ^ 2 / 8 + u ^ 3 / 4
  have hr1_lo_eq : r1_lo = 1 - x1 := by
    change 1 - 1 / (2 * b) - 1 / (8 * b ^ 2) - (1 / 4) / b ^ 3 =
      1 - ((1 / b) / 2 + (1 / b) ^ 2 / 8 + (1 / b) ^ 3 / 4)
    field_simp [hb_ne]; ring
  have hr1_hi_eq : r1_hi = 1 - (u / 2 + u ^ 2 / 8 + u ^ 3 / 8) := by
    change 1 - 1 / (2 * b) - 1 / (8 * b ^ 2) - (1 / 8) / b ^ 3 =
      1 - ((1 / b) / 2 + (1 / b) ^ 2 / 8 + (1 / b) ^ 3 / 8)
    field_simp [hb_ne]; ring
  have hx1_pos : 0 < x1 := by positivity
  have hx1_le : x1 ≤ 3 / 103 := by
    have hx1_def : x1 = u / 2 + u ^ 2 / 8 + u ^ 3 / 4 := rfl
    linarith only [hx1_def, hu_le, hu2_le, hu3_le]
  have hx1_lt1 : x1 < 1 := by linarith only [hx1_le]
  have hr1_lo_pos : 0 < r1_lo := by rw [hr1_lo_eq]; linarith only [hx1_lt1]
  have hr1_lt : r1_lo < r1_hi := by
    rw [hr1_lo_eq, hr1_hi_eq]
    have hx1_def : x1 = u / 2 + u ^ 2 / 8 + u ^ 3 / 4 := rfl
    have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
    linarith only [hx1_def, hu3_pos]
  have hr1_hi_lt1 : r1_hi < 1 := by
    rw [hr1_hi_eq]
    have hpos : 0 < u / 2 + u ^ 2 / 8 + u ^ 3 / 8 := by positivity
    linarith only [hpos]
  -- Define x2 := 1 - r2_hi = 2*u - x1 / (1 - x1)
  set x2 : ℝ := 1 - r2_hi
  have hx2_eq : x2 = 2 * u - x1 / (1 - x1) := by
    have h1mx1_ne : 1 - x1 ≠ 0 := ne_of_gt (by linarith only [hx1_lt1])
    change 1 - (r1_lo⁻¹ - 2 / b) = 2 * (1 / b) - x1 / (1 - x1)
    rw [hr1_lo_eq]
    field_simp [hb_ne, h1mx1_ne]
    ring
  -- Simple degree-4 polynomial lower bound x2_s ≤ x2
  set x2_s : ℝ := (3 / 2) * u - (3 / 8) * u ^ 2 - (1 / 2) * u ^ 3 - (1 / 2) * u ^ 4
  have hx2_s_le : x2_s ≤ x2 := by
    have h1mx1_pos : 0 < 1 - x1 := by linarith only [hx1_lt1]
    have hdiff : (x2 - x2_s) * (1 - x1) =
        u ^ 4 * (5 / 64 - (13 / 32) * u - (3 / 16) * u ^ 2 - (1 / 8) * u ^ 3) := by
      have h1mx1_ne : 1 - x1 ≠ 0 := ne_of_gt h1mx1_pos
      rw [hx2_eq]
      field_simp [h1mx1_ne]
      ring
    have hfac_pos : 0 ≤ 5 / 64 - (13 / 32) * u - (3 / 16) * u ^ 2 - (1 / 8) * u ^ 3 := by
      linarith only [hu_le, hu2_le, hu3_le]
    have hprod_nn : 0 ≤ (x2 - x2_s) * (1 - x1) := by
      rw [hdiff]; exact mul_nonneg (by positivity) hfac_pos
    have hsub_nn : 0 ≤ x2 - x2_s := nonneg_of_mul_nonneg_left hprod_nn h1mx1_pos
    linarith only [hsub_nn]
  have hx2_s_pos : 0 < x2_s := by
    have h1 : x2_s = u * (3 / 2 - (3 / 8) * u - (1 / 2) * u ^ 2 - (1 / 2) * u ^ 3) := by ring
    have h2 : 0 < 3 / 2 - (3 / 8) * u - (1 / 2) * u ^ 2 - (1 / 2) * u ^ 3 := by
      linarith only [hu_le, hu2_le, hu3_le]
    rw [h1]; exact mul_pos hu_pos h2
  have hx2_pos : 0 < x2 := lt_of_lt_of_le hx2_s_pos hx2_s_le
  have hx2_lt1 : x2 < 1 := by
    rw [hx2_eq]
    have hfrac_nn : 0 ≤ x1 / (1 - x1) := div_nonneg (le_of_lt hx1_pos) (by linarith only [hx1_lt1])
    linarith only [hu_le, hfrac_nn]
  have hr2_pos : 0 < r2_hi := by linarith only [hx2_lt1]
  have hr2_lt1 : r2_hi < 1 := by linarith only [hx2_pos]
  -- Apply Taylor bounds to log(1/r1_lo) = -log(1 - x1) and log(1/r2_hi) = -log(1 - x2)
  have hlog1_eq : Real.log (1 / r1_lo) = -Real.log (1 - x1) := by
    rw [hr1_lo_eq, one_div, Real.log_inv]
  have hlog2_eq : Real.log (1 / r2_hi) = -Real.log (1 - x2) := by
    have hr2_eq : r2_hi = 1 - x2 := by ring
    rw [hr2_eq, one_div, Real.log_inv]
  have hlog1_ub_raw := (neg_log_one_sub_bounds (le_of_lt hx1_pos) hx1_lt1).2
  have hinv_1mx1 : 1 / (1 - x1) ≤ 103 / 100 := by
    rw [div_le_iff₀ (by linarith only [hx1_lt1])]
    linarith only [hx1_le]
  have hlog1_ub : Real.log (1 / r1_lo) ≤
      x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4) := by
    rw [hlog1_eq]
    have h4 : x1 ^ 4 / (4 * (1 - x1)) ≤ (103 / 100) * (x1 ^ 4 / 4) := by
      have h1mx1_ne : 1 - x1 ≠ 0 := ne_of_gt (by linarith only [hx1_lt1])
      have heq : x1 ^ 4 / (4 * (1 - x1)) = (1 / (1 - x1)) * (x1 ^ 4 / 4) := by
        field_simp [h1mx1_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hinv_1mx1 (by positivity)
    linarith only [hlog1_ub_raw, h4]
  have hlog2_lb : x2_s + x2_s ^ 2 / 2 + x2_s ^ 3 / 3 ≤ Real.log (1 / r2_hi) := by
    rw [hlog2_eq]
    have hraw := (neg_log_one_sub_bounds (le_of_lt hx2_pos) hx2_lt1).1
    have hmon : x2_s + x2_s ^ 2 / 2 + x2_s ^ 3 / 3 ≤ x2 + x2 ^ 2 / 2 + x2 ^ 3 / 3 := by
      have hsq : x2_s ^ 2 ≤ x2 ^ 2 := by nlinarith only [hx2_s_pos, hx2_s_le]
      have hcb : x2_s ^ 3 ≤ x2 ^ 3 := by nlinarith only [hx2_s_pos, hx2_s_le, hsq]
      linarith only [hx2_s_le, hsq, hcb]
    linarith only [hmon, hraw]
  -- Bound 1: 2 * log(1 / r1_lo) ≤ 1.026818 / b
  have hmean_ub : 2 * Real.log (1 / r1_lo) ≤ (1026818 / 1000000 : ℝ) / b := by
    -- Express 2 * (x1 + x1^2/2 + x1^3/3 + (103/100)*x1^4/4) = u * Q1(u)
    have h2log : 2 * Real.log (1 / r1_lo) ≤
        2 * (x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4)) := by
      linarith only [hlog1_ub]
    -- Bound x1 ≤ (1/2 + 1/160 + 1/1600) * u = (811/1600) * u directly!
    have hx1_u : x1 ≤ (811 / 1600 : ℝ) * u := by
      have h1 : x1 = u * (1 / 2 + u / 8 + u ^ 2 / 4) := by ring
      have h2 : 1 / 2 + u / 8 + u ^ 2 / 4 ≤ 811 / 1600 := by linarith only [hu_le, hu2_le]
      rw [h1]; nlinarith only [hu_pos, h2]
    have hx1_sq : x1 ^ 2 ≤ (811 / 1600 : ℝ) ^ 2 * u ^ 2 := by
      nlinarith only [hx1_pos, hx1_u]
    have hx1_cb : x1 ^ 3 ≤ (811 / 1600 : ℝ) ^ 3 * u ^ 3 := by
      nlinarith only [hx1_pos, hx1_u, hx1_sq]
    have hx1_q4 : x1 ^ 4 ≤ (811 / 1600 : ℝ) ^ 4 * u ^ 4 := by
      have h0 : 0 ≤ (811 / 1600 : ℝ) ^ 3 * u ^ 3 := by positivity
      have hmul := mul_le_mul hx1_cb hx1_u (le_of_lt hx1_pos) h0
      linarith only [hmul]
    have hpoly_ub : 2 * (x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4)) ≤
        (1026818 / 1000000 : ℝ) * u := by
      have hx1_u' : x1 = u / 2 + u ^ 2 / 8 + u ^ 3 / 4 := rfl
      have hterm2 : x1 ^ 2 ≤ (811 / 1600 : ℝ) ^ 2 * (1 / 20) * u := by
        have h1 : u ^ 2 ≤ (1 / 20) * u := by nlinarith only [hu_pos, hu_le]
        nlinarith only [hx1_sq, h1]
      have hterm3 : x1 ^ 3 ≤ (811 / 1600 : ℝ) ^ 3 * (1 / 20) ^ 2 * u := by
        have h1 : u ^ 3 ≤ (1 / 20) ^ 2 * u := by nlinarith only [hu_pos, hu2_le]
        nlinarith only [hx1_cb, h1]
      have hterm4 : x1 ^ 4 ≤ (811 / 1600 : ℝ) ^ 4 * (1 / 20) ^ 3 * u := by
        have h1 : u ^ 4 ≤ (1 / 20) ^ 3 * u := by nlinarith only [hu_pos, hu3_le]
        nlinarith only [hx1_q4, h1]
      have h1 : u ^ 2 ≤ (1 / 20) * u := by nlinarith only [hu_pos, hu_le]
      have h2 : u ^ 3 ≤ (1 / 20) ^ 2 * u := by nlinarith only [hu_pos, hu2_le]
      have hc : (1 + 1 / 80 + 1 / 800 + (811 / 1600 : ℝ) ^ 2 * (1 / 20) +
          (2 / 3) * ((811 / 1600 : ℝ) ^ 3 * (1 / 20) ^ 2) +
          (103 / 200) * ((811 / 1600 : ℝ) ^ 4 * (1 / 20) ^ 3)) ≤ 1026818 / 1000000 := by
        norm_num
      have hsum_le : 2 * (x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4)) ≤
          (1 + 1 / 80 + 1 / 800 + (811 / 1600 : ℝ) ^ 2 * (1 / 20) +
          (2 / 3) * ((811 / 1600 : ℝ) ^ 3 * (1 / 20) ^ 2) +
          (103 / 200) * ((811 / 1600 : ℝ) ^ 4 * (1 / 20) ^ 3)) * u := by
        linarith only [hx1_u', h1, h2, hterm2, hterm3, hterm4]
      exact le_trans hsum_le (mul_le_mul_of_nonneg_right hc (le_of_lt hu_pos))
    have hdiv_eq : (1026818 / 1000000 : ℝ) * u = (1026818 / 1000000 : ℝ) / b := by
      change (1026818 / 1000000 : ℝ) * (1 / b) = _; ring
    linarith only [h2log, hpoly_ub, hdiv_eq]
  -- Bound 2: 8 * log(1 / r1_lo) - (8 / 3) * log(1 / r2_hi) ≤ 3.024680 / b^3
  have hvar_ub : 8 * Real.log (1 / r1_lo) - (8 / 3) * Real.log (1 / r2_hi) ≤
      (3024680 / 1000000 : ℝ) / b ^ 3 := by
    have hcomb : 8 * Real.log (1 / r1_lo) - (8 / 3) * Real.log (1 / r2_hi) ≤
        8 * (x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4)) -
        (8 / 3) * (x2_s + x2_s ^ 2 / 2 + x2_s ^ 3 / 3) := by
      linarith only [hlog1_ub, hlog2_lb]
    -- Exact polynomial identity showing COMPLETE CANCELLATION of u and u^2!
    have hcancel : 8 * (x1 + x1 ^ 2 / 2 + x1 ^ 3 / 3 + (103 / 100) * (x1 ^ 4 / 4)) -
        (8 / 3) * (x2_s + x2_s ^ 2 / 2 + x2_s ^ 3 / 3) =
        u ^ 3 * (8 / 3 + (16409 / 2400) * u + (3903 / 800) * u ^ 2 + (9757 / 6400) * u ^ 3 -
          (3835 / 1536) * u ^ 4 - (977771 / 614400) * u ^ 5 - (2273 / 9216) * u ^ 6 +
          (50671 / 76800) * u ^ 7 + (6709 / 19200) * u ^ 8 + (13727 / 115200) * u ^ 9) := by
      ring
    have hQ_le : 8 / 3 + (16409 / 2400) * u + (3903 / 800) * u ^ 2 + (9757 / 6400) * u ^ 3 -
        (3835 / 1536) * u ^ 4 - (977771 / 614400) * u ^ 5 - (2273 / 9216) * u ^ 6 +
        (50671 / 76800) * u ^ 7 + (6709 / 19200) * u ^ 8 + (13727 / 115200) * u ^ 9 ≤
        3024680 / 1000000 := by
      have hn4 : 0 ≤ u ^ 4 := by positivity
      have hn5 : 0 ≤ u ^ 5 := by positivity
      have hn6 : 0 ≤ u ^ 6 := by positivity
      linarith only [hu_le, hu2_le, hu3_le, hn4, hn5, hn6, hu7_le, hu8_le, hu9_le]
    have hmul := mul_le_mul_of_nonneg_left hQ_le (pow_nonneg (le_of_lt hu_pos) 3)
    have hdiv_eq : u ^ 3 * (3024680 / 1000000 : ℝ) = (3024680 / 1000000 : ℝ) / b ^ 3 := by
      change (1 / b) ^ 3 * (3024680 / 1000000 : ℝ) = _
      field_simp [hb_ne]
    linarith only [hcomb, hcancel, hmul, hdiv_eq]
  exact ⟨⟨hr1_lo_pos, hr1_lt, hr1_hi_lt1⟩, ⟨hr2_pos, hr2_lt1⟩, hmean_ub, hvar_ub⟩

/-! ### Section 4.2: Lemma 4 — Exact One-Sided Cantelli Inequality & Combined Window -/

/-- **Route D Wave 4, Lemma 4 (Exact One-Sided Cantelli Inequality for Finite Discrete Laws):**
For any finite probability law `(s, w)` (`w i ≥ 0`, `∑ w i = 1`), real observable `X : α → ℝ`,
mean `μ := ∑ w i * X i`, variance `σ² := ∑ w i * (X i - μ) ^ 2`, and any `t > 0`:
1. Upper tail: `∑ i ∈ s.filter (fun i => t ≤ X i - μ), w i ≤ σ² / (σ² + t ^ 2)`;
2. Lower tail: `∑ i ∈ s.filter (fun i => t ≤ μ - X i), w i ≤ σ² / (σ² + t ^ 2)`. -/
theorem cantelli_one_sided_discrete
    {α : Type*} (s : Finset α) (w X : α → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {t : ℝ} (ht_pos : 0 < t) :
    let μ := ∑ i ∈ s, w i * X i
    let σsq := ∑ i ∈ s, w i * (X i - μ) ^ 2
    (∑ i ∈ s.filter (fun i => t ≤ X i - μ), w i ≤ σsq / (σsq + t ^ 2)) ∧
    (∑ i ∈ s.filter (fun i => t ≤ μ - X i), w i ≤ σsq / (σsq + t ^ 2)) := by
  intro μ σsq
  -- General one-sided Cantelli helper for any mean-zero random variable Y
  have h_gen : ∀ (Y : α → ℝ), (∑ i ∈ s, w i * Y i = 0) →
      ∑ i ∈ s.filter (fun i => t ≤ Y i), w i ≤
        (∑ i ∈ s, w i * Y i ^ 2) / ((∑ i ∈ s, w i * Y i ^ 2) + t ^ 2) := by
    intro Y hY_mean
    set v := ∑ i ∈ s, w i * Y i ^ 2
    have hv_nn : 0 ≤ v := Finset.sum_nonneg (fun i hi => mul_nonneg (hw_nn i hi) (sq_nonneg _))
    set c := v / t
    have hc_nn : 0 ≤ c := div_nonneg hv_nn (le_of_lt ht_pos)
    have htc_pos : 0 < t + c := by linarith only [ht_pos, hc_nn]
    set A := s.filter (fun i => t ≤ Y i)
    have h1 : (t + c) ^ 2 * (∑ i ∈ A, w i) ≤ ∑ i ∈ A, w i * (Y i + c) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hwi := hw_nn i (Finset.filter_subset _ _ hi)
      have hYi : t ≤ Y i := (Finset.mem_filter.mp hi).2
      have hsq : (t + c) ^ 2 ≤ (Y i + c) ^ 2 := by nlinarith only [hYi, htc_pos]
      have hmul := mul_le_mul_of_nonneg_left hsq hwi
      linarith only [hmul]
    have h2 : ∑ i ∈ A, w i * (Y i + c) ^ 2 ≤ ∑ i ∈ s, w i * (Y i + c) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => mul_nonneg (hw_nn i hi) (sq_nonneg _))
    have h3 : ∑ i ∈ s, w i * (Y i + c) ^ 2 = v + c ^ 2 := by
      have hexp : ∀ i ∈ s, w i * (Y i + c) ^ 2 =
          w i * Y i ^ 2 + 2 * c * (w i * Y i) + c ^ 2 * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hY_mean, hw_sum]
      ring
    have h4 : (t + c) ^ 2 * (∑ i ∈ A, w i) ≤ v + c ^ 2 := by linarith only [h1, h2, h3]
    have hvt_pos : 0 < v + t ^ 2 := by positivity
    have hdiv : ∑ i ∈ A, w i ≤ (v + c ^ 2) / (t + c) ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos htc_pos)).mpr h4
    have heq : (v + c ^ 2) / (t + c) ^ 2 = v / (v + t ^ 2) := by
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hvt_ne : v + t ^ 2 ≠ 0 := ne_of_gt hvt_pos
      have htc_ne : t + v / t ≠ 0 := ne_of_gt htc_pos
      change (v + (v / t) ^ 2) / (t + v / t) ^ 2 = v / (v + t ^ 2)
      field_simp [ht_ne, hvt_ne, htc_ne]
      ring
    linarith only [hdiv, heq]
  have hmean_pos : ∑ i ∈ s, w i * (X i - μ) = 0 := by
    have h1 : ∀ i ∈ s, w i * (X i - μ) = w i * X i - μ * w i := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
    change μ - μ * 1 = 0; ring
  have hmean_neg : ∑ i ∈ s, w i * (μ - X i) = 0 := by
    have h1 : ∀ i ∈ s, w i * (μ - X i) = -(w i * (X i - μ)) := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, hmean_pos, neg_zero]
  have hvar_neg : ∑ i ∈ s, w i * (μ - X i) ^ 2 = σsq :=
    Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨h_gen (fun i => X i - μ) hmean_pos, ?_⟩
  have hlo := h_gen (fun i => μ - X i) hmean_neg
  rw [hvar_neg] at hlo
  exact hlo

/-- **Route D Wave 4, Lemma 4 (Cantelli `k`-Sigma Corollary & Combined Cantelli–Chebyshev Window):**
For `σ := √σ² > 0`, `k > 0`, `μ > 0`, and `M > 1`:
1. `∑ i ∈ s.filter (fun i => k * σ ≤ μ - X i), w i ≤ 1 / (1 + k ^ 2)`;
2. One-sided upper Markov/Chebyshev tail:
   `∑ i ∈ s.filter (fun i => M * μ < X i), w i ≤ σ² / ((M - 1) ^ 2 * μ ^ 2)`;
3. Combined lower-bounded window probability (used verbatim in `WAVE4_EFFECTIVE_B0.md` line 81):
   `k ^ 2 / (1 + k ^ 2) - σ² / ((M - 1) ^ 2 * μ ^ 2) ≤
     ∑ i ∈ s.filter (fun i => μ - k * σ ≤ X i ∧ X i ≤ M * μ), w i`. -/
theorem cantelli_k_sigma_and_chebyshev_window
    {α : Type*} [DecidableEq α] (s : Finset α) (w X : α → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {k M : ℝ} (hk_pos : 0 < k) (hM_gt1 : 1 < M)
    (hμ_pos : 0 < ∑ i ∈ s, w i * X i)
    (hσsq_pos : 0 < ∑ i ∈ s, w i * (X i - ∑ j ∈ s, w j * X j) ^ 2) :
    let μ := ∑ i ∈ s, w i * X i
    let σsq := ∑ i ∈ s, w i * (X i - μ) ^ 2
    let σ := Real.sqrt σsq
    (∑ i ∈ s.filter (fun i => k * σ ≤ μ - X i), w i ≤ 1 / (1 + k ^ 2)) ∧
    (∑ i ∈ s.filter (fun i => M * μ < X i), w i ≤ σsq / ((M - 1) ^ 2 * μ ^ 2)) ∧
    (k ^ 2 / (1 + k ^ 2) - σsq / ((M - 1) ^ 2 * μ ^ 2) ≤
      ∑ i ∈ s.filter (fun i => μ - k * σ ≤ X i ∧ X i ≤ M * μ), w i) := by
  intro μ σsq σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσsq_pos
  have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt (le_of_lt hσsq_pos)
  have hcant_raw := (cantelli_one_sided_discrete s w X hw_nn hw_sum (mul_pos hk_pos hσ_pos)).2
  have hcant : ∑ i ∈ s.filter (fun i => k * σ ≤ μ - X i), w i ≤ 1 / (1 + k ^ 2) := by
    have heq : σsq / (σsq + (k * σ) ^ 2) = 1 / (1 + k ^ 2) := by
      rw [mul_pow, hσ_sq]
      have hne1 : σsq ≠ 0 := ne_of_gt hσsq_pos
      have hne2 : 1 + k ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne1, hne2]
    linarith only [hcant_raw, heq]
  have hcheb : ∑ i ∈ s.filter (fun i => M * μ < X i), w i ≤ σsq / ((M - 1) ^ 2 * μ ^ 2) := by
    set B := s.filter (fun i => M * μ < X i)
    have hMm1_pos : 0 < M - 1 := by linarith only [hM_gt1]
    have h1 : ((M - 1) ^ 2 * μ ^ 2) * ∑ i ∈ B, w i ≤ ∑ i ∈ B, w i * (X i - μ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hwi := hw_nn i (Finset.filter_subset _ _ hi)
      have hXi : M * μ < X i := (Finset.mem_filter.mp hi).2
      have hdiff : (M - 1) * μ < X i - μ := by linarith only [hXi]
      have hpos_l : 0 < (M - 1) * μ := mul_pos hMm1_pos hμ_pos
      have hsq : (M - 1) ^ 2 * μ ^ 2 ≤ (X i - μ) ^ 2 := by nlinarith only [hdiff, hpos_l]
      have hmul := mul_le_mul_of_nonneg_left hsq hwi
      linarith only [hmul]
    have h2 : ∑ i ∈ B, w i * (X i - μ) ^ 2 ≤ σsq :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => mul_nonneg (hw_nn i hi) (sq_nonneg _))
    exact (le_div_iff₀' (mul_pos (sq_pos_of_pos hMm1_pos) (sq_pos_of_pos hμ_pos))).mpr
      (le_trans h1 h2)
  have hwin : k ^ 2 / (1 + k ^ 2) - σsq / ((M - 1) ^ 2 * μ ^ 2) ≤
      ∑ i ∈ s.filter (fun i => μ - k * σ ≤ X i ∧ X i ≤ M * μ), w i := by
    set W := s.filter (fun i => μ - k * σ ≤ X i ∧ X i ≤ M * μ)
    set L := s.filter (fun i => k * σ ≤ μ - X i)
    set U := s.filter (fun i => M * μ < X i)
    -- Every i ∈ s lies in W ∪ L ∪ U, so ∑_s w ≤ ∑_W w + ∑_L w + ∑_U w
    have hcov : 1 ≤ (∑ i ∈ W, w i) + (∑ i ∈ L, w i) + (∑ i ∈ U, w i) := by
      rw [← hw_sum]
      have hstep1 : ∑ i ∈ s, w i =
          (∑ i ∈ W, w i) + (∑ i ∈ s.filter (fun i => ¬(μ - k * σ ≤ X i ∧ X i ≤ M * μ)), w i) :=
        (Finset.sum_filter_add_sum_filter_not s _ w).symm
      have hsub : s.filter (fun i => ¬(μ - k * σ ≤ X i ∧ X i ≤ M * μ)) ⊆ L ∪ U := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hle : μ - k * σ ≤ X i
        · right
          refine ⟨hi.1, ?_⟩
          by_contra hnot
          exact hi.2 ⟨hle, not_lt.mp hnot⟩
        · left
          refine ⟨hi.1, ?_⟩
          linarith only [not_le.mp hle]
      have hstep2 : ∑ i ∈ s.filter (fun i => ¬(μ - k * σ ≤ X i ∧ X i ≤ M * μ)), w i ≤
          ∑ i ∈ L ∪ U, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw_nn i (by
          rcases Finset.mem_union.mp hi with h1 | h2
          · exact Finset.filter_subset _ _ h1
          · exact Finset.filter_subset _ _ h2))
      have hstep3 : ∑ i ∈ L ∪ U, w i ≤ (∑ i ∈ L, w i) + (∑ i ∈ U, w i) := by
        have hun := Finset.sum_union_inter (s₁ := L) (s₂ := U) (f := w)
        have hinter_nn : 0 ≤ ∑ i ∈ L ∩ U, w i := Finset.sum_nonneg (fun i hi =>
          hw_nn i (Finset.filter_subset _ _ (Finset.mem_inter.mp hi).1))
        linarith only [hun, hinter_nn]
      linarith only [hstep1, hstep2, hstep3]
    have h1m : 1 - 1 / (1 + k ^ 2) = k ^ 2 / (1 + k ^ 2) := by
      have hne : 1 + k ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne]; ring
    linarith only [hcov, hcant, hcheb, h1m]
  exact ⟨hcant, hcheb, hwin⟩

/-! ### Section 4.3: Lemma 5 — Wave 4 Explicit Exponent Margin Below `3 π² / 11` -/

/-- **Route D Wave 4, Lemma 5 (Explicit Asymptotic-Freedom Exponent Margin):**
Using Mathlib's `Real.pi_gt_d4` (`3.1415 < π`), certifies:
`2.608188 < 2.65 < 3 π² / 11`, with explicit strict margins
`3 π² / 11 - 2.65 > 0.041` and `3 π² / 11 - 2.608188 > 0.083`. -/
theorem wave4_effective_exponent_margin :
    ((2608188 / 1000000 : ℝ) < 265 / 100) ∧
    ((265 / 100 : ℝ) < 3 * Real.pi ^ 2 / 11) ∧
    ((41 / 1000 : ℝ) < 3 * Real.pi ^ 2 / 11 - 265 / 100) ∧
    ((83 / 1000 : ℝ) < 3 * Real.pi ^ 2 / 11 - 2608188 / 1000000) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · nlinarith only [hpi_sq]
  · nlinarith only [hpi_sq]
  · nlinarith only [hpi_sq]

end MassGapSwarm.RouteF.SwarmWave5

/-! ============================================================================
    EXHAUSTIVE AXIOM AUDIT (`#print axioms` on EVERY declared theorem)
    ============================================================================ -/
section AxiomAudit
open MassGapSwarm.RouteF.SwarmWave5

-- PART I: Route A Wave 4 (Theorem 4.1)
#print axioms variance_cluster_identity
#print axioms variance_cluster_peak_gap_strict
#print axioms variance_cluster_peak_gap
#print axioms variance_cluster_rank_identity
#print axioms variance_cluster_linear_rank_locking
#print axioms variance_cluster_theta_star_sym
#print axioms variance_cluster_integer_lock
#print axioms variance_cluster_asymmetric_K1381
#print axioms variance_cluster_modeA_sharpness

-- PART II: Route A Wave 3 (Theorems 2.2, Lemma 2.2, Theorem 1.1, Theorem 3.2)
#print axioms shorter_clock_crossing_step
#print axioms routeA_thm2_2_r75_cert
#print axioms routeA_thm2_2_r32_and_r2_certs
#print axioms routeA_lem2_2_automatic_consistency
#print axioms routeA_lem2_2_endpoint_slope_ineq
#print axioms routeA_lem2_2_slope_monotonicity
#print axioms routeA_thm1_1_tangent_step
#print axioms routeA_thm1_1_convex_duality_swap
#print axioms o2_wedge11_zero_card
#print axioms o2_koszul_exactness
#print axioms o2_flat_twist_card_eight

-- PART III: Route C Wave 3 (Theorems W3-2C & W3-2B)
#print axioms finite_law_total_variance
#print axioms finite_cov_sq_le_var_mul_var
#print axioms routeC_thmW3_2C_two_scale_poincare
#print axioms routeC_thmW3_2B_log_upgraded_kb
#print axioms routeC_thmW3_2B_bare_uv_nogo

-- PART IV: Route D Wave 4 (Lemma 2, Lemma 4, Lemma 5)
#print axioms riccati_defect_identity
#print axioms riccati_upper_barrier_c_eighth
#print axioms riccati_lower_barrier_c_quarter
#print axioms riccati_b20_cumulant_bounds
#print axioms cantelli_one_sided_discrete
#print axioms cantelli_k_sigma_and_chebyshev_window
#print axioms wave4_effective_exponent_margin

end AxiomAudit
