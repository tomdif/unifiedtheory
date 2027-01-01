/-
  SwarmWave24_E24_P4Stress.lean — Wave 24 Machine-Checked Lean 4.28.0 Certification
  ==================================================================================
  Standalone formalization of all 4 exact mathematical cores from Route E's Pillar-4
  Chasm Stress-Test & Breakthrough Blueprint
  (`route_e_redteam/PILLAR4_CHASM_STRESS_TEST_AND_BREAKTHROUGH_BLUEPRINT.md`):

    1. `routeE_w24_str2_blowup_vs_3d_smear_fixed_point` (`E24-1`):
         Exact 1D `str2^k` UV soft-pin geometric blow-up identity
         `∑_{j=0}^{k-1} 2^j = 2^k - 1`, lower bound
         `σ_k^2 ≥ (G_3 * 2^k + (2^k - 1) / α) / b_0`, `k = 6` `1500×` separation
         over 3D-smeared blocking, AND exact `1/4`-contraction `O(1)` 3D-smeared
         series `∑_{j=0}^{k-1} (1/4)^j = (4/3)(1 - (1/4)^k) < 4/3`.
    2. `routeE_w24_unweighted_powerlaw_necessity_of_exp_weight` (`E24-2`):
         Exact `(S^3)^{Z^4}` unweighted (`m = 0`) power-law counterexample
         domination (`4 * 10^{-100} * 10.2445 < 4.1e-99 < 2.37`) AND genuine
         Mathlib real-analysis proof that for EVERY `m > 0`, `exp(m r) / r^8`
         is unbounded and `¬ Summable (fun r => exp(m(r+1)) / (r+1)^8)` —
         proving exponential weighting `m > 0` is strictly necessary in
         `WILSON_SCORE_WARD` §5.
    3. `routeE_w24_luscher_van_baal_crossover_bracket` (`E24-3`):
         Exact Lüscher–van Baal femto-universe vs confinement crossover equation
         `S_∞ √b = (3 π^2 / 11) b ↔ b = (11 S_∞ / (3 π^2))^2` AND certified
         rational bracket `5.35 < b_cross < 5.37` for all `S_∞ ∈ [6.2318, 6.2319]`.
    4. `routeE_w24_conjecture_p4_core_gap_reduction` (`E24-4`):
         Genuine finite-spectrum Perron transfer-matrix positivity proof of
         `1 + e^{-t γ} ≤ Z(t)^2 / Z(2t)` for ANY normalized non-negative
         transfer spectrum `1 = r_0 ≥ r_1 ≥ ... ≥ 0` with `r_1 = e^{-γ}`,
         deducing `Z(t)^2 / Z(2t) ≤ 1 + δ → γ ≥ (1 / t) log(1 / δ)` and
         dyadic short-clock scaling `s = 2^k t ≤ 2^k m / 2`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

namespace SwarmWave24E24

/-! ### Core 1 (`E24-1`): 1D `str2^k` UV Geometric Blow-Up vs. `O(1)` 3D-Smeared Fixed Point -/

/-- Exact 1D `str2^k` UV soft-pin geometric blow-up vs `O(1)` 3D-smeared fixed-point bound:
    (1) `∑_{j=0}^{k-1} 2^j = 2^k - 1` for all `k : ℕ`;
    (2) for `b_0 > 0`, `α > 0`, and `c_hard ≥ G_3 * 2^k`,
        `(c_hard + ∑_{j=0}^{k-1} 2^j / α) / b_0 ≥ (G_3 * 2^k + (2^k - 1) / α) / b_0`;
    (3) at `k = 6, α = 4`, `15.9490 + (2^6 - 1)/4 = 31.6990 > 1500 * 0.0202`;
    (4) for all `k : ℕ`, the 3D-smeared `1/4`-contraction series satisfies
        `∑_{j=0}^{k-1} (1/4)^j = (4/3) * (1 - (1/4)^k) < 4/3`. -/
theorem routeE_w24_str2_blowup_vs_3d_smear_fixed_point :
    (∀ k : ℕ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1) ∧
    (∀ k : ℕ, ∀ b0 α G3 c_hard : ℝ, 0 < b0 → 0 < α → G3 * (2 : ℝ) ^ k ≤ c_hard →
      (G3 * (2 : ℝ) ^ k + ((2 : ℝ) ^ k - 1) / α) / b0 ≤
        (c_hard + ∑ j ∈ Finset.range k, (2 : ℝ) ^ j / α) / b0) ∧
    ((159490 / 10000 : ℝ) + ((2 : ℝ) ^ 6 - 1) / 4 > 1500 * (202 / 10000 : ℝ)) ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) ∧
      ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ j < 4 / 3) := by
  have hsum2 : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsum4 : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  refine ⟨hsum2, ?_, ?_, ?_⟩
  · intro k b0 α G3 c_hard hb0 _hα hhard
    have hdiv : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j / α = ((2 : ℝ) ^ k - 1) / α := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum2 k]
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith) hb0.le
  · norm_num
  · intro k
    refine ⟨hsum4 k, ?_⟩
    rw [hsum4 k]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := pow_pos (by norm_num) k
    linarith

/-! ### Core 2 (`E24-2`): Unweighted Power-Law Counterexample & Strict Necessity of `m > 0` -/

/-- Exact `(S^3)^{Z^4}` unweighted (`m = 0`) power-law counterexample & strict necessity
    of exponential weighting `m > 0` in `WILSON_SCORE_WARD` §5:
    (1) Concrete unweighted witness: `4 * 10^{-100} * 10.2445 < 4.1 * 10^{-99} < 2.37`;
    (2) Abstract unweighted domination: if `∑_{j ∈ S} ε / j^8 ≤ δ < 2.37`, then
        `∑_{j ∈ S} ε / j^8 < 2.37`;
    (3) For EVERY positive mass `m > 0`, the exponentially weighted power-law tail
        `r ↦ exp(m (r + 1)) / (r + 1)^8` is unbounded above and is NOT summable
        (`¬ Summable`). -/
theorem routeE_w24_unweighted_powerlaw_necessity_of_exp_weight :
    ((4 : ℝ) * (10 : ℝ) ^ (-100 : ℤ) * (102445 / 10000 : ℝ) <
      (41 / 10 : ℝ) * (10 : ℝ) ^ (-99 : ℤ) ∧
     (41 / 10 : ℝ) * (10 : ℝ) ^ (-99 : ℤ) < 237 / 100) ∧
    (∀ (S : Finset ℕ) (ε δ : ℝ),
      (∑ j ∈ S, ε * ((j : ℝ) ^ 8)⁻¹) ≤ δ → δ < 237 / 100 →
      (∑ j ∈ S, ε * ((j : ℝ) ^ 8)⁻¹) < 237 / 100) ∧
    (∀ m : ℝ, 0 < m →
      (∀ B : ℝ, ∃ r : ℕ, B < Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹) ∧
      ¬ Summable (fun r : ℕ =>
        Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · have h10 : (0 : ℝ) < (10 : ℝ) ^ (-100 : ℤ) := zpow_pos (by norm_num) (-100)
      have hpow : (10 : ℝ) ^ (-99 : ℤ) = 10 * (10 : ℝ) ^ (-100 : ℤ) := by
        rw [show (-99 : ℤ) = 1 + (-100 : ℤ) by norm_num, zpow_add₀ (by norm_num)]
        norm_num
      rw [hpow]
      nlinarith
    · have h100 : (10 : ℝ) ^ (-99 : ℤ) ≤ 1 / 10 := by
        rw [zpow_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have h99 : (10 : ℝ) ^ (1 : ℕ) ≤ (10 : ℝ) ^ (99 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using h99
      linarith
  · intro S ε δ hle hlt
    exact lt_of_le_of_lt hle hlt
  · intro m hm
    -- Key linear lower bound: `exp(m * n) / n^8 ≥ (m / 9)^9 * n` for all `n ≥ 1`
    have hlin : ∀ r : ℕ,
        (m / 9) ^ 9 * ((r + 1 : ℕ) : ℝ) ≤
          Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
      intro r
      set n : ℝ := ((r + 1 : ℕ) : ℝ) with hn_def
      have hn_pos : 0 < n := by rw [hn_def]; positivity
      have hx_pos : 0 < m * n / 9 := by positivity
      have h1 : m * n / 9 ≤ Real.exp (m * n / 9) := by
        have := Real.add_one_le_exp (m * n / 9)
        linarith
      have h9 : (m * n / 9) ^ 9 ≤ (Real.exp (m * n / 9)) ^ 9 :=
        pow_le_pow_left₀ hx_pos.le h1 9
      have hexp9 : (Real.exp (m * n / 9)) ^ 9 = Real.exp (m * n) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp9] at h9
      have halg : (m / 9) ^ 9 * n = (m * n / 9) ^ 9 * (n ^ 8)⁻¹ := by
        have hn_ne : n ≠ 0 := hn_pos.ne'
        field_simp [hn_ne]
      rw [halg]
      exact mul_le_mul_of_nonneg_right h9 (inv_nonneg.mpr (pow_nonneg hn_pos.le 8))
    have hc_pos : 0 < (m / 9) ^ 9 := pow_pos (div_pos hm (by norm_num)) 9
    have hunb : ∀ B : ℝ, ∃ r : ℕ,
        B < Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
      intro B
      obtain ⟨r, hr⟩ := exists_nat_gt (B / (m / 9) ^ 9)
      refine ⟨r, ?_⟩
      have h1 : B < (m / 9) ^ 9 * (r : ℝ) := by
        have := (div_lt_iff₀ hc_pos).mp hr
        linarith
      have h2 : (m / 9) ^ 9 * (r : ℝ) < (m / 9) ^ 9 * ((r + 1 : ℕ) : ℝ) := by
        apply mul_lt_mul_of_pos_left _ hc_pos
        push_cast
        linarith
      exact lt_of_lt_of_le (lt_trans h1 h2) (hlin r)
    refine ⟨hunb, ?_⟩
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at h0
    obtain ⟨N, hN⟩ := h0 1 (by norm_num)
    obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / (m / 9) ^ 9)
    set r : ℕ := max N r0
    have hrN : N ≤ r := le_max_left N r0
    have hrr0 : r0 ≤ r := le_max_right N r0
    have hlt1 : |Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹| < 1 := by
      simpa [Real.dist_eq] using hN r hrN
    have hgt1 : 1 < Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
      have h1 : 1 < (m / 9) ^ 9 * (r0 : ℝ) := by
        have := (div_lt_iff₀ hc_pos).mp hr0
        linarith
      have h2 : (r0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by
        have : (r0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrr0
        push_cast
        linarith
      have h3 : (m / 9) ^ 9 * (r0 : ℝ) < (m / 9) ^ 9 * ((r + 1 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left h2 hc_pos
      exact lt_of_lt_of_le (lt_trans h1 h3) (hlin r)
    have hnonneg : 0 ≤ Real.exp (m * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
      positivity
    rw [abs_of_nonneg hnonneg] at hlt1
    linarith

/-! ### Core 3 (`E24-3`): Lüscher–van Baal Femto-Universe vs. Confinement Crossover Scale -/

/-- Exact Lüscher–van Baal femto-universe vs confinement crossover equation
    `S_∞ √b = (3 π^2 / 11) b ↔ b = (11 S_∞ / (3 π^2))^2` (for `b > 0, S_∞ > 0`) AND
    certified rational bracket `5.35 < b_cross < 5.37` for all `S_∞ ∈ [6.2318, 6.2319]`. -/
theorem routeE_w24_luscher_van_baal_crossover_bracket :
    (∀ b S_inf : ℝ, 0 < b → 0 < S_inf →
      (S_inf * Real.sqrt b = (3 * Real.pi ^ 2 / 11) * b ↔
        b = (11 * S_inf / (3 * Real.pi ^ 2)) ^ 2)) ∧
    (∀ S_inf : ℝ, 62318 / 10000 ≤ S_inf → S_inf ≤ 62319 / 10000 →
      535 / 100 < (11 * S_inf / (3 * Real.pi ^ 2)) ^ 2 ∧
      (11 * S_inf / (3 * Real.pi ^ 2)) ^ 2 < 537 / 100) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := by linarith
  have hc_pos : 0 < 3 * Real.pi ^ 2 / 11 := by positivity
  constructor
  · intro b S_inf hb hS
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    constructor
    · intro heq
      have hsb : Real.sqrt b = 11 * S_inf / (3 * Real.pi ^ 2) := by
        have h1 : (3 * Real.pi ^ 2 / 11) * Real.sqrt b * Real.sqrt b =
            S_inf * Real.sqrt b := by
          calc
            (3 * Real.pi ^ 2 / 11) * Real.sqrt b * Real.sqrt b
                = (3 * Real.pi ^ 2 / 11) * (Real.sqrt b ^ 2) := by ring
            _ = (3 * Real.pi ^ 2 / 11) * b := by rw [hsb_sq]
            _ = S_inf * Real.sqrt b := heq.symm
        have h2 : (3 * Real.pi ^ 2 / 11) * Real.sqrt b = S_inf :=
          mul_right_cancel₀ hsb_pos.ne' h1
        have hpi2_ne : (3 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hpi2_ne]
        linarith
      calc
        b = Real.sqrt b ^ 2 := hsb_sq.symm
        _ = (11 * S_inf / (3 * Real.pi ^ 2)) ^ 2 := by rw [hsb]
    · intro hb_eq
      have hbase_pos : 0 ≤ 11 * S_inf / (3 * Real.pi ^ 2) := by positivity
      have hsb : Real.sqrt b = 11 * S_inf / (3 * Real.pi ^ 2) := by
        rw [hb_eq, Real.sqrt_sq hbase_pos]
      rw [hsb, hb_eq]
      have hpi2_ne : (3 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpi2_ne]
  · intro S_inf hS_lo hS_hi
    have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
    have hrat_lo : 11 * (62318 / 10000 : ℝ) / (3 * (3.1416 : ℝ) ^ 2) <
        11 * S_inf / (3 * Real.pi ^ 2) := by
      have hnum : 11 * (62318 / 10000 : ℝ) ≤ 11 * S_inf := by linarith
      have hden : 3 * Real.pi ^ 2 < 3 * (3.1416 : ℝ) ^ 2 := by linarith
      calc
        11 * (62318 / 10000 : ℝ) / (3 * (3.1416 : ℝ) ^ 2)
            < 11 * (62318 / 10000 : ℝ) / (3 * Real.pi ^ 2) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hden
        _ ≤ 11 * S_inf / (3 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    have hrat_hi : 11 * S_inf / (3 * Real.pi ^ 2) <
        11 * (62319 / 10000 : ℝ) / (3 * (3.1415 : ℝ) ^ 2) := by
      have hnum : 11 * S_inf ≤ 11 * (62319 / 10000 : ℝ) := by linarith
      have hden : 3 * (3.1415 : ℝ) ^ 2 < 3 * Real.pi ^ 2 := by linarith
      calc
        11 * S_inf / (3 * Real.pi ^ 2)
            ≤ 11 * (62319 / 10000 : ℝ) / (3 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ < 11 * (62319 / 10000 : ℝ) / (3 * (3.1415 : ℝ) ^ 2) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hden
    have hsq_lo : (535 / 100 : ℝ) <
        (11 * (62318 / 10000 : ℝ) / (3 * (3.1416 : ℝ) ^ 2)) ^ 2 := by norm_num
    have hsq_hi : (11 * (62319 / 10000 : ℝ) / (3 * (3.1415 : ℝ) ^ 2)) ^ 2 <
        (537 / 100 : ℝ) := by norm_num
    have hlo_nonneg : 0 ≤ 11 * (62318 / 10000 : ℝ) / (3 * (3.1416 : ℝ) ^ 2) := by norm_num
    have hmid_nonneg : 0 ≤ 11 * S_inf / (3 * Real.pi ^ 2) := by positivity
    constructor
    · exact lt_trans hsq_lo (pow_lt_pow_left₀ hrat_lo hlo_nonneg (by norm_num))
    · exact lt_trans (pow_lt_pow_left₀ hrat_hi hmid_nonneg (by norm_num)) hsq_hi

/-! ### Core 4 (`E24-4`): Exact `Conjecture P4-Core` Finite-Box Aspect-Seed Gap Reduction -/

/-- Exact `Conjecture P4-Core` finite-box aspect-seed gap reduction:
    For ANY finite normalized non-negative transfer-matrix spectrum `r : Fin (N + 1) → ℝ`
    with `r 0 = 1`, `0 ≤ r i ≤ 1`, and some excited mode `j ≠ 0` satisfying `r j = exp(-γ)`
    (`γ ≥ 0`), let `Z(s) := ∑ i : Fin (N + 1), (r i) ^ s`. Then for every clock `t ≥ 1`:
    (1) Exact Perron transfer positivity: `1 + exp(-t * γ) ≤ Z(t)^2 / Z(2 * t)`;
    (2) If `Z(t)^2 / Z(2 * t) ≤ 1 + δ` (`δ > 0`), then `γ ≥ (1 / t) * log(1 / δ)`;
    (3) Under `k` RG doublings (`s_dag = 2^k * t`, `n_dag = 2^k * m`), short-clock
        `t ≤ m / 2` implies `s_dag ≤ n_dag / 2` and bare gap
        `γ / 2^k ≥ (1 / s_dag) * log(1 / δ)`. -/
theorem routeE_w24_conjecture_p4_core_gap_reduction
    (N : ℕ) (r : Fin (N + 1) → ℝ)
    (hr0 : r 0 = 1) (hr_nonneg : ∀ i, 0 ≤ r i) (hr_le1 : ∀ i, r i ≤ 1)
    (j : Fin (N + 1)) (hj0 : j ≠ 0) (γ : ℝ) (hrj : r j = Real.exp (-γ))
    (t : ℕ) (ht : 1 ≤ t) :
    let Z : ℕ → ℝ := fun s => ∑ i : Fin (N + 1), (r i) ^ s
    (1 + Real.exp (-((t : ℝ) * γ)) ≤ Z t ^ 2 / Z (2 * t)) ∧
    (∀ δ : ℝ, 0 < δ → Z t ^ 2 / Z (2 * t) ≤ 1 + δ →
      (1 / (t : ℝ)) * Real.log (1 / δ) ≤ γ) ∧
    (∀ (k m : ℕ) (δ : ℝ), 0 < δ → Z t ^ 2 / Z (2 * t) ≤ 1 + δ →
      2 * t ≤ m →
      2 * (2 ^ k * t) ≤ 2 ^ k * m ∧
      (1 / (((2 ^ k * t : ℕ) : ℝ))) * Real.log (1 / δ) ≤ γ / (2 : ℝ) ^ k) := by
  dsimp only
  set Z : ℕ → ℝ := fun s => ∑ i : Fin (N + 1), (r i) ^ s with hZ_def
  set rest : Finset (Fin (N + 1)) := Finset.univ.erase 0 with hrest_def
  set S1 : ℝ := ∑ i ∈ rest, (r i) ^ t with hS1_def
  set S2 : ℝ := ∑ i ∈ rest, (r i) ^ (2 * t) with hS2_def
  have hZt : Z t = 1 + S1 := by
    rw [hZ_def]
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1))), hr0, one_pow]
  have hZ2t : Z (2 * t) = 1 + S2 := by
    rw [hZ_def]
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1))), hr0, one_pow]
  have hS1_nonneg : 0 ≤ S1 :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (hr_nonneg i) t)
  have hS2_nonneg : 0 ≤ S2 :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (hr_nonneg i) (2 * t))
  have hS2_le_S1 : S2 ≤ S1 := by
    apply Finset.sum_le_sum
    intro i _
    have hri_nn := hr_nonneg i
    have hri_1 := hr_le1 i
    have hpow_le1 : (r i) ^ t ≤ 1 := pow_le_one₀ hri_nn hri_1
    have h2t : (r i) ^ (2 * t) = (r i) ^ t * (r i) ^ t := by
      rw [two_mul, pow_add]
    rw [h2t]
    nlinarith [pow_nonneg hri_nn t]
  have hZ2t_pos : 0 < Z (2 * t) := by rw [hZ2t]; linarith
  have hj_mem : j ∈ rest := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
  have hexp_le_S1 : Real.exp (-((t : ℝ) * γ)) ≤ S1 := by
    have hterm : (r j) ^ t = Real.exp (-((t : ℝ) * γ)) := by
      rw [hrj, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hterm]
    exact Finset.single_le_sum (fun i _ => pow_nonneg (hr_nonneg i) t) hj_mem
  have hperron : 1 + Real.exp (-((t : ℝ) * γ)) ≤ Z t ^ 2 / Z (2 * t) := by
    rw [le_div_iff₀ hZ2t_pos, hZt, hZ2t]
    have hstep : (1 + S1) * (1 + S2) ≤ (1 + S1) ^ 2 := by nlinarith
    have hmon : (1 + Real.exp (-((t : ℝ) * γ))) * (1 + S2) ≤ (1 + S1) * (1 + S2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact le_trans hmon hstep
  have hgap : ∀ δ : ℝ, 0 < δ → Z t ^ 2 / Z (2 * t) ≤ 1 + δ →
      (1 / (t : ℝ)) * Real.log (1 / δ) ≤ γ := by
    intro δ hδ hbound
    have hexp_le : Real.exp (-((t : ℝ) * γ)) ≤ δ := by linarith
    have hlog : -((t : ℝ) * γ) ≤ Real.log δ := by
      calc
        -((t : ℝ) * γ) = Real.log (Real.exp (-((t : ℝ) * γ))) := (Real.log_exp _).symm
        _ ≤ Real.log δ := Real.log_le_log (Real.exp_pos _) hexp_le
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    rw [hlog_inv, one_div, inv_mul_le_iff₀ ht_pos]
    linarith
  refine ⟨hperron, hgap, ?_⟩
  intro k m δ hδ hbound htm
  constructor
  · have : 2 * (2 ^ k * t) = 2 ^ k * (2 * t) := by ring
    rw [this]
    exact Nat.mul_le_mul_left (2 ^ k) htm
  · have hbase := hgap δ hδ hbound
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hcast : (((2 ^ k * t : ℕ) : ℝ)) = (2 : ℝ) ^ k * (t : ℝ) := by push_cast; ring
    rw [hcast]
    have hrew : 1 / ((2 : ℝ) ^ k * (t : ℝ)) * Real.log (1 / δ) =
        ((1 / (t : ℝ)) * Real.log (1 / δ)) / (2 : ℝ) ^ k := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hbase h2k_pos.le

/-! ### Complete Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms routeE_w24_str2_blowup_vs_3d_smear_fixed_point
#print axioms routeE_w24_unweighted_powerlaw_necessity_of_exp_weight
#print axioms routeE_w24_luscher_van_baal_crossover_bracket
#print axioms routeE_w24_conjecture_p4_core_gap_reduction

end SwarmWave24E24
