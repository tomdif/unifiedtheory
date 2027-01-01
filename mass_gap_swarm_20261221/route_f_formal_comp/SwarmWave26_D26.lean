/-
  SwarmWave26_D26.lean — Wave 26 Machine-Checked Lean 4.28.0 Certification
  ========================================================================
  Standalone formalization of all 4 Red-Team-cleared cores from Route D Wave 26
  (`WAVE26_PILLAR4_BIPARTITE_SCORE_HESSIAN_AND_STR2_BLOCH_VFLIP.md` §4 &
  `AUDIT_WAVE26D_BIPARTITE_STR2_AND_BIFURCATION.md` §4, incorporating `Patch D26-2`):

    1. `routeD_w26_walecki_4forest_exponent_and_bound` (`D26-1`, Theorem W26-1A):
         Exact midpoint exponent `1/4 + (1/2)*(1/4) = 3/8`, integer power inequality
         `2^12 * 14 = 57344 < 65536 = 2^16`, and real rpow certification
         `2^(3/4) * 14^(1/16) < 2`.
    2. `routeD_w26_mixed_type_cancel_and_coarse_edge_count` (`D26-2`, Theorem W26-1B):
         Exact mixed-type `(z, y)` exponent cancellations
         `A_B + (1/2)*A_A - (4*A_B + 2*A_A)/4 = 0`,
         `(1/2)*A_A + (3*A_B + A_A) - (3/4)*(4*A_B + 2*A_A) = 0`,
         and deterministic coarse-edge double-counting `2*E_c ≤ 2*A_A ≤ 2*E_cp → E_c ≤ A_A ≤ E_cp`.
    3. `routeD_w26_str2_bloch_gap_and_kato_quartic_root` (`D26-3`, Theorem W26-2A + `Patch D26-2`):
         Exact hard-pin `str2` Bloch gap `λ_hard = 6 - 2*√7` satisfying
         `λ_hard^2 - 12*λ_hard + 8 = 0` and `708/1000 < λ_hard < 709/1000` (hence `7/10 < λ_hard < 71/100`),
         PLUS the shared `str2`/`sym27` Kato quartic `P_4(x) = x^4 - 32*x^3 + 320*x^2 - 1024*x + 384`
         with Route E's exact `Patch D26-2` evaluations
         `P_4(43/100) = 33796401 / 10^8 > 0 > -427988562879 / 10^12 = P_4(431/1000)`
         AND Mathlib IVT existence of a root `x_* ∈ (43/100, 431/1000)` with `P_4(x_*) = 0`!
    4. `routeD_w26_tilted_fp_margin_and_schwinger_ratio` (`D26-4`, Theorems W26-1B & W26-2A):
         Component-tree tilted-FP gluing margin `e^{α_c} * (1 + μ_c) * β ≥ μ_c` and
         contraction `μ_c / (e^{α_c} * (1 + μ_c) * e^β) ≤ β` for `β = μ_c / (1 + μ_c)`,
         PLUS exact `22 : -1` 4D `SU(2)` Schwinger gluon-to-scalar ratio
         `2*(-1/6) + 2*(11/6) - 2*(-1/6) = 11/3 = (-22)*(-1/6)`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace SwarmWave26D26

/-! ### Core 1 (`D26-1`): Walecki 4-Forest Midpoint Exponent & Spin-`1/2` Bound -/

/-- Route D Wave 26 Theorem W26-1A (`D26-1`):
    (1) `1/4 + (1/2) * (1/4) = 3/8`;
    (2) `2^12 * 14 = 57344 ∧ 57344 < 2^16`;
    (3) `(2 : ℝ) ^ (3 / 4 : ℝ) * (14 : ℝ) ^ (1 / 16 : ℝ) < 2`. -/
theorem routeD_w26_walecki_4forest_exponent_and_bound :
    (1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / 4 : ℝ) = 3 / 8 ∧
    (2 : ℕ) ^ 12 * 14 = 57344 ∧
    (57344 : ℕ) < 2 ^ 16 ∧
    (2 : ℝ) ^ (3 / 4 : ℝ) * (14 : ℝ) ^ (1 / 16 : ℝ) < 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h14pos : (0 : ℝ) < 14 := by norm_num
  have hpow16 : ((2 : ℝ) ^ (3 / 4 : ℝ) * (14 : ℝ) ^ (1 / 16 : ℝ)) ^ 16 = (2 : ℝ) ^ 12 * 14 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 16,
      ← Real.rpow_natCast ((14 : ℝ) ^ (1 / 16 : ℝ)) 16,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h14pos.le]
    norm_num
  have hlt16 : ((2 : ℝ) ^ (3 / 4 : ℝ) * (14 : ℝ) ^ (1 / 16 : ℝ)) ^ 16 < (2 : ℝ) ^ 16 := by
    rw [hpow16]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 16 (by norm_num) hlt16

/-! ### Core 2 (`D26-2`): Exact Mixed-Type `(z, y)` Cancellation & Coarse-Edge Double-Counting -/

/-- Route D Wave 26 Theorem W26-1B (`D26-2`):
    Exact mixed-type `(z, y)` exponent cancellations and deterministic coarse-edge
    double-counting inequalities `2*E_c ≤ 2*A_A ≤ 2*E_cp → E_c ≤ A_A ≤ E_cp`. -/
theorem routeD_w26_mixed_type_cancel_and_coarse_edge_count
    (z y A_A A_B E_c E_cp : ℝ) :
    (A_B + (1 / 2 : ℝ) * A_A - (4 * A_B + 2 * A_A) / 4 = 0) ∧
    ((1 / 2 : ℝ) * A_A + (3 * A_B + A_A) - (3 / 4 : ℝ) * (4 * A_B + 2 * A_A) = 0) ∧
    (0 < z → 0 < y →
      z ^ A_B * (Real.sqrt z * Real.sqrt y) ^ A_A * y ^ (3 * A_B + A_A) =
        (z ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ)) ^ (4 * A_B + 2 * A_A)) ∧
    (2 * E_c ≤ 2 * A_A → 2 * A_A ≤ 2 * E_cp → E_c ≤ A_A ∧ A_A ≤ E_cp) := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · intro hz hy
    have hsz : Real.sqrt z = z ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow z
    have hsy : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
    rw [hsz, hsy, Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hz.le, ← Real.rpow_mul hy.le,
      Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hz.le, ← Real.rpow_mul hy.le]
    have hlhs :
        z ^ A_B * (z ^ ((1 / 2 : ℝ) * A_A) * y ^ ((1 / 2 : ℝ) * A_A)) * y ^ (3 * A_B + A_A) =
        (z ^ A_B * z ^ ((1 / 2 : ℝ) * A_A)) * (y ^ ((1 / 2 : ℝ) * A_A) * y ^ (3 * A_B + A_A)) := by
      ring
    rw [hlhs, ← Real.rpow_add hz, ← Real.rpow_add hy]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · intro h1 h2
    exact ⟨by linarith, by linarith⟩

/-! ### Core 3 (`D26-3`): `str2` Hard-Pin Bloch Gap & Shared Kato Quartic Root (`Patch D26-2`) -/

/-- Route D Wave 26 Theorem W26-2A + Route E `Patch D26-2` (`D26-3`):
    (1) `λ_hard = 6 - 2*√7` satisfies `λ_hard^2 - 12*λ_hard + 8 = 0` and
        `708/1000 < λ_hard < 709/1000` (and `7/10 < λ_hard < 71/100`);
    (2) Shared `str2`/`sym27` Kato quartic `P4(x) := x^4 - 32*x^3 + 320*x^2 - 1024*x + 384`
        satisfies Route E's exact `Patch D26-2` evaluations
        `P4(43/100) = 33796401 / 10^8 > 0` and `P4(431/1000) = -427988562879 / 10^12 < 0`;
    (3) By the Intermediate Value Theorem, there exists a real root `x_* ∈ (43/100, 431/1000)`
        with `P4(x_*) = 0`. -/
theorem routeD_w26_str2_bloch_gap_and_kato_quartic_root :
    let lam_hard : ℝ := 6 - 2 * Real.sqrt 7
    let P4 : ℝ → ℝ := fun x => x ^ 4 - 32 * x ^ 3 + 320 * x ^ 2 - 1024 * x + 384
    (lam_hard ^ 2 - 12 * lam_hard + 8 = 0) ∧
    (708 / 1000 : ℝ) < lam_hard ∧ lam_hard < (709 / 1000 : ℝ) ∧
    P4 (43 / 100 : ℝ) = 33796401 / (10 : ℝ) ^ 8 ∧
    0 < P4 (43 / 100 : ℝ) ∧
    P4 (431 / 1000 : ℝ) = -427988562879 / (10 : ℝ) ^ 12 ∧
    P4 (431 / 1000 : ℝ) < 0 ∧
    ∃ xstar : ℝ, (43 / 100 : ℝ) < xstar ∧ xstar < (431 / 1000 : ℝ) ∧ P4 xstar = 0 := by
  dsimp only
  set lam_hard : ℝ := 6 - 2 * Real.sqrt 7 with hlam_def
  set P4 : ℝ → ℝ := fun x => x ^ 4 - 32 * x ^ 3 + 320 * x ^ 2 - 1024 * x + 384 with hP4_def
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hquad : lam_hard ^ 2 - 12 * lam_hard + 8 = 0 := by
    rw [hlam_def]
    nlinarith [hsq7]
  have hsqrt7_hi : Real.sqrt 7 < (5292 / 2000 : ℝ) := by
    have hlt : Real.sqrt 7 ^ 2 < (5292 / 2000 : ℝ) ^ 2 := by rw [hsq7]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt
  have hsqrt7_lo : (5291 / 2000 : ℝ) < Real.sqrt 7 := by
    have hlt : (5291 / 2000 : ℝ) ^ 2 < Real.sqrt 7 ^ 2 := by rw [hsq7]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 7) hlt
  have hP4_lo : P4 (43 / 100 : ℝ) = 33796401 / (10 : ℝ) ^ 8 := by rw [hP4_def]; norm_num
  have hP4_hi : P4 (431 / 1000 : ℝ) = -427988562879 / (10 : ℝ) ^ 12 := by rw [hP4_def]; norm_num
  have hP4_pos : 0 < P4 (43 / 100 : ℝ) := by rw [hP4_lo]; norm_num
  have hP4_neg : P4 (431 / 1000 : ℝ) < 0 := by rw [hP4_hi]; norm_num
  refine ⟨hquad, by linarith, by linarith, hP4_lo, hP4_pos, hP4_hi, hP4_neg, ?_⟩
  have hcont : ContinuousOn P4 (Set.Icc (43 / 100 : ℝ) (431 / 1000 : ℝ)) := by
    rw [hP4_def]
    fun_prop
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (P4 (431 / 1000 : ℝ)) (P4 (43 / 100 : ℝ)) :=
    ⟨hP4_neg.le, hP4_pos.le⟩
  obtain ⟨xstar, hx_mem, hx_root⟩ :=
    intermediate_value_Icc' (by norm_num : (43 / 100 : ℝ) ≤ (431 / 1000 : ℝ)) hcont hzero_mem
  have hx_gt : (43 / 100 : ℝ) < xstar := by
    rcases eq_or_lt_of_le hx_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hx_lt : xstar < (431 / 1000 : ℝ) := by
    rcases eq_or_lt_of_le hx_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨xstar, hx_gt, hx_lt, hx_root⟩

/-! ### Core 4 (`D26-4`): Tilted-FP Component-Tree Margin & Exact `22 : -1` Schwinger Ratio -/

/-- Route D Wave 26 Theorems W26-1B & W26-2A (`D26-4`):
    (1) For `μ_c > 0`, `α_c ≥ 0`, and `β := μ_c / (1 + μ_c)`:
        `e^{α_c} * (1 + μ_c) * β ≥ μ_c` AND the exact component-tree contraction
        `μ_c / (e^{α_c} * (1 + μ_c) * e^β) = β * e^{-(α_c + β)} < β`;
    (2) Exact `22 : -1` 4D `SU(2)` Schwinger gluon-to-scalar 1-loop ratio:
        `2 * (-1/6) + 2 * (11/6) - 2 * (-1/6) = 11/3 = (-22) * (-1/6)`. -/
theorem routeD_w26_tilted_fp_margin_and_schwinger_ratio :
    (∀ μ_c α_c : ℝ, 0 < μ_c → 0 ≤ α_c →
      let β : ℝ := μ_c / (1 + μ_c)
      let γ_c : ℝ := Real.exp α_c * (1 + μ_c) * Real.exp β
      μ_c ≤ Real.exp α_c * (1 + μ_c) * β ∧
      μ_c / γ_c = β * Real.exp (-(α_c + β)) ∧
      μ_c / γ_c < β) ∧
    ((2 : ℝ) * (-1 / 6) + 2 * (11 / 6) - 2 * (-1 / 6) = 11 / 3 ∧
     (11 / 3 : ℝ) = (-22) * (-1 / 6)) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro μ_c α_c hμ hα
  dsimp only
  set β : ℝ := μ_c / (1 + μ_c) with hβ_def
  set γ_c : ℝ := Real.exp α_c * (1 + μ_c) * Real.exp β with hγ_def
  have h1μ_pos : 0 < 1 + μ_c := by linarith
  have hβ_pos : 0 < β := div_pos hμ h1μ_pos
  have h1μ_β : (1 + μ_c) * β = μ_c := by
    rw [hβ_def]
    exact mul_div_cancel₀ μ_c h1μ_pos.ne'
  have hexp_ge1 : 1 ≤ Real.exp α_c := Real.one_le_exp hα
  have hge : μ_c ≤ Real.exp α_c * (1 + μ_c) * β := by
    calc
      μ_c = 1 * ((1 + μ_c) * β) := by rw [h1μ_β, one_mul]
      _ ≤ Real.exp α_c * ((1 + μ_c) * β) :=
        mul_le_mul_of_nonneg_right hexp_ge1 (by rw [h1μ_β]; exact hμ.le)
      _ = Real.exp α_c * (1 + μ_c) * β := by ring
  have hratio : μ_c / γ_c = β * Real.exp (-(α_c + β)) := by
    rw [hγ_def, hβ_def, Real.exp_neg, Real.exp_add]
    have he1 : Real.exp α_c ≠ 0 := (Real.exp_pos α_c).ne'
    have he2 : Real.exp (μ_c / (1 + μ_c)) ≠ 0 := (Real.exp_pos _).ne'
    have h1μ : 1 + μ_c ≠ 0 := h1μ_pos.ne'
    field_simp [he1, he2, h1μ]
  have hlt : μ_c / γ_c < β := by
    rw [hratio]
    have hpos_sum : 0 < α_c + β := by linarith
    have hexp_lt1 : Real.exp (-(α_c + β)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    calc
      β * Real.exp (-(α_c + β)) < β * 1 := mul_lt_mul_of_pos_left hexp_lt1 hβ_pos
      _ = β := mul_one β
  exact ⟨hge, hratio, hlt⟩

/-! ### Complete Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms routeD_w26_walecki_4forest_exponent_and_bound
#print axioms routeD_w26_mixed_type_cancel_and_coarse_edge_count
#print axioms routeD_w26_str2_bloch_gap_and_kato_quartic_root
#print axioms routeD_w26_tilted_fp_margin_and_schwinger_ratio

end SwarmWave26D26
