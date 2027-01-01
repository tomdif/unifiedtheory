/-
Polynomial filters and scalar bounds in WILSON_BAND_UPPER.md.
The transfer construction and limiting Fourier estimates are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Audit.WilsonBandUpper

theorem cut_filter (u : ℝ) :
    1 - 4 / 3 * u + 1 / 3 * (2 * u ^ 2 - 1) =
      2 / 3 * (1 - u) ^ 2 := by ring

theorem slab_filter (u : ℝ) :
    u - 8 / 5 * (2 * u ^ 2 - 1) + 3 / 5 * (4 * u ^ 3 - 3 * u) =
      (1 - u) ^ 2 * (12 * u + 8) / 5 := by ring

theorem cut_fourth {u z : ℝ} (hlo : u ≤ 1) (hi : 1 - u ≤ z ^ 2 / 2) :
    2 / 3 * (1 - u) ^ 2 ≤ z ^ 4 / 6 := by
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr hlo) hi 2]

theorem slab_fourth {u z : ℝ} (hu : -1 ≤ u) (hlo : u ≤ 1)
    (hi : 1 - u ≤ z ^ 2 / 2) :
    |(1 - u) ^ 2 * (12 * u + 8) / 5| ≤ z ^ 4 := by
  have h := cut_fourth hlo hi
  have ha : |12 * u + 8| ≤ 20 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (1 - u))]

theorem time_filter (u b : ℝ) :
    1 - (1 + b) * u + b * u ^ 2 = (1 - u) * (1 - b * u) := by ring

theorem filter_lower {y b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1 - b) * y ≤ (1 + y) * ((1 - Real.exp (-y)) * (1 - b * Real.exp (-y))) := by
  have hu : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : (1 + y) * Real.exp (-y) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp y]
  have h₁ : y ≤ (1 + y) * (1 - Real.exp (-y)) := by linarith
  have h₂ : 1 - b ≤ 1 - b * Real.exp (-y) := by
    linarith [mul_le_mul_of_nonneg_left hu hb]
  rw [mul_comm (1-b), ← mul_assoc]
  exact mul_le_mul h₁ h₂ (sub_nonneg.mpr hb') (hy.trans h₁)

theorem parity_loss (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  linarith [sq_nonneg (x - y)]

theorem outer_integrand {y : ℝ} (hy : y ≠ 0) :
    (1 + y) ^ 2 / y ^ 4 = 1 / y ^ 2 + 2 / y ^ 3 + 1 / y ^ 4 := by
  field_simp
  ring

def densityConstant (t k d : ℝ) :=
    (8 * (1 + d) ^ 3 + 24 * k * (4 * t / (2718 / 1000)) ^ 4 *
      (1/d + 1/d^2 + 1/(3*d^3))) / (2 * (314 / 100)) ^ 3

theorem cut_constant :
    12 * densityConstant (1/3) (1/6) (1/3) / ((1 - 1/3) * (1/3)) < 26/5 := by
  norm_num [densityConstant]

theorem slab_constant :
    12 * 2 * densityConstant 1 1 (3/2) / ((1 - 3/5) * 1) < 64 := by
  norm_num [densityConstant]

end UnifiedTheory.Audit.WilsonBandUpper
