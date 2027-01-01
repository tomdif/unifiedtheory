import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The scalar transfer bound for the causal filter
`(1-z)^2 exp(-c (1+z)/(1-z))`. Here `y` is the energy times the
preparation clock, and `n` is the ratio of the measurement and
preparation times. -/

namespace UnifiedTheory.Clay.YangMills.WilsonCausalHeatFilter

open Real

theorem cayley_lower {y : ℝ} (hy : 0 < y) :
    2 / y ≤ (1 + exp (-y)) / (1 - exp (-y)) := by
  let f : ℝ → ℝ := fun x => x - 2 + (x + 2) * exp (-x)
  have hd (x : ℝ) : HasDerivAt f (1 - (x + 1) * exp (-x)) x := by
    dsimp [f]
    convert (((hasDerivAt_id x).sub_const 2).add
      (((hasDerivAt_id x).add_const 2).mul (hasDerivAt_id x).neg.exp)) using 1
    simp
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd (fun x => by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    exact sub_nonneg.mpr h)
  have h := hm hy.le
  simp [f] at h
  have he : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  apply (div_le_div_iff₀ hy (sub_pos.mpr he)).mpr
  nlinarith

/-- The filtered autocorrelation kernel has a uniform square-root
exponential upper bound at every positive energy. -/
theorem filtered_heat_le {c n y : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hy : 0 < y) :
    (1 - exp (-y)) ^ 4 *
        exp (-n * y - 2 * c * ((1 + exp (-y)) / (1 - exp (-y)))) ≤
      exp (-4 * sqrt (c * n)) := by
  have he : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp : (1 - exp (-y)) ^ 4 ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith [exp_pos (-y)])
  have hamm : 4 * sqrt (c * n) ≤ n * y + 4 * c / y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (4 * sqrt (c * n)) ^ 2 = 4 * (n * y) * (4 * c / y) := by
        rw [mul_pow, sq_sqrt (mul_nonneg hc hn)]
        field_simp
      _ ≤ _ := by nlinarith only [sq_nonneg (n * y - 4 * c / y)]
  have hcay := mul_le_mul_of_nonneg_left (cayley_lower hy) (show 0 ≤ 2 * c by positivity)
  have heq : 2 * c * (2 / y) = 4 * c / y := by ring
  rw [heq] at hcay
  calc
    _ ≤ 1 * exp (-n * y - 2 * c * ((1 + exp (-y)) / (1 - exp (-y)))) :=
      mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ ≤ _ := by rw [one_mul, exp_le_exp]; linarith

end UnifiedTheory.Clay.YangMills.WilsonCausalHeatFilter
