import Mathlib

/-! Two inequalities for the signed Wilson thermal contrast. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonClockShape

open scoped BigOperators

/-- After squaring and clearing positive denominators, the rectangular
determinant shape has a strictly positive midpoint contrast. Here each
oscillator has weights (x = e^{-rγ/2}) and (y = e^{-sγ/2}). -/
theorem strict_shape_midpoint {ι : Type*} (modes : Finset ι)
    (x y : ι → ℝ) (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    (hx : ∀ i ∈ modes, x i ∈ Set.Ico 0 1)
    (hy : ∀ i ∈ modes, y i ∈ Set.Ico 0 1) :
    (r * s) ^ 9 * (∏ i ∈ modes, ((1 - x i ^ 2) * (1 - y i ^ 2)) ^ 12) <
    ((r + s) / 2) ^ 18 * (∏ i ∈ modes, (1 - x i * y i) ^ 24) := by
  have factor (i : ι) (hi : i ∈ modes) :
      0 ≤ (1 - x i ^ 2) * (1 - y i ^ 2) := by
    apply mul_nonneg <;> rw [sub_nonneg, sq]
    · exact (mul_lt_one_of_nonneg_of_lt_one_left (hx i hi).1 (hx i hi).2
        (hx i hi).2.le).le
    · exact (mul_lt_one_of_nonneg_of_lt_one_left (hy i hi).1 (hy i hi).2
        (hy i hi).2.le).le
  have prod_bound :
      (∏ i ∈ modes, ((1 - x i ^ 2) * (1 - y i ^ 2)) ^ 12) ≤
      ∏ i ∈ modes, (1 - x i * y i) ^ 24 := by
    apply Finset.prod_le_prod (fun i hi => pow_nonneg (factor i hi) 12)
    intro i hi
    have h : (1 - x i ^ 2) * (1 - y i ^ 2) ≤ (1 - x i * y i) ^ 2 := by
      nlinarith [sq_nonneg (x i - y i)]
    simpa only [← pow_mul] using pow_le_pow_left₀ (factor i hi) h 12
  have prod_positive : 0 < ∏ i ∈ modes, (1 - x i * y i) ^ 24 := by
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left
      (hx i hi).1 (hx i hi).2 (hy i hi).2.le)) 24
  have htime : r * s < ((r + s) / 2) ^ 2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hrs)]
  have hrs_pos : 0 < r * s := mul_pos hr (hr.trans hrs)
  have strict_time : (r * s) ^ 9 < ((r + s) / 2) ^ 18 := by
    simpa only [← pow_mul] using pow_lt_pow_left₀ htime hrs_pos.le (by decide : 9 ≠ 0)
  exact (mul_le_mul_of_nonneg_left prod_bound (pow_nonneg hrs_pos.le 9)).trans_lt
    (mul_lt_mul_of_pos_right strict_time prod_positive)

/-- The exponential bound using convex interpolation of the centered log
partition at the complementary time and a directional pressure bound. -/
theorem signed_contrast_of_pressure (u P gu gc gh δ : ℝ)
    (hu : 0 < u) (huP : u < P) (hhalf : 0 ≤ gh)
    (hcomp : (P - u) * gc ≤ u * gu)
    (hpressure : gu ≤ (P / u) ^ 3 * δ) :
    Real.exp (gu + gc) - Real.exp (2 * gh) ≤
    Real.exp (P / (P - u) * (P / u) ^ 3 * δ) - 1 := by
  have hdiff : 0 < P - u := sub_pos.mpr huP
  have hsum : gu + gc ≤ P / (P - u) * gu := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdiff]
    nlinarith
  have hupper := mul_le_mul_of_nonneg_left hpressure
    (div_nonneg (hu.trans huP).le hdiff.le)
  have he := Real.exp_le_exp.mpr (hsum.trans (by simpa only [mul_assoc] using hupper))
  have hh : 1 ≤ Real.exp (2 * gh) := Real.one_le_exp (by positivity)
  simpa only [mul_assoc] using sub_le_sub he hh

end UnifiedTheory.Clay.YangMills.WilsonClockShape
