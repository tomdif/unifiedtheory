import Mathlib

/-! Finite algebra for the rotated Wilson transfer and the seven measured
axial frequencies. Analytic and Wilson-measure hypotheses are in the
companion research notes. -/

namespace WilsonRotatedShearPoleAndSevenFrequencies

/-- At a zero of the unshifted Fourier covariance, a translated covariance
is strictly negative if every changed residue has a positive denominator
and at least one residue changes strictly. The unchanged rest pole may
have a negative denominator in this interval. -/
theorem translated_sum_negative_at_zero {ι : Type*} (s : Finset ι)
    (w c x : ι → ℝ) (y : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, c i ≤ 1)
    (side : ∀ i ∈ s, c i < 1 → 0 < x i + y)
    (someChange : ∃ i ∈ s, 0 < w i ∧ c i < 1)
    (zero : ∑ i ∈ s, w i / (x i + y) = 0) :
    ∑ i ∈ s, w i * c i / (x i + y) < 0 := by
  classical
  have nonneg (i : ι) (hi : i ∈ s) :
      0 ≤ w i * (1 - c i) / (x i + y) := by
    rcases lt_or_eq_of_le (hc i hi) with h | h
    · exact div_nonneg (mul_nonneg (hw i hi) (by linarith)) (side i hi h).le
    · simp [h]
  obtain ⟨j, hj, hwj, hcj⟩ := someChange
  have strict : 0 < w j * (1 - c j) / (x j + y) :=
    div_pos (mul_pos hwj (by linarith)) (side j hj hcj)
  have pos : 0 < ∑ i ∈ s, w i * (1 - c i) / (x i + y) :=
    Finset.sum_pos' nonneg ⟨j, hj, strict⟩
  have diff : (∑ i ∈ s, w i * (1 - c i) / (x i + y)) =
      (∑ i ∈ s, w i / (x i + y)) - ∑ i ∈ s, w i * c i / (x i + y) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- Even seven-point stencil on the first four even-response terms,
including the first non-polynomial term of the measured axial response. -/
theorem leading_even_difference (a b c d h : ℝ) :
    let f := fun x : ℝ => a + b*x^2 + c*x^4 + d*|x|^5
    f (-3*h) - 6*f (-2*h) + 15*f (-h) - 20*f 0 +
      15*f h - 6*f (2*h) + f (3*h) = 132 * d * |h|^5 := by
  dsimp
  simp only [abs_mul, abs_neg, abs_zero, neg_sq]
  norm_num
  ring

#print axioms translated_sum_negative_at_zero
#print axioms leading_even_difference

end WilsonRotatedShearPoleAndSevenFrequencies
