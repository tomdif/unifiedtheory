import Mathlib

/-! Finite spectral and conditioning inequalities for straight Wilson
transport and its centered source matrix elements. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.BlockedHolonomySourceBounds

open scoped BigOperators

/-- Log concavity gives a common per-spin attenuation after the
trivial representation has been divided out. -/
theorem spin_attenuation (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (hl : ∀ k, a (k + 2) * a k ≤ a (k + 1) ^ 2) (n : ℕ) :
    a (n + 1) ≤ a 1 * (a 2 / a 1) ^ n := by
  have hr (k : ℕ) : a (k + 2) / a (k + 1) ≤ a 2 / a 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply le_trans _ ih
      apply (div_le_div_iff₀ (ha _) (ha _)).2
      simpa [pow_two, Nat.add_assoc, mul_comm] using hl (k + 1)
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a (n + 1 + 1) ≤ a (n + 1) * (a 2 / a 1) := by
        simpa [mul_comm] using (div_le_iff₀ (ha (n + 1))).1 (hr n)
      _ ≤ (a 1 * (a 2 / a 1) ^ n) * (a 2 / a 1) :=
        mul_le_mul_of_nonneg_right ih (le_of_lt (div_pos (ha _) (ha _)))
      _ = _ := by rw [pow_succ]; ring

variable {ι : Type*} [Fintype ι]

/-- The expectation of a centered complex source tested against
a near-constant conditional density costs its absolute first moment. -/
theorem centered_density_bound (p k : ι → ℝ) (F : ι → ℂ) (eps : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i, |k i - 1| ≤ eps)
    (hc : ∑ i, p i • F i = 0) :
    ‖∑ i, (p i * k i) • F i‖ ≤ eps * ∑ i, p i * ‖F i‖ := by
  have hdiff : (∑ i, (p i * (k i - 1)) • F i) =
      ∑ i, (p i * k i) • F i := by
    simp only [mul_sub, mul_one, sub_smul, Finset.sum_sub_distrib, hc, sub_zero]
  rw [← hdiff, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hk i) (hp i)) (norm_nonneg (F i))
  linarith

/-- The four-term reflected smearing error may be large near coordinate
ties provided the absolute Riemann weight of their strip tends to zero. -/
theorem smearing_error_with_ties (bad : Finset ι) (w err : ι → ℂ)
    (eps cap : ℝ) (heps : 0 ≤ eps)
    (hgood : ∀ i ∉ bad, ‖err i‖ ≤ eps)
    (hbad : ∀ i ∈ bad, ‖err i‖ ≤ cap) :
    ‖∑ i, w i * err i‖ ≤ eps * ∑ i, ‖w i‖ + cap * ∑ i ∈ bad, ‖w i‖ := by
  classical
  calc
    ‖∑ i, w i * err i‖ ≤ ∑ i, ‖w i * err i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (eps * ‖w i‖ + if i ∈ bad then cap * ‖w i‖ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_comm ‖w i‖]
      by_cases hi : i ∈ bad
      · simp only [if_pos hi]
        exact (mul_le_mul_of_nonneg_right (hbad i hi) (norm_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg heps (norm_nonneg _)))
      · simpa only [if_neg hi, add_zero] using
          mul_le_mul_of_nonneg_right (hgood i hi) (norm_nonneg (w i))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      simp

/-- Opposite time translations control the absolute transfer energy difference. -/
theorem buffered_energy_bound (w energy : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : ℝ) (hs : 0 ≤ s) :
    s * ∑ i, |energy i| * w i ≤
      ∑ i, (Real.exp (s * energy i) + Real.exp (-(s * energy i))) * w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hscale : s * |energy i| = |s * energy i| := by rw [abs_mul, abs_of_nonneg hs]
  rw [← mul_assoc, hscale]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  by_cases h : 0 ≤ s * energy i
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp (s * energy i), Real.exp_pos (-(s * energy i))]
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith [Real.add_one_le_exp (-(s * energy i)), Real.exp_pos (s * energy i)]

end UnifiedTheory.Clay.YangMills.BlockedHolonomySourceBounds
