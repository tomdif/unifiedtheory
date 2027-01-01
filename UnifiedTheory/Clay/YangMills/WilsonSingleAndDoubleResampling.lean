import Mathlib

/-! The weighted ANOVA moment inequalities for single- and double-link
resampling. The components in the sums are the nonconstant components. -/

open scoped BigOperators

namespace UnifiedTheory.Clay.YangMills.WilsonSingleAndDoubleResampling

variable {ι : Type*}

/-- First and second resampling moments give a lower bound on total
variance without a bound on the number of active coordinates. -/
theorem resampling_moment_bound (s : Finset ι) (m v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, m i * v i)^2 ≤
      (∑ i ∈ s, v i) *
        ((∑ i ∈ s, m i * v i) + ∑ i ∈ s, m i * (m i-1) * v i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (v i)) (fun i => m i * Real.sqrt (v i))
  have h₁ : (∑ i ∈ s, Real.sqrt (v i) * (m i * Real.sqrt (v i))) =
      ∑ i ∈ s, m i * v i := by
    apply Finset.sum_congr rfl
    intro i hi
    nlinarith [Real.sq_sqrt (hv i hi), congrArg (m i * ·) (Real.sq_sqrt (hv i hi))]
  have h₂ : (∑ i ∈ s, Real.sqrt (v i)^2) = ∑ i ∈ s, v i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hv i hi))
  have h₃ : (∑ i ∈ s, (m i * Real.sqrt (v i))^2) =
      (∑ i ∈ s, m i * v i) + ∑ i ∈ s, m i * (m i-1) * v i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hv i hi)]
    ring
  rwa [h₁, h₂, h₃] at h

/-- Bounded interaction order gives the simpler linear estimate. -/
theorem bounded_order_resampling (s : Finset ι) (d : ℝ) (m v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∀ i ∈ s, m i ≤ d) :
    (∑ i ∈ s, m i * v i) ≤ d * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (hv i hi)

/-- A Bernoulli refresh sees between a fraction `t` and all of each
nonconstant product component, independently of its interaction order. -/
theorem random_refresh_variance (s : Finset ι) (t : ℝ) (order : ι → ℕ)
    (v : ι → ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∀ i ∈ s, 0 < order i) :
    t * ∑ i ∈ s, v i ≤ ∑ i ∈ s, (1 - (1-t)^(order i)) * v i ∧
    ∑ i ∈ s, (1 - (1-t)^(order i)) * v i ≤ ∑ i ∈ s, v i := by
  have h₀ : 0 ≤ 1-t := by linarith
  have h₁ : 1-t ≤ 1 := by linarith
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (hv i hi)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hm i hi).ne'
    rw [hk, pow_succ]
    have hk₁ : (1-t)^k ≤ 1 := pow_le_one₀ h₀ h₁
    have h := mul_le_mul_of_nonneg_right hk₁ h₀
    linarith
  · apply Finset.sum_le_sum
    intro i hi
    have h : 1 - (1-t)^(order i) ≤ 1 := by linarith [pow_nonneg h₀ (order i)]
    simpa using (mul_le_mul_of_nonneg_right h (hv i hi))

/-- Square completion for predicting a transfer eigenstate from its two neighbors. -/
theorem neighbor_prediction_error (r weight : ℝ) :
    1 - 4*weight*r + 2*weight^2*(1+r^2) =
      (1-r^2)/(1+r^2) + 2*(1+r^2)*(weight-r/(1+r^2))^2 := by
  have hr : 1+r^2 ≠ 0 := by positivity
  field_simp
  ring

/-- Dividing the neighbor prediction error by the long time-sum variance
produces a quadratic zero at transfer eigenvalue one. -/
theorem temporal_sum_variance_ratio (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    ((1-r^2)/(1+r^2)) / ((1+r)/(1-r)) = (1-r)^2/(1+r^2) := by
  have hp : 1+r ≠ 0 := by positivity
  have hm : 1-r ≠ 0 := by linarith
  have hs : 1+r^2 ≠ 0 := by positivity
  field_simp
  ring

end UnifiedTheory.Clay.YangMills.WilsonSingleAndDoubleResampling
