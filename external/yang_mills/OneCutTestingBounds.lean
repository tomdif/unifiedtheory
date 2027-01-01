import Mathlib

/-! Finite spectral sums used in the Wilson single-cut testing bounds. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.OneCutTestingBounds

open scoped BigOperators

variable {ι : Type*}

/-- The diagonal part of the collision trace bounds the positive exponential
moment of the far relative spectral distribution. -/
theorem collision_diagonal (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, Real.sqrt (w i) * (w i * d i)) ^ 2 ≤
      ∑ i ∈ s, (w i * d i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => w i * d i)
  simpa [Real.sq_sqrt, hw, hsum] using h

/-- A finite likelihood window. Miss and hit are absolute amplitudes
of the rejected and accepted parts of a tested eigenvector. -/
theorem likelihood_window (s : Finset ι) (weight thermal miss hit : ι → ℝ)
    (R eps : ℝ) (heps : 0 < eps) (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hwindow : ∀ i ∈ s, weight i ≤ R * thermal i) :
    ∑ i ∈ s, weight i * (miss i + hit i) ^ 2 ≤
      (1 + eps) * (∑ i ∈ s, weight i * miss i ^ 2) +
      ((1 + eps⁻¹) * R) * (∑ i ∈ s, thermal i * hit i ^ 2) := by
  have young (a b : ℝ) :
      (a+b)^2 ≤ (1+eps)*a^2 + (1+eps⁻¹)*b^2 := by
    calc
      _ ≤ (a+b)^2 + (eps*a-b)^2/eps :=
        le_add_of_nonneg_right (div_nonneg (sq_nonneg _) heps.le)
      _ = _ := by field_simp; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ weight i * ((1+eps)*miss i^2 + (1+eps⁻¹)*hit i^2) :=
      mul_le_mul_of_nonneg_left (young _ _) (hw i hi)
    _ = (1+eps)*(weight i*miss i^2) + weight i*((1+eps⁻¹)*hit i^2) := by ring
    _ ≤ (1+eps)*(weight i*miss i^2) + (R*thermal i)*((1+eps⁻¹)*hit i^2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hwindow i hi)
        (show 0 ≤ (1+eps⁻¹)*hit i^2 by positivity))
    _ = _ := by ring

end UnifiedTheory.Clay.YangMills.OneCutTestingBounds
