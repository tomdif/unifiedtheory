import Mathlib

namespace CornerLorentzFusion

/-- The signed differences used in the finite Lorentz Clebsch–Gordan sum. -/
def difference (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, k => f k
  | n+1, k => difference f n k - difference f n (k+1)

/-- The rising-factorial recurrence survives differencing, with a shifted denominator. -/
theorem difference_ratio (f : ℕ → ℂ) (a d : ℂ)
    (h : ∀ k : ℕ, (d+k)*f (k+1) = (a+k)*f k) (n k : ℕ) :
    (d+k+n)*difference f n (k+1) = (a+k)*difference f n k := by
  induction n generalizing k with
  | zero => simpa [difference] using h k
  | succ n ih =>
    have h₀ := ih k
    have h₁ := ih (k+1)
    simp only [Nat.cast_add, Nat.cast_one] at h₁
    simp only [difference, Nat.cast_succ]
    linear_combination h₀ - h₁

/-- Terminating Vandermonde identity for the gamma ratio, with all denominators cleared. -/
theorem terminated_gamma_ratio (f : ℕ → ℂ) (a d : ℂ)
    (h : ∀ k : ℕ, (d+k)*f (k+1) = (a+k)*f k) (n k : ℕ) :
    (∏ i ∈ Finset.range n, (d+k+i)) * difference f n k =
      (∏ i ∈ Finset.range n, (d-a+i)) * f k := by
  induction n with
  | zero => simp [difference]
  | succ n ih =>
    have hstep :
        (d+k+n)*difference f (n+1) k = (d-a+n)*difference f n k := by
      simp only [difference]
      linear_combination -difference_ratio f a d h n k
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc, hstep]
    linear_combination (d-a+n) * ih

/-- A highest aligned pair has more longitudinal boost variance than a sharp coarse spin. -/
theorem aligned_variance_excess (j β : ℝ) (hj : 0 < j) :
    (1+β^2)*(4*j+1)/(4*j+3) < 2*((1+β^2)*(2*j+1)/(2*j+3)) := by
  have h₁ : 0 < 4*j+3 := by linarith
  have h₂ : 0 < 2*j+3 := by linarith
  rw [show 2*((1+β^2)*(2*j+1)/(2*j+3)) = (2*(1+β^2)*(2*j+1))/(2*j+3) by ring]
  rw [div_lt_div_iff₀ h₁ h₂]
  have hz : 0 < (1+β^2)*(8*j^2+6*j+3) := by positivity
  linarith only [show 2*(1+β^2)*(2*j+1)*(4*j+3) -
    (1+β^2)*(4*j+1)*(2*j+3) = (1+β^2)*(8*j^2+6*j+3) by ring, hz]

#print axioms terminated_gamma_ratio
#print axioms aligned_variance_excess
end CornerLorentzFusion
