import Mathlib

/-! Algebraic identities used in the Wilson cut disagreement and susceptibility. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.BinaryCutResponse

/-- The two unequal-outcome effects for sequential projective measurements.
No commutation of the projections is needed. -/
theorem mismatch_effect {R : Type*} [Ring R] (p q : R) (hp : p * p = p) :
    4 * (p * (1 - q) * p + (1 - p) * q * (1 - p)) =
      2 - ((2 * p - 1) * (2 * q - 1) + (2 * q - 1) * (2 * p - 1)) := by
  calc
    _ = 4 * (p * p + q - p * q - q * p) := by noncomm_ring
    _ = _ := by
      rw [hp]
      noncomm_ring
      norm_num

/-- Pairing the two ordered transitions in the finite Gibbs susceptibility.
The symmetric entry includes the logarithmic-mean factor and the squared
matrix element of the filtered observable. -/
theorem gibbs_pairing {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 < q i) (k : ι → ι → ℝ) (hs : ∀ i j, k i j = k j i) :
    (∑ i, ∑ j, 2 * q j / (q i + q j) * k i j) = ∑ i, ∑ j, k i j := by
  let w (i j : ι) := 2 * q j / (q i + q j) * k i j
  have pair (i j : ι) : w i j + w j i = 2 * k i j := by
    dsimp [w]
    rw [← hs i j, add_comm (q j) (q i)]
    field_simp [ne_of_gt (add_pos (hq i) (hq j))]
    ring
  have flip : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := Finset.sum_comm
  have both : (∑ i, ∑ j, w i j) + (∑ i, ∑ j, w j i) = 2 * ∑ i, ∑ j, k i j := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, pair]
  rw [flip] at both
  change (∑ i, ∑ j, w i j) = _
  linarith

/-- A cutoff-independent inverse-energy estimate before dividing by the
norm of a time-difference source. -/
theorem time_difference_price (x : ℝ) (hx : 0 < x) :
    (1 - Real.exp (-x)) ^ 2 / x ≤ 1 := by
  have h₁ : 0 ≤ 1 - Real.exp (-x) := by
    have h := Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)
    linarith
  have h₂ : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h₃ : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
  apply (div_le_iff₀ hx).2
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₃)]

end UnifiedTheory.Clay.YangMills.BinaryCutResponse
