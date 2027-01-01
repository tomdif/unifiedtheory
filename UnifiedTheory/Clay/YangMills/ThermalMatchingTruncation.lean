import Mathlib

/-! Finite thermal error estimates for truncating both ends of a transition. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.ThermalMatchingTruncation

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A fractional matching has a row capacity and a separate column capacity.
The second capacity controls the cost of discarding inaccurate target levels. -/
theorem discarded_mass_le
    (w : ι → ι → ℝ) (p bad : ι → ℝ) (ratio cap : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hb : ∀ j, 0 ≤ bad j) (hr : 0 ≤ ratio)
    (hrow : ∀ j, ∑ i, w j i ≤ 1) (hcol : ∀ i, ∑ j, w j i ≤ cap)
    (hedge : ∀ j i, p j * w j i ≤ (ratio * p i) * w j i) :
    (∑ j, ∑ i, p j * w j i * (bad j + bad i)) ≤
      (1 + ratio * cap) * ∑ j, p j * bad j := by
  have rows : (∑ j, ∑ i, (p j * bad j) * w j i) ≤ ∑ j, p j * bad j := by
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (hrow j) (mul_nonneg (hp j) (hb j))
  have cols : (∑ j, ∑ i, (p j * w j i) * bad i) ≤
      (ratio * cap) * ∑ i, p i * bad i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ ∑ j, ((ratio * p i) * bad i) * w j i := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_right_comm (ratio * p i) (w j i) (bad i)] using
          mul_le_mul_of_nonneg_right (hedge j i) (hb i)
      _ = ((ratio * p i) * bad i) * ∑ j, w j i := by rw [Finset.mul_sum]
      _ ≤ ((ratio * p i) * bad i) * cap :=
        mul_le_mul_of_nonneg_left (hcol i) (mul_nonneg (mul_nonneg hr (hp i)) (hb i))
      _ = _ := by ring
  calc
    _ = (∑ j, ∑ i, (p j * bad j) * w j i) + ∑ j, ∑ i, (p j * w j i) * bad i := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith [add_le_add rows cols]

/-- The Gibbs mass of rows whose energy rises by more than u can be paid
from the total loss of the unnormalized partition function. -/
theorem bad_shift_mass (p h : ι → ℝ) (P u : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hh : ∀ j, 0 ≤ h j) (hP : 0 ≤ P) :
    (1 - Real.exp (-P * u)) * (∑ j, if u < h j then p j else 0) ≤
      ∑ j, p j * (1 - Real.exp (-P * h j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : u < h j
  · rw [if_pos hj, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hp j)
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj.le (neg_nonpos.mpr hP))
  · rw [if_neg hj, mul_zero]
    exact mul_nonneg (hp j) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP) (hh j))))

end UnifiedTheory.Clay.YangMills.ThermalMatchingTruncation
