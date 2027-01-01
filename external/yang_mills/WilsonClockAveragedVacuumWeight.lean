import Mathlib

/-! Scalar clock estimate for the tagged two-window Wilson experiment in
PhysicalWilsonVacuumWeightFromNearbySeparatorWindows.txt. The measured
overlaps and vacuum weights enter through their finite-period inequalities. -/

namespace WilsonClockAveragedVacuumWeight

private theorem step_shortfall (oldInfo newInfo weight overlapSq : ℝ)
    (hdec : newInfo ≤ oldInfo) (hw : weight ≤ Real.exp (-newInfo))
    (hf : weight * Real.exp (-(oldInfo - newInfo)) ^ 2 ≤ overlapSq) :
    weight - overlapSq ≤ 2 * (Real.exp (-newInfo) - Real.exp (-oldInfo)) := by
  let z := Real.exp (-(oldInfo - newInfo))
  have hz : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hfac : Real.exp (-newInfo) * z = Real.exp (-oldInfo) := by
    dsimp [z]
    rw [← Real.exp_add]
    congr 1
    ring
  have hwstep := mul_le_mul_of_nonneg_right hw
    (sub_nonneg.mpr (show z^2 ≤ 1 by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz)]))
  have hlin := mul_le_mul_of_nonneg_left
    (show 1-z^2 ≤ 2*(1-z) by nlinarith [sq_nonneg (1-z)])
    (Real.exp_pos (-newInfo)).le
  change weight * z^2 ≤ overlapSq at hf
  nlinarith

/-- The total lost weight on a sweep is at most two, regardless of the
number of clocks or the starting information. -/
theorem total_shortfall_le_two (k : ℕ) (info weight overlapSq : ℕ → ℝ)
    (hfinal : 0 ≤ info k)
    (hdec : ∀ i < k, info (i+1) ≤ info i)
    (hw : ∀ i < k, weight i ≤ Real.exp (-info (i+1)))
    (hf : ∀ i < k, weight i * Real.exp (-(info i-info (i+1)))^2 ≤ overlapSq i) :
    ∑ i ∈ Finset.range k, (weight i - overlapSq i) ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range k,
          2 * (Real.exp (-info (i+1)) - Real.exp (-info i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact step_shortfall _ _ _ _ (hdec i (Finset.mem_range.mp hi))
        (hw i (Finset.mem_range.mp hi)) (hf i (Finset.mem_range.mp hi))
    _ = 2 * (Real.exp (-info k) - Real.exp (-info 0)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => Real.exp (-info i))]
    _ ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hfinal), Real.exp_pos (-info 0)]

/-- A measured squared overlap dominating the mean of the individual
squared overlaps estimates the mean vacuum weight from below. -/
theorem tagged_overlap_lower (k : ℕ) (hk : 0 < k) (info weight overlapSq : ℕ → ℝ)
    (taggedSq : ℝ) (hfinal : 0 ≤ info k)
    (hdec : ∀ i < k, info (i+1) ≤ info i)
    (hw : ∀ i < k, weight i ≤ Real.exp (-info (i+1)))
    (hf : ∀ i < k, weight i * Real.exp (-(info i-info (i+1)))^2 ≤ overlapSq i)
    (htag : (∑ i ∈ Finset.range k, overlapSq i) / (k : ℝ) ≤ taggedSq) :
    (∑ i ∈ Finset.range k, weight i) / (k : ℝ) - 2 / (k : ℝ) ≤ taggedSq := by
  have h := total_shortfall_le_two k info weight overlapSq hfinal hdec hw hf
  rw [Finset.sum_sub_distrib] at h
  rw [← sub_div]
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans htag

#print axioms tagged_overlap_lower

end WilsonClockAveragedVacuumWeight
