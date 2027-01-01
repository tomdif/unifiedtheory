import Mathlib

/-! Scalar risk comparisons for the calibrated two-wall quadratic packet.
The identification of these functions with Wilson risks is analytical. -/

namespace YangMillsMassGap.TwoWallShear

noncomputable def additiveRisk (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2)

noncomputable def jointRisk (x : ℝ) : ℝ := 1 - 4 * x ^ 2 / (1 + x) ^ 2

noncomputable def referenceRisk (x : ℝ) (m : ℕ) : ℝ :=
  jointRisk x + (6 + 4 * x ^ 2 + 6 * x ^ 4) / ((m : ℝ) * (1 + x) ^ 4)

theorem nonlinear_gain (x : ℝ) (hx : 0 ≤ x) :
    additiveRisk x - jointRisk x =
      2 * x ^ 2 * (1 - x) ^ 2 / ((1 + x) ^ 2 * (1 + x ^ 2)) := by
  unfold additiveRisk jointRisk
  field_simp
  ring

theorem gain_fraction_bound (x : ℝ) (hx : 0 ≤ x) :
    2 * x ^ 2 * (1 - x) / (1 + x) ^ 3 ≤ 2 / 27 := by
  apply (div_le_iff₀ (by positivity : 0 < (1 + x) ^ 3)).2
  nlinarith [mul_nonneg (sq_nonneg (2 * x - 1)) (show 0 ≤ 7 * x + 1 by positivity)]

theorem half_clock :
    additiveRisk (1 / 2) = 3 / 5 ∧ jointRisk (1 / 2) = 5 / 9 ∧
    (additiveRisk (1 / 2) - jointRisk (1 / 2)) / additiveRisk (1 / 2) = 2 / 27 := by
  norm_num [additiveRisk, jointRisk]

theorem finite_reference_threshold :
    referenceRisk (1 / 2) 33 < additiveRisk (1 / 2) ∧
    additiveRisk (1 / 2) ≤ referenceRisk (1 / 2) 32 := by
  norm_num [referenceRisk, jointRisk, additiveRisk]

end YangMillsMassGap.TwoWallShear

#print axioms YangMillsMassGap.TwoWallShear.nonlinear_gain
#print axioms YangMillsMassGap.TwoWallShear.gain_fraction_bound
#print axioms YangMillsMassGap.TwoWallShear.half_clock
#print axioms YangMillsMassGap.TwoWallShear.finite_reference_threshold
