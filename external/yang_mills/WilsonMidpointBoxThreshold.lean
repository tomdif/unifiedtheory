import Mathlib.Tactic

/-! Layer sums and the finite upper threshold for the four-dimensional
midpoint box comparison. R counts original lattice spacings. -/

namespace WilsonMidpointBox

def layerSum (R p : ℕ) : ℝ := ∑ j ∈ Finset.range R, (2 * ((j : ℝ) + 1))^p

private theorem next_layer (R p : ℕ) :
    layerSum (R + 1) p = layerSum R p + (2 * ((R : ℝ) + 1))^p := by
  simp [layerSum, Finset.sum_range_succ]

private theorem layers_two (R : ℕ) :
    layerSum R 2 = 4 * R * (R + 1 : ℝ) * (2 * R + 1) / 6 := by
  induction R with
  | zero => simp [layerSum]
  | succ n ih => rw [next_layer, ih]; push_cast; ring

private theorem layers_three (R : ℕ) :
    layerSum R 3 = 2 * (R : ℝ)^2 * (R + 1)^2 := by
  induction R with
  | zero => simp [layerSum]
  | succ n ih => rw [next_layer, ih]; push_cast; ring

private theorem layers_four (R : ℕ) :
    layerSum R 4 = 16 * R * (R + 1 : ℝ) * (2 * R + 1) * (3 * R^2 + 3 * R - 1) / 30 := by
  induction R with
  | zero => simp [layerSum]
  | succ n ih => rw [next_layer, ih]; push_cast; ring

/-- The exact unused margin in the estimate R² W/S₁ < 15 before dividing
by twice the fourth-power layer sum. -/
theorem midpoint_margin (R : ℕ) :
    30 * layerSum R 4 - R * (48 * layerSum R 3 - 12 * layerSum R 2) =
      8 * R * (R + 1 : ℝ) * (8 * R^2 + 3 * R - 2) := by
  rw [layers_two, layers_three, layers_four]
  ring

theorem scaled_midpoint_threshold_lt (R : ℕ) (hR : 1 ≤ R) :
    R * (48 * layerSum R 3 - 12 * layerSum R 2) / (2 * layerSum R 4) < 15 := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpos : 0 < (R : ℝ) := by linarith
  have hc : 0 < 3 * (R : ℝ)^2 + 3 * R - 1 := by nlinarith [sq_nonneg (R : ℝ)]
  have hd : 0 < 2 * layerSum R 4 := by rw [layers_four]; positivity
  have hm : 0 < 8 * (R : ℝ)^2 + 3 * R - 2 := by nlinarith [sq_nonneg (R : ℝ)]
  have he := midpoint_margin R
  have : 0 < 8 * (R : ℝ) * (R + 1) * (8 * R^2 + 3 * R - 2) := by positivity
  apply (div_lt_iff₀ hd).mpr
  linarith

end WilsonMidpointBox
