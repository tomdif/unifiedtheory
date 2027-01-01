import Mathlib.Tactic

/-! Reduced characteristic coefficients on the flat xy shear.
The companion tensor script extracts the Gram matrices from the full strain operators. -/
namespace KFTensorShearCone

noncomputable def plusSpeedSq (t : ℝ) := 1 + 2 * t^4 / 9
noncomputable def crossSpeedSq (t : ℝ) := (1 - 2 * t^2 / 3)^2 * (1 + 4 * t^2 / 3 + 4 * t^4 / 3)

theorem exactSplit (t : ℝ) :
    plusSpeedSq t - crossSpeedSq t = 2*t^4/27 * (3 + 16*t^2 - 8*t^4) := by
  unfold plusSpeedSq crossSpeedSq
  ring

theorem physicalSplit {t : ℝ} (hn : t ≠ 0) (hs : t^2 < 1) :
    crossSpeedSq t < plusSpeedSq t := by
  have hp : 0 < t^2 := sq_pos_of_ne_zero hn
  have hprod : 0 < t^2 * (1-t^2) := mul_pos hp (sub_pos.mpr hs)
  have hpos : 0 < 3 + 16*t^2 - 8*t^4 := by nlinarith
  have hg : 0 < 2*t^4/27 * (3 + 16*t^2 - 8*t^4) := by positivity
  linarith [exactSplit t]

theorem crossKineticPositive {t : ℝ} (hs : t^2 < 1) : 0 < (1 - 2*t^2/3)^2 := by
  have h : 0 < 1 - 2*t^2/3 := by linarith
  positivity

open scoped BigOperators

abbrev Jet := Fin 3 → Fin 3 → Fin 3 → ℝ
noncomputable def connection (d : Jet) (k i j : Fin 3) :=
  (d i k j + d j k i - d k i j) / 2

/-- The boundary-term adjustment is positive in every symmetric derivative
direction at zero strain, even before imposing transversality on the jet. -/
theorem flatCurvatureGram (d : Jet) (h : ∀ a i j, d a i j = d a j i) :
    -(∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, connection d k i l * connection d l i k)
      + (1/2 : ℝ) * (∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, d l i k * d k i l) =
      (1/4 : ℝ) * (∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (d i k l)^2) := by
  simp only [connection, Fin.sum_univ_three, Fin.isValue]
  simp only [h 0 1 0, h 0 2 0, h 0 2 1, h 1 1 0, h 1 2 0, h 1 2 1,
    h 2 1 0, h 2 2 0, h 2 2 1]
  ring

end KFTensorShearCone
