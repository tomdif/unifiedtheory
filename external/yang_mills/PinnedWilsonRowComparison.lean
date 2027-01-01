import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Scalar comparisons used by the weighted pinned Wilson box estimates.
The Wilson measure and its Gaussian comparison are treated in the
accompanying analytic derivation. -/
namespace PinnedWilsonRowComparison

theorem finite_row_margin (L : ℝ) (hL : 0 < L) :
    L * (L + 2) / 2 * (Real.sin (Real.pi / (2 * (L + 1)))) ^ 2
      < Real.pi ^ 2 / 8 := by
  let x := Real.pi / (2 * (L + 1))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsin : |Real.sin x| ≤ x := by
    simpa [abs_of_nonneg hx] using Real.abs_sin_sub_sin_le x 0
  have hsquare : (Real.sin x) ^ 2 ≤ x ^ 2 := by
    calc
      (Real.sin x) ^ 2 = |Real.sin x| ^ 2 := (sq_abs _).symm
      _ ≤ x ^ 2 := by gcongr
  calc
    _ ≤ L * (L + 2) / 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ < Real.pi ^ 2 / 8 := by
      dsimp [x]
      field_simp
      nlinarith only [sq_pos_of_pos Real.pi_pos]

theorem row_below_threshold : Real.pi ^ 2 / 8 < (5 / 4 : ℝ) := by
  have h : Real.pi ^ 2 < (3.15 : ℝ)^2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
  nlinarith only [h]

theorem tilted_product_factor (k p t : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    1 - 2*k*t^2 + k*(Real.sqrt p+t)^2 ≤ 1 + 2*p*k := by
  have h : 0 ≤ k*(t-Real.sqrt p)^2 := by positivity
  nlinarith [Real.sq_sqrt hp]

theorem centering_heat_estimate (A heat normSq vacuumSq : ℝ)
    (hA : A ≤ 1) (hv : 0 ≤ vacuumSq) (h : heat ≤ A * normSq) :
    heat - vacuumSq ≤ A * (normSq - vacuumSq) := by
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hA) hv]

end PinnedWilsonRowComparison
