import Mathlib

/-! Scalar estimates for the occupation cost and a weak positive field
on the physical Wilson transfer. -/

namespace UnifiedTheory.Clay.YangMills.WilsonOccupationCostAndPressureTests

/-- Among the squared eigenfunction and its two interferences with the
vacuum, one density has total variation distance at least one third. -/
theorem occupation_witness {x d dPlus dMinus : ℝ} (h₁ : 1 - x ≤ d)
    (h₂ : x ≤ dPlus + dMinus) : 1/3 ≤ max d (max dPlus dMinus) := by
  have a := le_max_left d (max dPlus dMinus)
  have b := (le_max_left dPlus dMinus).trans (le_max_right d (max dPlus dMinus))
  have c := (le_max_right dPlus dMinus).trans (le_max_right d (max dPlus dMinus))
  linarith

/-- A spectral penalty dominates the linear occupation gain up to a
quadratic pressure cost. -/
theorem optimized_occupation_excess (t x γ : ℝ) (hγ : 0 < γ) :
    t*x - γ*x^2 ≤ t^2/(4*γ) := by
  apply (le_div_iff₀ (show 0 < 4*γ by positivity)).mpr
  nlinarith only [sq_nonneg (t-2*γ*x)]

/-- A weak field on a generic reflection-symmetric block may also
probe interior noise; the bound includes its cross term. -/
theorem optimized_slab_excess (t x γ : ℝ) (hγ : 0 < γ) (ht : t ≤ γ/2) :
    -γ*x^2 + t*(2*x+x^2) ≤ 2*t^2/γ := by
  apply (le_div_iff₀ hγ).mpr
  have hc : 0 ≤ (γ/2-t)*x^2*γ := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg x)) hγ.le
  nlinarith only [sq_nonneg (γ*x-2*t), hc]

/-- If the large-cap test is conditionally unlikely on at least half
the rows, many actual plaquette prices must be visible with positive
conditional probability. -/
theorem row_failure_mass {p : ℝ} (h : (3/4 : ℝ) ≤ p + (1-p)/2) :
    1/2 ≤ p := by linarith

end UnifiedTheory.Clay.YangMills.WilsonOccupationCostAndPressureTests
