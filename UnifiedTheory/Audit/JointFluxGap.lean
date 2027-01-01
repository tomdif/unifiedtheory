/-
Finite algebra for JOINT_FLUX_GAP.md. Projection, spectral calculus,
min-max and the operator norm bounds are written out in that note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.JointFluxGap

/-- Differences from the selected two-arm floor, in common log units. -/
theorem sector_costs (A C : ℝ) :
    -A - (-2*A+C) = A-C ∧ 0 - (-2*A+C) = 2*A-C := by
  constructor <;> ring

/-- Rayleigh test on the k=0 basis vector in the unit rotor. -/
theorem site_mass (e f p d : ℝ)
    (he : e < f) (hd : 2 * d < e + f)
    (hr : e * p + f * (1 - p) ≤ d) : 1 / 2 < p := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr h)]

theorem heat_exponent (gap gauge ringCost : ℝ)
    (h : gap ≤ 1 / 10) (h' : gauge ≤ 3 / 5) (h'' : ringCost ≤ 2) :
    gap + gauge + ringCost ≤ 3 := by linarith

theorem edge_lower (mass ov integral : ℝ) (hm : 1 / 2 ≤ mass)
    (ho : 2 / 3 ≤ ov) (hi : 3 / 10 ≤ integral) :
    1 / 10 ≤ mass * ov * integral := by
  have hm' : 0 ≤ mass := by linarith
  have ho' : 0 ≤ ov := by linarith
  have hp : 1 / 3 ≤ mass * ov := by
    nlinarith [mul_nonneg hm' (show 0 ≤ ov - 2 / 3 by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hm' ho') (show 0 ≤ integral - 3 / 10 by linarith)]

/-- Four reflection characters. The maximal eigenvalue of the effective
    second-order matrix is separated from all three other characters. -/
theorem four_signs (a b d : ℝ) (ha : 1 / 10 ≤ a) (hb : 1 / 10 ≤ b) :
    (d + a + b) - (d - a + b) ≥ 1 / 5 ∧
    (d + a + b) - (d + a - b) ≥ 1 / 5 ∧
    (d + a + b) - (d - a - b) ≥ 2 / 5 := by
  constructor
  · linarith
  constructor <;> linarith

theorem uniform_constants :
    (16 : ℝ)*(1 / 10000)^2 / (9 / 100 - 4 / 10000) = 1 / 560000 ∧
    (16 : ℝ)*(1 / 560000 + (4 / 10000 + 1 / 560000)^2 / (9 / 100 - 4 / 10000))
      / (9 / 100)^2 < 1 / 100 ∧
    ((4 / 10000 : ℝ) / (9 / 100 - 4 / 10000))^2 < 1 / 50000 := by
  norm_num

/-- Convert the two scaled error bars to a gap between actual levels. -/
theorem unique_gap (eps ground excited a b : ℝ)
    (he : 0 < eps) (hab : 1 / 5 ≤ a - b)
    (hg : ground ≤ -(eps ^ 2) * (a - 1 / 100))
    (hx : -(eps ^ 2) * (b + 1 / 100) ≤ excited) :
    0 < 9 / 50 * eps ^ 2 ∧ 9 / 50 * eps ^ 2 ≤ excited - ground := by
  refine ⟨by positivity, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hab (sq_nonneg eps)]

theorem selected_weight (p q : ℝ) (hn : p + q = 1) (hq : q < 1 / 50000) :
    49999 / 50000 < p := by linarith

end UnifiedTheory.Audit.JointFluxGap
