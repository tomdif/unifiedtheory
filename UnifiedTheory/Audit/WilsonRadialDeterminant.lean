import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar checks for WILSON_RADIAL_DETERMINANT.
No operator identities or lattice integrals are assumed formalized here. -/

namespace UnifiedTheory.Audit.WilsonRadialDeterminant

theorem radial_parameter :
    (1/20 : ℝ)^2 / (1+(1/20 : ℝ)^2) = 1/401 := by norm_num

theorem radial_square (r t c : ℝ) (ht : 0 < t) (hr : 0 < r)
    (h : r^2 * (c+(1-c)*t^2) = t^2) :
    (1/r-1)*(1/r+1) = c*(1/t^2-1) := by
  field_simp
  nlinarith [h]

theorem fourth_power_loss (z : ℝ) (hu : z ≤ 1/2) :
    1 - (1-z)^4 ≤ 4*z*(1-z) := by
  have hh : 0 ≤ 2-4*z+z^2 := by nlinarith [sq_nonneg z]
  nlinarith [mul_nonneg (sq_nonneg z) hh]

theorem alias_pair_square (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    (1-z)^2 + z^2 ≤ (1+(1-z)^2)/2 := by nlinarith

theorem alias_pair_cube (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    (1-z)^3 + z^3 ≤ (1+(1-z)^3)/2 := by
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1/2-z by linarith)]

theorem alias_product (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    ((1+x)/2)*((1+y)/2) ≤ (1+x*y)/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem principal_product (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    1 - x*y ≤ 1-x + (1-y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem temporal_residual (delta v : ℝ)
    (dl : -1/4 ≤ delta) (du : delta ≤ 1/8)
    (vl : -(1/4)*(1/12) ≤ v) (vu : v ≤ (1/4)*(5/12)) :
    -1/12 ≤ 3/16 + delta + v ∧ 3/16 + delta + v ≤ 5/12 := by
  constructor <;> linarith

theorem spatial_residual (delta v : ℝ)
    (dl : -1/4 ≤ delta) (du : delta ≤ 1/8)
    (vl : -(1/2)*(1/3) ≤ v) (vu : v ≤ (1/2)*(5/12)) :
    -1/3 ≤ 1/12 + delta + v ∧ 1/12 + delta + v ≤ 5/12 := by
  constructor <;> linarith

theorem temporal_tail (h : ℝ) (hu : h ≤ (3/16)*(64/63)) :
    3/16 + h/64 ≤ (3/16)*(64/63) := by linarith

theorem spatial_tail (h : ℝ) (hu : h ≤ (1/12)*(32/31)) :
    1/12 + h/32 ≤ (1/12)*(32/31) := by linarith

theorem precision_error : (12:ℝ)^2 * (5/12) = 60 := by norm_num

theorem trace_budget :
    (3:ℝ)/32 * (60*(3/16)*(64/63)+2*(32/31)) < 7/5 ∧
    (3:ℝ)/32 * (60*2*(1/12)*(32/31)+2*(32/31)) < 7/5 := by
  constructor <;> norm_num

theorem common_margin (s t : ℝ) (hs : 678690/10^7 ≤ s) (ht : t ≤ 670289/10^7) :
    8401/10^7 ≤ s-t := by linarith

theorem regularized_margin (s t : ℝ) (hs : 678690/10^7 ≤ s) (ht : t ≤ 670289/10^7) :
    1/500000 < (s-t)/401 := by linarith

end UnifiedTheory.Audit.WilsonRadialDeterminant
