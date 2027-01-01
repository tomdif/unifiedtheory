/-
Scalar bounds in the compact disk comparison. The kernel representation,
positivity and Rayleigh decomposition appear in FREE_SHAPE_BRIDGE.md.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.BridgeCap

theorem angular_bound (r : ℝ) (h : r ≤ 1+49/768) :
    (94/100)*r ≤ 1 := by linarith

theorem kernel_bound (r f : ℝ) (hr : 0 ≤ r) (h : r ≤ 1+49/768)
    (hf : f ≤ 16/9) : f*r ≤ 19/10 := by
  linarith [mul_le_mul_of_nonneg_right hf hr]

theorem second_order (c : ℝ) (hc : 1/2 ≤ c) (hu : c ≤ 1) :
    2*c^2-1 ≤ 1-3*(1-c) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]

theorem uniform_part (s w t : ℝ) (hw : 32/100 ≤ w) (ht : t ≤ 43/100)
    (hs : s ≤ w*t+(1-w)) (c : ℝ) (hc : 94/100 ≤ c) :
    s ≤ 1-3*(1-c) := by
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ w by linarith)]

theorem radius_gap {a b c : ℝ} (hc : c^2 ≤ 6/100) :
    (9/4)*(a+c*b)^2 ≤ 3*a^2+(55/100)*b^2 := by
  have h := mul_nonneg (show 0 ≤ 55/100-9*c^2 by linarith) (sq_nonneg b)
  linarith only [h,sq_nonneg (a-3*c*b)]

theorem spectral_compare {a b c d r t : ℝ}
    (hc : c^2 ≤ 6/100) (hu : d ≤ (a+c*b)^2)
    (h1 : 1-d ≤ r) (h2 : t ≤ 1-3*a^2-(55/100)*b^2) :
    t ≤ 1-9/4*(1-r) := by
  linarith [radius_gap (a:=a) (b:=b) hc]

theorem cap_order_zero {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ (69/100)^2) :
    4*x^2-1 < -(1/20) := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]

end UnifiedTheory.Audit.BridgeCap
