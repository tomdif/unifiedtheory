/-
  Growth margins and deductions for the weighted adjoint rotation.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRotationTransportBounds
open Finset
open scoped RealInnerProductSpace


theorem rotation_margin (m : ℝ) (hm : 1 ≤ m) :
    600*(5/100000)*(m+1)-m+(2*m+1)/10 ≤ -3*m/5 := by linarith

theorem termination_margin (m : ℝ) (hm : 1 ≤ m) :
    600*(5/100000)*(m+1)-m+(2*m+6)/10 ≤ -3*m/4+7/10 := by linarith

theorem inverse_weight (m r d : ℝ) (hm : 1 ≤ m)
    (hd : d*d = m*m+r*r) (hdm : m ≤ d) :
    1 ≤ (d-(m-1))^2 ∧ (d-(m-1))^2 ≤ 1+r*r := by
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hdm)]

theorem resolvent_comparison (x b : ℝ) (hx : 0 ≤ x) (hb : 0 < b) :
    (x/(x+6*b))^2 ≤ (14/6)*x/(x+14*b) := by
  have h : 0 < x+6*b := by positivity
  have k : 0 < x+14*b := by positivity
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos h) k]
  nlinarith [mul_nonneg hx (sq_nonneg b), mul_nonneg hb.le (sq_nonneg x),
    mul_nonneg hx (sq_nonneg x)]

theorem weighted_resolvent (P b G l h z e d : ℝ)
    (hb : 0 < b) (hsmall : -d*b*G - e ≤ h)
    (hm : l - (6+d)*b*G - e ≤ h)
    (hq : 0 ≤ (6*b)^2*P - 2*(6*b*G + h) + l)
    (hz : z = (6-2*d)*G) :
    z ≤ 36*b*P + 2*e/b := by
  rw [hz]
  apply (mul_le_mul_iff_of_pos_left hb).mp
  rw [mul_add, mul_div_cancel₀ _ hb.ne']
  nlinarith

theorem rotation_young (u v p : ℝ) :
    4*p*u*v ≤ 4*u^2 + p^2*v^2 := by
  nlinarith [sq_nonneg (2*u-p*v)]

theorem smoothed_charge (u v p e h : ℝ)
    (hx : 8*u^2 ≤ 4*p*u*v + h*v^2 + e) :
    4*u^2 ≤ (p^2+h)*v^2 + e := by
  nlinarith [rotation_young u v p]

theorem price_after_smoothing (u v p e h d r G P : ℝ)
    (hb : 0 ≤ p^2+h) (hr : 0 < r)
    (hx : 8*u^2 ≤ 4*p*u*v + h*v^2 + e)
    (hv : r*v^2 = G) (hs : G ≤ 6*P+d) :
    4*r*u^2 ≤ (p^2+h)*(6*P+d) + r*e := by
  have a := mul_le_mul_of_nonneg_left (smoothed_charge _ _ _ _ _ hx) hr.le
  have b := mul_le_mul_of_nonneg_left hs hb
  rw [← hv] at b
  nlinarith

theorem resolvent_loss (t c u v : ℝ)
    (ht : 0 < t) (hc : 0 ≤ c) (h : c ≤ u+v) :
    c^2 ≤ (1+t)*u^2 + (1+1/t)*v^2 := by
  have a : c^2 ≤ (u+v)^2 := by nlinarith
  apply a.trans
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [add_mul (_*_) (_*_) t]
  field_simp
  nlinarith [sq_nonneg (t*u-v)]

theorem leading_factor (b p t C A : ℝ)
    (hb : 0 < b) (hp : 0 < p) (h : 4*t*C ≤ p^2*(6*b*A)) :
    2*t/(3*p^2*b)*C ≤ A := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end UnifiedTheory.Audit.WilsonRotationTransportBounds

