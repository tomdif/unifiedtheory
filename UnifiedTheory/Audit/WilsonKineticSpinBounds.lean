/-
  Kinetic multiplier comparison, tensor products and the leading constants.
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
namespace UnifiedTheory.Audit.WilsonKineticSpinBounds
open Finset
open scoped RealInnerProductSpace


theorem small_s (s : ℝ) (hs : 0 < s) (hh : s ≤ 1/4) :
    1 < (1-s)*(2+s)/(6*s) := by
  rw [lt_div_iff₀ (by positivity : 0 < 6*s)]
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hh)]

theorem contact_coefficient (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    (1+s)/(1-s)*((1-s)*(2+s)/(6*s))-1=(1-s)*(2-s)/(6*s) := by
  have h := sub_pos.mpr hu
  field_simp
  ring

theorem barrier_contact (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    let U := (1-s)*(2+s)/(6*s)
    let U' := -1/(3*s^2)-1/6
    U'*(2*s*U) - (3+U)*(1-(1+s)/(1-s)*U) =
      (1-s)^2*(s^2+24*s-4)/(36*s^2) := by
  dsimp
  have h := sub_pos.mpr hu
  field_simp
  ring

theorem barrier_strict (s : ℝ) (hs : 1/4 ≤ s) (hu : s < 1) :
    0 < (1-s)^2*(s^2+24*s-4)/(36*s^2) := by
  have h₁ : 0 < s := by linarith
  have h₂ : 0 < s^2+24*s-4 := by nlinarith [sq_nonneg s]
  have h₃ := sub_pos.mpr hu
  positivity

theorem derivative_floor (s u : ℝ) (hs : 0 < s) (hu : s < 1)
    (hb : u ≤ (1-s)*(2+s)/(6*s)) :
    (1-s)/3 ≤ 1-2*s*u/(1-s) := by
  rw [le_div_iff₀ (by positivity : 0 < 6*s)] at hb
  rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hu)]
  nlinarith

theorem order_floor (b p s : ℝ) (hb : 0 ≤ b) (hp : 3 ≤ p)
    (h : b*(1-s) ≥ p*s) (hs : 0 ≤ s) :
    1/(b+3) ≤ (1-s)/3 := by
  rw [div_le_div_iff₀ (by positivity : 0 < b+3) (by norm_num : (0:ℝ) < 3)]
  nlinarith [mul_le_mul_of_nonneg_right hp hs]

theorem scalar_tensor (c s : ℝ) :
    (1-c+c*s)*(c+(1-c)*s)-s=c*(1-c)*(1-s)^2 := by ring

theorem second_tensor (c x y : ℝ) :
    c+(1-c)*(x*y)-(c+(1-c)*x)*(c+(1-c)*y)=c*(1-c)*(1-x)*(1-y) := by ring

theorem ratio_difference (A B c x y : ℝ) :
    (1-B*(1-c+c*x))*(1-A*y)-(1-B*(1-c+c*y))*(1-A*x)
      = (y-x)*((c+(1-c)*A)*B-A) := by ring

theorem ratio_decreases (A B c x y : ℝ) (hx : x ≤ y)
    (hp : 0 < 1-A*x) (hq : 0 < 1-A*y)
    (h : A ≤ (c+(1-c)*A)*B) :
    (1-B*(1-c+c*y))/(1-A*y) ≤ (1-B*(1-c+c*x))/(1-A*x) := by
  rw [div_le_div_iff₀ hq hp]
  have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)
  rw [← ratio_difference A B c x y] at hh
  exact sub_nonneg.mp hh

theorem conditional_gap (n s t r : ℝ) (h : 1-t ≥ r*(1-s))
    (hn : 0 ≤ n) : n*(1-t) ≥ r*(n*(1-s)) := by
  nlinarith only [mul_le_mul_of_nonneg_left h hn]

theorem one_link_coefficient :
    ((3/8:ℝ)+3/2)/3 = 5/8 := by norm_num

theorem square_link_coefficient :
    ((-12:ℝ)+66/2)/12 = 7/4 := by norm_num

theorem separate_first_degrees :
    (3*(2:ℝ)-1)/8 = 5/8 ∧ (3*(5:ℝ)-1)/8 = 7/4 := by norm_num

end UnifiedTheory.Audit.WilsonKineticSpinBounds
