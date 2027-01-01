/-
  Finite segment, relative Hodge and gauge volume identities.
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
namespace UnifiedTheory.Audit.WilsonCompatibleFrameChecks
open Finset
open scoped RealInnerProductSpace


theorem shifted_product (a b c d : ℝ) :
    b*d-a*c=(b-a)*c+a*(d-c)+(b-a)*(d-c) := by ring

theorem face_gradient (a b d x y z w : ℝ) :
    a*(y-x)+b*(z-y)-d*(z-w)-a*(w-x) =
      (b-a)*(z-y)-(d-a)*(z-w) := by ring

theorem line_refinement (a b s t : ℝ) :
    a*s+b*t-a*(s+t)=(b-a)*t := by ring

theorem binary_summation (x t : ℝ) (n : ℕ) :
    (1-t)*(∑ i ∈ range n, x*t^i)=x*(1-t^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem gauge_uniqueness (x e : ℝ) (he : e < 1) (hx : x^2 ≤ e*x^2) :
    x=0 := by
  by_contra h
  have hpos := mul_pos (sub_pos.mpr he) (sq_pos_of_ne_zero h)
  nlinarith

theorem gauge_endpoint (l r u v t : ℝ) (hr : r=1+l*t) (hl : l ≠ 0) :
    (r*v-u)/l=(v-u)/l+t*v := by
  rw [hr]
  field_simp
  ring

theorem relative_multiplier (w k : ℝ)
    (hw : 0 < w) (hk : 0 < k) :
    k/(w+k) + w/(w+k)=1 := by
  rw [← add_div,add_comm k w,div_self (by positivity)]

theorem gauge_error_power :
    (-1:ℝ)+1/5000+(1+1/2000)-3*(1/20)/16 < -1/125 := by norm_num

theorem center_error_power :
    (3:ℝ)*(-1/50)/16+1/1000000000 < -1/500 := by norm_num

theorem pin_error_power :
    (-1:ℝ)+2/5000+1/50+(1+1/2000)*(1-5/8)<0 := by norm_num

theorem projected_tail (p q c : ℝ) :
    c-(1-p)*(1-q)*c=(p+q-p*q)*c := by ring

theorem covariance_reduction (c x : ℝ) (hx : 0 ≤ x)
    (h : x ≤ c) :
    0 ≤ c^2-x^2 ∧ c^2-x^2 ≤ 2*c*(c-x) := by
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hx h 2)
  · nlinarith [sq_nonneg (c-x)]

theorem normal_summation (u v f : ℝ) :
    (-f)*u+f*v=f*(v-u) := by ring

theorem error_absorption (x e a : ℝ) (hx : x ≤ a+e*x)
    (he : e ≤ 1/2) (hp : 0 ≤ x) : x ≤ 2*a := by
  nlinarith

end UnifiedTheory.Audit.WilsonCompatibleFrameChecks

