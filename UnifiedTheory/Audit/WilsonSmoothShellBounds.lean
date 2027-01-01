/-
  Positive shell increments, bridge covariance and cubic row gain.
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
namespace UnifiedTheory.Audit.WilsonSmoothShellBounds
open Finset
open scoped RealInnerProductSpace


theorem filter_bounds (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ 2*x-x^2 ∧ 2*x-x^2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg (1-x)]

theorem shell_factor (x l h : ℝ) (hx : 1-x=l*h) :
    1-(2*x-x^2)=l^2*h^2 := by
  rw [← mul_pow,← hx]
  ring

theorem next_shell (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ m*(2*x-x^2) ∧ m*(2*x-x^2) ≤ m :=
  ⟨mul_nonneg hm (filter_bounds x hx hy).1,
    mul_le_of_le_one_right hm (filter_bounds x hx hy).2⟩

theorem interpolate (x y t : ℝ) (h : y ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1) :
    y ≤ x+t*(y-x) ∧ x+t*(y-x) ≤ x := by
  constructor <;> nlinarith

theorem bridge_covariance (a b : ℝ) :
    a-a*b = a*(1-b) := by ring

theorem bridge_minor (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (h : a ≤ b) :
    0 ≤ a*(1-a)*(b*(1-b))-(a*(1-b))^2 := by
  have h0 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sub_nonneg.mpr h)
  nlinarith only [h0]

theorem terminal_variance (c m : ℝ) :
    (1-m)*c+(1-m)*m*c = (1-m^2)*c := by ring

theorem short_insertion (u r : ℝ) (hu : 0 < u) :
    u^4/r*(1/u^3)=u/r := by
  by_cases h : r=0
  · simp [h]
  field_simp

theorem long_insertion (u r : ℝ) (hu : 0 < u) :
    r^2*u*(1/u^3)=(r/u)^2 := by field_simp

theorem filter_moment {ι : Type*} (S : Finset ι) (w x z : ι → ℝ)
    (u v : ℝ) (hw : ∑ i ∈ S, w i = 0)
    (hx : ∑ i ∈ S, w i*x i = 0) :
    (∑ i ∈ S, w i*(z i-u-v*x i)) = ∑ i ∈ S, w i*z i := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw]
  have H : ∑ i ∈ S, w i*(v*x i) = 0 := by
    simp only [mul_left_comm (w _) v, ← mul_sum,hx,mul_zero]
  rw [H,zero_mul,sub_zero,sub_zero]

end UnifiedTheory.Audit.WilsonSmoothShellBounds

