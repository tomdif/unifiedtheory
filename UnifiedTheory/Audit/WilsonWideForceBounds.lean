/-
  Transverse gauge restoration and terms in the conditional force.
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
namespace UnifiedTheory.Audit.WilsonWideForceBounds
open Finset
open scoped RealInnerProductSpace


section Linear
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem transverse_combination {ι : Type*} (s : Finset ι)
    (J : E →ₗ[ℝ] F) (β : ι → E) (a : ι → ℝ) (hc : ∀ i, J (β i) = 0) :
    J (∑ i ∈ s, a i • β i) = 0 := by
  simp [map_sum,hc]

theorem transverse_lift (J : E →ₗ[ℝ] F) (v w r : E) (g : ℝ)
    (hv : J v = 0) (hw : J w = 0) : J (v + g • w + r) = J r := by
  simp [hv,hw]

theorem restore_expand (P : E →ₗ[ℝ] E) (h b c : E) (g : ℝ) :
    P (h+g • b+g^2 • c)=P h+g • P b+g^2 • P c := by simp

end Linear

theorem first_bracket (a b y z r s u v : ℝ) :
    -(a*(v+z)-b*(u+y))-(a*s-b*r)=-(a*(v+z+s)-b*(u+y+r)) := by ring

theorem transverse_absorb (r g a z : ℝ) (hr : 0 < r) (hg : 0 ≤ g)
    (hc : g*r ≤ 1) (ha : a ≤ 1/2) (hz : 0 ≤ z)
    (h : z ≤ g*(1/r^2+g/r)+a*z) : z ≤ 4*g/r^2 := by
  have hx : g/r ≤ 1/r^2 := by
    rw [div_le_div_iff₀ hr (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc hr.le]
  have hy : g*(1/r^2+g/r) ≤ 2*g/r^2 := by
    rw [show 2*g/r^2=g*(1/r^2+1/r^2) by ring]
    apply mul_le_mul_of_nonneg_left _ hg
    exact add_le_add le_rfl hx
  rw [show 4*g/r^2=2*(2*g/r^2) by ring]
  linarith only [h,hy,mul_le_mul_of_nonneg_right ha hz]

theorem covariant_product (x y p q u v g : ℝ) :
    (x+g*p+u)*(y+g*q+v)-x*y =
      g*(x*q+p*y)+x*v+y*u+(g*p+u)*(g*q+v) := by ring

theorem linear_trace (s t e h g : ℝ) (he : |e| ≤ 1) (hh : |h| ≤ 1)
    (hs : |s| ≤ g) (ht : |t| ≤ g) : |e*t+h*s| ≤ 2*g := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := (mul_le_of_le_one_left (abs_nonneg _) he).trans ht
  have hq := (mul_le_of_le_one_left (abs_nonneg _) hh).trans hs
  linarith

theorem frozen_third (p q r s t v w x g : ℝ) :
    2*(p+g^2*q+g^3*r)-(s+g^2*t+g^3*v)-g^2*(w+g*x)
      = 2*p-s+g^2*(2*q-t-w)+g^3*(2*r-v-x) := by ring

theorem contraction_error (r g e : ℝ) (hr : 0 < r)
    (he : |e| ≤ g/r^3+g^2/r^2) :
    |r^2*r^2*e| ≤ g*r+g^2*r^2 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < r^2*r^2)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r^2*r^2)).trans
  apply le_of_eq
  field_simp

theorem cubic_budget (g q p e : ℝ) (hg : 0 ≤ g)
    (hq : |q| ≤ g) (hp : |p| ≤ 1) (he : |e| ≤ g^3) :
    |g^2*q+g^3*p+e| ≤ 3*g^3 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) he).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g),
      abs_of_nonneg (by positivity : 0 ≤ g^3)]
  nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg g),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ g^3)]

end UnifiedTheory.Audit.WilsonWideForceBounds

