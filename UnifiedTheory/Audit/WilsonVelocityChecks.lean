/-
  Velocity, energy and covariance identities used in the posterior notes.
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
namespace UnifiedTheory.Audit.WilsonVelocityChecks
open Finset
open scoped RealInnerProductSpace

theorem density_derivative (w dw Z dZ : ℝ) (h : Z ≠ 0) :
    (dw*Z-w*dZ)/Z^2 = dw/Z - w/Z*(dZ/Z) := by
  field_simp

theorem exchange_score (f g a b : ℝ) (h : b = f*g) : a-b = a-f*g := by rw [h]

theorem velocity_balance (Xf fdiv fxL fs fbar Sbar : ℝ)
    (hibp : Xf = fxL-fdiv) :
    Xf+(fdiv-fs-fxL+fbar*Sbar) = -fs+fbar*Sbar := by linarith

theorem moving_extension (div force h mean B : ℝ) (hb : 0 < B)
    (hsolve : div / B - force = h - mean) :
    div - B*force - B*h = -B*mean := by
  have he : div/B = h-mean+force := by linarith
  rw [div_eq_iff hb.ne'] at he
  linarith

theorem jacobian_term (d x j l m : ℝ) (h : m = l-j) :
    d + x*j - x*l = d - x*m := by rw [h]; ring

theorem gaussian_response (a l w d x : ℝ) (ha : 0 < a)
    (hl : 2*a*w = -l) :
    w - a*x*(w*x) - d = l*x^2/2 - l/(2*a) - d := by
  have h : l = -(2*a*w) := by linarith
  rw [h]
  field_simp
  ring

theorem weighted_energy (x h m a : ℝ) (hm : 0 < m) :
    2*a*x*h ≤ m*x^2 + a^2*h^2/m := by
  field_simp
  nlinarith [sq_nonneg (m*x-a*h)]

theorem norm_multiplier (x y b : ℝ) (hb : 0 < b) :
    (x+y)^2 ≤ (1+1/b)*x^2+(1+b)*y^2 := by
  field_simp
  nlinarith [sq_nonneg (x-b*y)]

theorem conditional_gram (x m s : ℝ) :
    x^2 + 2*x*m + s = (x+m)^2 + (s-m^2) := by ring

theorem projected_cost (x z q : ℝ) (hq : 0 < q) :
    2*x*z ≤ q*x^2+z^2/q := by
  field_simp
  nlinarith [sq_nonneg (q*x-z)]

theorem small_moment (p : ℝ) (hp : 1 < p) :
    1/(2*p/(p+1)) = 1/2+1/(2*p) := by
  have h : 0 < p := by linarith
  field_simp

theorem entropy_shift (c h m s : ℝ) (hc : 0 < c)
    (hshift : c*h ≤ s+m) : h ≤ (m+s)/c := by
  rw [le_div_iff₀ hc]
  linarith

theorem representative (a t g f : ℝ) (h : g*f = 0) : (a+g*t)*f = a*f := by
  rw [add_mul, mul_right_comm g, h,zero_mul,add_zero]

theorem discrete_zero (x y z w : ℝ) (hs : x+y = z+w) :
    (x-z)^2 = (y-w)^2 := by
  rw [show x-z = -(y-w) by linarith]
  ring

theorem ward_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a t f : H) (h : ⟪t,f⟫ = 0) : ⟪a+t,f⟫ = ⟪a,f⟫ := by
  rw [inner_add_left,h,add_zero]

theorem dual_price {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : 2*⟪a,b⟫ ≤ ‖a‖^2+‖b‖^2 := by
  have hx := real_inner_le_norm a b
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem regular_residual (E S h c : ℝ) (he : 0 ≤ E)
    (hh : h ≤ c*(E+S)) :
    E*h ≤ c*(E*(E+S)) := by
  linarith [mul_le_mul_of_nonneg_left hh he]

theorem gain_budget (w : ℝ) :
    w/2000 ≤ w/1000-w/2000 := by linarith

theorem integrated_pair (x y z d : ℝ) (hx : 2*y ≤ x+z) (hz : z ≤ y+d) :
    y ≤ x+d := by linarith

end UnifiedTheory.Audit.WilsonVelocityChecks
