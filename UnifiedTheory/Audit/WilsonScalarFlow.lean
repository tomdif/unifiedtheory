/-
Scalar identities used in WILSON_SCALAR_FLOW.md.
The estimates on differential operators, spectral measures and analytic
functions are separate arguments, not formalized here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonScalarFlow

/-- Counts of links with nonzero shift, including the half-tick changes. -/
theorem shift_cost {b a h : ℝ} (hb : 0 ≤ b) (hh : 4*h ≤ a) :
    12*b*h ≤ 3*b*a ∧ b*(4*h+2*a) ≤ 3*b*a := by
  constructor <;> nlinarith

theorem mixed_norm {s x y z : ℝ} (h : s^2+x^2+y^2+z^2=1) :
    s^2+y^2+z^2 ≤ 1 := by nlinarith [sq_nonneg x]

theorem rotated_real {Q a u v : ℝ} (h : u^2+v^2=1) :
    u*(Q*(u^2-v^2)-a)+v*(2*Q*u*v)=u*(Q-a) := by
  nlinarith only [congrArg (fun x : ℝ => u*Q*x) h]

theorem endpoint_zero {u v : ℝ} (h : u^2+v^2=1) :
    (1+u^2-v^2)^2+(2*u*v)^2=(2*u)^2 := by
  linear_combination (u^2+v^2-1)*h

theorem ode_source {u v a f : ℝ} (h : u^2+v^2=1) :
    (u^2*a+v^2*f)-u^2*(a-f)=f := by
  linear_combination f*h

theorem accretivity {u Q l d J C : ℝ} (h : J*C=Q-l-d) :
    u*(Q-l)-u*J*C=u*d := by
  linear_combination -u*h

theorem area_factor {u w r : ℝ} (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) :
    (2*u*w)*(1/w/(u*r))=2/r := by
  field_simp

theorem residue_identity {x z l : ℝ} (hz : z≠l) (hx : x-l+z≠0) :
    (x/(x-l+z))/(z-l)=1/(z-l)-1/(x-l+z) := by
  have hd : z-l≠0 := sub_ne_zero.mpr hz
  field_simp
  ring

theorem low_plus {x y a c : ℝ} (ha : 0 ≤ a) (hh : a ≤ c) :
    a*x*y ≤ c*(x+y)^2/4 := by
  nlinarith only [mul_nonneg ha (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (x+y))]

theorem arc_scalar {w ell d X b : ℝ} (h : 0 < ell)
    (h₁ : ell*w ≤ X + ell*d/4 + b) :
    w ≤ d/4 + (X+b)/ell := by
  field_simp
  nlinarith

theorem chord_to_loss {p t cost : ℝ} (h : t^2 ≤ p) (hc : 2-2*t ≤ cost) :
    1-p ≤ cost := by nlinarith [sq_nonneg (1-t)]

theorem cylinder_bound {s lam n r x y : ℝ}
    (h : lam*s ≤ n+r) (hp : x= -2*n) (hy : r ≤ y) :
    x ≤ -2*lam*s+2*y := by linarith

theorem seam_variance {s c b v : ℝ} (h : s+c ≤ 3*b*v) (hc : 0 ≤ c) :
    s ≤ 3*b*v := by linarith

theorem surface_gradient (V b : ℝ) : V*(6*b)^2 + (2*3*V)*b^2=42*V*b^2 := by ring

theorem physical_scale {C : ℝ} (h : 27/2 < C) : 3^2 < 2*C/3 := by linarith

theorem target_8192 : (11.41 - 3.01 : ℝ)/(2*8192) = 21/40960 := by norm_num

end UnifiedTheory.Audit.WilsonScalarFlow
