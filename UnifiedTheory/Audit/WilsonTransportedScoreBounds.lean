/-
  Scalar and vector identities used for averaged Wilson transport.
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
namespace UnifiedTheory.Audit.WilsonTransportedScoreBounds
open Finset
open scoped RealInnerProductSpace


theorem cofactor_cross (d e f g h i u v w x y z : ℝ) :
    (d*u+e*v+f*w)*(g*x+h*y+i*z) -
    (g*u+h*v+i*w)*(d*x+e*y+f*z) =
    (e*i-f*h)*(v*z-w*y)+(f*g-d*i)*(w*x-u*z)+(d*h-e*g)*(u*y-v*x) := by
  ring

theorem triple_product (a b c d e f g h i : ℝ) :
    a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) =
    g*(b*f-c*e)+h*(c*d-a*f)+i*(a*e-b*d) := by ring

theorem equal_attenuation (t : ℝ) (ht : 0 < t) (h : t^2=t) :
    t = 1 := by
  have eq : t*t=t*1 := by linarith
  exact mul_left_cancel₀ ht.ne' eq

theorem matrix_mismatch (x y : ℝ) (hx : 0 < x)
    (hy : 0 ≤ y) (hlt : y < 1) :
    8*x*y^2 < 8*x := by
  nlinarith [mul_pos hx (show 0 < 1-y^2 by nlinarith)]

theorem weighted_variance (p q r a b c : ℝ) (hs : p+q+r=1) :
    p*a^2+q*b^2+r*c^2-(p*a+q*b+r*c)^2 =
    p*q*(a-b)^2+p*r*(a-c)^2+q*r*(b-c)^2 := by
  have hr : r = 1-p-q := by linarith
  rw [hr]
  ring

theorem dominant_option (p q r : ℝ) (h : p+q+r=1) (hp : 1/2 < p) :
    0 < p-(q+r) := by linarith

theorem anchor_plateau : (19/20 : ℝ)^4 ≥ 3/4 := by norm_num

theorem anchor_retention (p : ℝ) (hp : 3/4 ≤ p) :
    1/2 ≤ p-(1-p) := by linarith

theorem strip_pair_error (a b c : ℝ) (h : a ≤ b+c) :
    a-b ≤ c := by linarith

theorem packing_exponent :
    (1:ℝ) - 3*(3/10) = 1/10 ∧
    3*4-2-4*(3/10 : ℝ)>1 ∧
    1-2*(3/10 : ℝ)>3/10 := by norm_num

theorem force_face_bound (a b c : ℝ) :
    2*a*b*c ≤ a^2*b^2+c^2 := by
  nlinarith [sq_nonneg (a*b-c)]

theorem gradient_reversal (a b x y : ℝ) :
    (a*x+b)*(a*y+b) = a^2*x*y+a*b*(x+y)+b^2 := by ring

theorem variance_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem gain_exponents :
    (1:ℝ)-2*(3/10)=2/5 ∧
    1-4*(3/10 : ℝ) = -1/5 := by norm_num

theorem kernel_tail (p g t : ℝ) (h : t = g*(1-p)) :
    g-t=g*p := by rw [h]; ring

theorem laplace_split (k d p g : ℝ) (h : (k+d)*g=1-p) :
    k*g=1-p-d*g := by linarith

theorem walk_range (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 16) :
    -(1/3:ℝ) ≤ 1-x/12 ∧ 1-x/12 ≤ 1 := by constructor <;> linarith

theorem derivative_commutation (u v x y a : ℝ) :
    x*(-a*v)+y*(a*u)+u*(-a*y)+v*(a*x)=0 := by ring

end UnifiedTheory.Audit.WilsonTransportedScoreBounds
