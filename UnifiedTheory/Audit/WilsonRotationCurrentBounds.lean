/-
  Rotation, pair force, tube, and Green kernel algebra.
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
namespace UnifiedTheory.Audit.WilsonRotationCurrentBounds
open Finset
open scoped RealInnerProductSpace


theorem primitive_product (rho h r dh : ℝ) (hd : dh = 1 - r*h) :
    r*rho*h + rho*dh = rho := by rw [hd]; ring

theorem rotation_norm (x y z : ℝ) :
    ((2*y)^2+(2*z)^2)+((2*x)^2+(2*z)^2)+((2*x)^2+(2*y)^2)
      = 8*(x^2+y^2+z^2) := by ring

theorem diagonal_tangent (t x y z a b c s u v w : ℝ) :
    t*(2*(x*(b*w-c*v)+y*(c*u-a*w)+z*(a*v-b*u))) +
    x*(2*(b*(s*z-t*w)-c*(s*y-t*v))) +
    y*(2*(c*(s*x-t*u)-a*(s*z-t*w))) +
    z*(2*(a*(s*y-t*v)-b*(s*x-t*u))) = 0 := by ring

theorem pole_diagonal (t x y z a b c s : ℝ) :
    2*(b*(s*z-t*0)-c*(s*y-t*0))=s*2*(b*z-c*y) ∧
    2*(c*(s*x-t*0)-a*(s*z-t*0))=s*2*(c*x-a*z) := by
  constructor <;> ring

theorem paired_skew_cancellation (m f h d e : ℝ) :
    m*(d+h*f)-m*(e+h*f)=m*(d-e) := by ring

theorem ward_bound (F K T s : ℝ) (h : 8*F ≤ 6*K*T+6*s)
    (h1 : 2*s ≤ K*T+(F+T)) :
    5*F ≤ (9*K+3)*T := by linarith

theorem young_input (x y s : ℝ) (hp : 0 ≤ x+y) (h : s^2 ≤ x*y) :
    2*s ≤ x+y := by
  by_contra! h1
  nlinarith [sq_nonneg (x-y)]

theorem residual_constant (s : ℝ) (h : (8:ℝ)^2 ≤ 4*(3*72)*s) :
    2/27 ≤ s := by linarith

theorem residual_before_limit (a t r : ℝ)
    (h : (8-a)^2 ≤ 4*(3*72)*t*r) :
    2/27 - a/54 ≤ t*r := by nlinarith [sq_nonneg a]

theorem symmetric_increment (a b c h : ℝ) (h1 : a+b-2*c ≤ h) :
    a-c ≤ h/2 ∨ b-c ≤ h/2 := by
  by_cases ha : a-c ≤ h/2
  · exact Or.inl ha
  · right; linarith

theorem tube_overlap (p q r : ℝ)
    (hp : 3/4 ≤ p) (hq : 1/2 ≤ q) (hr : p+q-1 ≤ r) :
    1/4 ≤ r := by linarith

theorem good_or_success (p q c : ℝ) (hp : 0 ≤ p)
    (hc1 : c ≤ 1) (h : c*(1-p) ≤ q) :
    c/2 ≤ p ∨ c/2 ≤ q := by
  by_cases h1 : c/2 ≤ p
  · exact Or.inl h1
  · right; nlinarith

theorem tube_scaling (b l : ℝ) (hb : b ≠ 0) (hl : l ≠ 0) :
    b*l^4*(1/(b*l^4))=1 := by field_simp

theorem capacity_ratio (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2*q/(1/2+p) ≤ 4*q := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1/2+p)]
  nlinarith

theorem damped_absorb (x y m : ℝ) (hx : 0 ≤ x)
    (hm : m ≤ 1/2) (h : x ≤ y + m*x) :
    x ≤ 2*y := by nlinarith

theorem transverse_modes :
    1-(16:ℝ)/6 = -5/3 ∧ 1-(16:ℝ)/12 = -1/3 := by norm_num

theorem edge_energy (a b u v : ℝ) :
    (a*u-b*v)^2-(a-b)*(a*u^2-b*v^2)=a*b*(u-v)^2 := by ring

theorem row_difference (a b c : ℝ) :
    ((a+b)/2)*c-a*c=(b-a)*c/2 := by ring

theorem covariance_boundary (p u b v m k d : ℝ)
    (h : k-2*p*b+p^2*v=d/4) :
    p^2*u-2*p*(b-m)+k=p^2*(u-v)+2*p*m+d/4 := by linarith

theorem multiplier_absorb (x a b : ℝ)
    (h : x^2 ≤ a+2*x*b) :
    x^2 ≤ 2*a+4*b^2 := by nlinarith [sq_nonneg (x-2*b)]

theorem green_edge_product (a b d : ℝ) :
    a*b*d^2 ≤ (a^2+b^2)*d^2/2 := by
  nlinarith [sq_nonneg ((a-b)*d)]

theorem gaussian_profile (a b : ℝ) :
    ((a+b)/2)^2 ≤ (a^2+b^2)/2 := by nlinarith [sq_nonneg (a-b)]

theorem log_length (r b c : ℝ) (hb : 0 < b)
    (hc : 0 < c) (h : c*b ≤ r) :
    1/r ≤ (1/c)/b := by
  calc
    1/r ≤ 1/(c*b) := one_div_le_one_div_of_le (by positivity) h
    _ = (1/c)/b := by field_simp

end UnifiedTheory.Audit.WilsonRotationCurrentBounds
