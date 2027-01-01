/-
  Ordered transport costs in physical units and progression arithmetic.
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
namespace UnifiedTheory.Audit.WilsonCubicLabelCost
open Finset
open scoped RealInnerProductSpace


theorem scaled_slope (L X U : ℝ) (hL : 1 < L) :
    -X+L/(L-1)*(U*L/4+X) = (X+U*L^2/4)/(L-1) := by
  have h : L-1 ≠ 0 := by linarith
  field_simp
  ring

theorem shift_cost (L U t X E : ℝ)
    (h : X+U*L^2/4 ≤ 3*(t*E+U*L^2/4)) :
    X ≤ 3*t*E+U*L^2/2 := by linarith

theorem finish_short (L X U : ℝ) (hl : 1 ≤ L) (hx : 0 ≤ X) (hu : 0 ≤ U) :
    (2*L-1)*(U/2+X/L) ≤ L*U+2*X := by
  have h : 0 < L := by linarith
  field_simp
  nlinarith [mul_nonneg h.le hu]

theorem short_total (L t X E U : ℝ)
    (hl : 1 ≤ L) (hu : 0 ≤ U)
    (hx : X ≤ 3*t*E+U*L^2/2) :
    L*U+2*X ≤ 6*t*E+2*U*L^2 := by
  have h : 0 ≤ L*(L-1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hx, mul_nonneg h hu]

def axisCost (r K L u v E : ℝ) := 6*r*E+2*K*u*v*L^2

theorem three_steps (r K L E : ℝ) :
    axisCost r K L 1 1 (axisCost r K L r 1 (axisCost r K L r r (E/r))) =
    216*r^2*E+2*K*(36*r^4+6*r^2+1)*L^2 := by
  unfold axisCost
  field_simp
  ring

theorem cubic_error (r : ℝ) (hr : 1 ≤ r) :
    2*(36*r^4+6*r^2+1) ≤ 86*r^4 := by
  have h : 1 ≤ r^2 := by nlinarith
  have h' : r^2 ≤ r^4 := by nlinarith [sq_nonneg (r^2-1)]
  linarith

theorem cubic_bound (r K L E : ℝ) (hr : 1 ≤ r) (hk : 0 ≤ K) :
    axisCost r K L 1 1 (axisCost r K L r 1 (axisCost r K L r r (E/r))) ≤
    216*r^2*E+86*K*r^4*L^2 := by
  rw [three_steps r K L E]
  linarith [mul_le_mul_of_nonneg_right (cubic_error r hr)
              (mul_nonneg hk (sq_nonneg L))]

theorem insert_long_side (r E P e s L k : ℝ)
    (he : E ≤ 6*s*e+2*P*L^2) :
    216*r^2*E+k ≤ 216*r^2*(6*s*e+2*P*L^2)+k := by
  gcongr

theorem two_powers (Q L : ℝ) (hL : 0 < L) :
    (Q^2/L^(5:ℕ))^2 * Q^4 * L^2 = (Q/L)^8 := by
  field_simp

theorem dyadic_split (d j : ℝ) (hd : 0 < d) (hj : j^2 ≤ d^2) :
    j^2/d^8 ≤ 1/d^6 := by
  field_simp
  exact hj

theorem second_term (d B P : ℝ) (hd : 0 < d) (hp : B ≤ 1+P*d^4) :
    B*d^2 / d^8 ≤ 1/d^6 + P/d^2 := by
  field_simp
  linarith

theorem maximal_progression (p j J : ℝ) (hp : 1 ≤ |p|) (hj : J ≤ 2*j)
    (h : 0 ≤ J) : J ≤ |2*j*p| := by
  have he : 0 ≤ 2*j := by linarith
  rw [abs_mul, abs_of_nonneg he]
  nlinarith

theorem limit_label (m D L C R : ℝ) (hm : 0 < m)
    (h : -2*D ≤ C*m^4+L-R/(10000*m)) :
    R ≤ 10000*m*(C*m^4+L+2*D) := by
  have h1 : R/(10000*m) ≤ C*m^4+L+2*D := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

theorem harmonic_threshold (M K R : ℝ)
    (hm : 0 < M) (hr : 2*K*M^5 ≤ R) :
    K*M^4 - R/M ≤ -R/(2*M) := by
  field_simp
  linarith

theorem phase_square (a b : ℝ) (h : a^2+b^2 = 1) :
    (a^2-b^2)^2+(2*a*b)^2 = 1 := by
  nlinarith only [congrArg (fun t : ℝ => t^2) h]

theorem energy_factor (r s z : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r-s)^2+2*r*s*(1-(2*z^2-1)) ≤
       4*((r-s)^2+2*r*s*(1-z)) := by
  nlinarith only [sq_nonneg (r-s), mul_nonneg (mul_nonneg hr hs) (sq_nonneg (1-z))]

end UnifiedTheory.Audit.WilsonCubicLabelCost

