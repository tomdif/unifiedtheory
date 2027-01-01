/-
  Shifted determinant powers, quotient coefficients and covariance thresholds.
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
namespace UnifiedTheory.Audit.WilsonFlatShiftBounds
open Finset
open scoped RealInnerProductSpace


theorem compressed_ratio (p q d m : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (q^3*d^2*(p/q)*m^2)/p^3 = (d*m*(q/p))^2 := by
  field_simp

theorem log_derivative (d e a b : ℝ) :
    (e+b+d*a) - (d+a)^2/2 = (e-d^2/2)+(b-a^2/2) := by ring

theorem charged_cancellation (q r a b d e : ℝ) :
    ((q^2+2*r+a^2+2*b+d^2+2*e+4*(q*a+q*d+a*d)) -
      (2*q+2*a+2*d)^2/2)/2 - (b-a^2/2) - (e-d^2/2) =
          r-q^2/2 := by ring

theorem marked_quadratic (p a b m c d : ℝ) (hp : 0 < p) :
    p*(d/p-c*a/p^2+m*(a^2/p^3-b/p^2))+
              a*(c/p-m*a/p^2)+b*m/p = d := by
  field_simp
  ring

theorem cutoff_one (m : ℝ) : 1-(1-m)=m := by ring

theorem cutoff_two (m : ℝ) :
    1-(1-m)^2 ≤ 2*m := by nlinarith [sq_nonneg m]

theorem cutoff_three (m : ℝ) (h : m ≤ 1) :
    1-(1-m)^3 ≤ 3*m := by
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg m),sq_nonneg m]

theorem surface_cost (r : ℝ) (hr : 0 < r) :
    r^3*(1/r)=r^2 := by field_simp

theorem point_scale (R H : ℝ) (hr : 0 < R) (hh : R ≤ H) :
    (1/R^2+1/H^2)*(1/R) ≤ 2/R^3 := by
  have h0 : 0 < H := by linarith
  field_simp
  nlinarith

end UnifiedTheory.Audit.WilsonFlatShiftBounds

