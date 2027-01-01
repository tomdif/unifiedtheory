/-
  Heat quotient, logarithm and marked linearization identities.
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
namespace UnifiedTheory.Audit.WilsonPolynomialFlowBounds
open Finset
open scoped RealInnerProductSpace


theorem logarithm (w wt wx wxx v : ℝ)
    (hw : w ≠ 0) (h : wt = v*wxx/2) :
    -wt/w = v*((wx/w)^2-wxx/w)/2-v*(-wx/w)^2/2 := by
  rw [h]
  field_simp
  ring

theorem quotient (w f wt ft wx fx fxx wxx v : ℝ)
    (hw : w ≠ 0) (h : wt = v*wxx/2)
    (hu : wt*f+w*ft=v*(wxx*f+2*wx*fx+w*fxx)/2) :
    ft=v*fxx/2-fx*v*(-wx/w) := by
  rw [h] at hu
  field_simp
  nlinarith only [hu]

theorem contraction (d x y t : ℝ) :
    d*(x+t*y)^2/2=d*x^2/2+t*d*x*y+t^2*d*y^2/2 := by ring

theorem reciprocal (x : ℝ) :
    (1+x)*(1-x+x^2-x^3+x^4)=1+x^5 := by ring

theorem quadratic_polarization (a b c x y s t : ℝ) :
    (a*x^2+2*b*x*y+c*y^2)-(a*s^2+2*b*s*t+c*t^2) =
    a*(x-s)*(x+s)+b*((x-s)*(y+t)+(y-t)*(x+s))+c*(y-t)*(y+t) := by
  ring

theorem scale_short (u r : ℝ) (hu : 0 < u) (hr : 0 < r) :
    (u/r)^3*(1/u^4)=1/(u*r^3) := by field_simp

theorem scale_affine (u r : ℝ) (hu : 0 < u) (hr : 0 < r) :
    (u/r)^3*(1/u^3)=1/r^3 := by field_simp

theorem two_coefficients (x y a b : ℝ) (ha : a=x+y) (hb : b=4*x+y) :
    x=(b-a)/3 ∧ y=(4*a-b)/3 := by constructor <;> linarith

theorem scalar_trace (p a b q : ℝ) (h : p = 1/2)
    (hat : a+b = 1-q^2) : 3/2*p*(a+b)=3/4-3/4*q^2 := by
  rw [h,hat]
  ring

end UnifiedTheory.Audit.WilsonPolynomialFlowBounds

