/-
  Algebra supporting finite-filter cancellation and polynomial length comparison.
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
namespace UnifiedTheory.Audit.WilsonQuantitativeBochnerChecks
open Finset
open scoped RealInnerProductSpace


theorem finite_projection (q u v y : ℝ) :
    (q+u+v)^2+2*q*y=(q+u+v+y)^2-2*(u+v)*y-y^2 := by ring

theorem divergence_loss (p r : ℝ) :
    2*r*(p*r)-(p*r)^2=r^2-((1-p)*r)^2 := by ring

theorem defect_cost (e r p : ℝ) :
    2*(-r+e)*(p*r)+(p*r)^2 = -r^2+((1-p)*r)^2+2*e*(p*r) := by ring

theorem three_filters (p : ℝ) (h : 0 ≤ p) :
    1-p^3 ≤ 3*(1-p) := by
  have h' : 0 ≤ (1-p)^2*(p+2) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem cube_constant (g c a : ℝ) :
    (3/2-36*g)+2+12*g-1/2+4*c-2*a=3-24*g+4*c-2*a := by ring

theorem scaled_field (b x y z : ℝ) (h : b*y=z) :
    b*(x+y)=b*x+z := by nlinarith

theorem norm_transfer (x y z : ℝ) (h : 0 ≤ x) (h' : x-y ≤ z) :
    x*(x-z) ≤ x*y := mul_le_mul_of_nonneg_left (by linarith) h

theorem empirical_loss :
    (8:ℝ)/20000-1/1000 < -1/20000 := by norm_num

theorem path_loss :
    (-100:ℝ)+1+4/10000000+12/20000 < -1/20000 := by norm_num

theorem length_error : (1:ℝ)/20000/200=1/4000000 := by norm_num

theorem length_gain : (2:ℝ)/10000000 < 1/4000000 := by norm_num

theorem residual_sign (n a y : ℝ) (h : n ≤ a) (k : 0 ≤ y) :
    n-y ≤ a := by linarith

end UnifiedTheory.Audit.WilsonQuantitativeBochnerChecks
