/-
  Wilson Hessian multiplicities, signed coefficient contractions and endpoint checks.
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
namespace UnifiedTheory.Audit.WilsonSpinCoefficientChecks
open Finset
open scoped RealInnerProductSpace


theorem commutator (p a b c d : ℝ) :
    4*p*((a-c)*(b-d))=4*p*(a*b-c*b-a*d+c*d) := by ring

theorem ordered_crosses (ca ab ad cd cb db : ℝ) :
    cd-ca-cb+ad-db+ab =
      2*ad-ca+(ad-ab-cd+cb)*(-1)-db := by ring

theorem spin_sum (t : ℝ) : 2*(2*t)+4*t=8*t := by ring

theorem backward_product (x y u v h : ℝ) :
    x*y-(x-h*u)*(y-h*v)=h*(u*y+x*v-h*u*v) := by ring

theorem real_odd (x y : ℝ) (h : x^2+y^2=1) :
    2*(x-1)+(x-1)^2+y^2=0 := by nlinarith

theorem shifted_square (x y : ℝ) (h : x^2+y^2=1) :
    (1+x)^2+y^2=4-((x-1)^2+y^2) := by nlinarith

theorem direct_terms (a b c T : ℝ) :
    -8*((T/2)*(b-2*c)-(T/2)*(-a+2*c))-16*T*c =
    -4*T*(a+b) := by ring

theorem equal_row (d s t : ℝ) (h : d*t=s) :
    2*(s-t)=2*(d-1)*t := by linarith

theorem other_row (a b c : ℝ) :
    8*(4*(a+a)-(b+c))=64*a-8*(b+c) := by ring

theorem projection_residual (x : ℝ) : 2*(1+x)-(4+3*x)=-(2+x) := by ring

theorem moment_split (d t I V : ℝ) (h : V+(d-1)*I=t) :
    V+I=t-(d-2)*I := by linarith

theorem four_integral (G V I : ℝ) (h : G-1/8=G/2-V/2)
    (h' : V+3*I=1/4) : I=G/3 := by linarith

theorem four_first (G : ℝ) :
    (4-1)*((1:ℝ)/2+(8-64/4)*G-8*(4-2)*(G/3))=3/2-40*G := by ring

theorem four_constrained (G : ℝ) :
    3/2-40*G+2*(4-1)*(4*G/4-G/3)=3/2-36*G := by ring

theorem three_constrained (G I : ℝ) :
    (3-1)*((1:ℝ)/2+(8-56/3)*G-(8*3-14)*I)=1-64*G/3-20*I := by ring

theorem green_floor (x : ℝ) (hx : x^2 < 1) :
    1+x^2 ≤ 1/(1-x^2) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-x^2)]
  nlinarith [sq_nonneg (x^2)]

theorem negative_four (G : ℝ) (hg : 9/64 < G) :
    3/2-36*G+2 < 0 := by linarith

theorem negative_three (G I : ℝ) (hg : 9/64 < G) (hi : 0 < I) :
    1-64*G/3-20*I+2 < 0 := by linarith

end UnifiedTheory.Audit.WilsonSpinCoefficientChecks
