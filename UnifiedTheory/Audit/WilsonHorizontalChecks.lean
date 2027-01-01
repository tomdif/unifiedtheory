/-
  Exact constraint correction, penalty square and horizontal index algebra.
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
namespace UnifiedTheory.Audit.WilsonHorizontalChecks
open Finset
open scoped RealInnerProductSpace


theorem ordinary_inverse (a : ℝ) (h : 0 < 1-a^2) :
    (1+a)*((1-a)/(1-a^2))=1 := by
  rw [← mul_div_assoc,div_eq_iff h.ne']
  ring

theorem bounded_inverse (a : ℝ) (h : a ≤ 1/2) : 1/(1-a) ≤ 2 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  linarith

theorem mean_correct (p t u : ℝ) (h : t=p+u) : p+u-t=0 := by linarith

theorem divergence_zero (x mean : ℝ) (h : x-mean=0) (k : mean=0) :
    x=0 := by linarith

theorem dimension_cost (n m j k : ℕ) (h : n=m+j) (hk : k+3 ≤ n) (hj : j ≤ 3) :
    k ≤ m := by omega

theorem penalty_square (t z r : ℝ) (ht : 0 < t) :
    z^2+(t-1)*(z+r)^2 =
    t*(z+(1-1/t)*r)^2+(1-1/t)*r^2 := by
  field_simp
  ring

theorem penalty_nonnegative (t s x : ℝ) (h : 1 ≤ t) :
    s ≤ s+(t-1)*x^2 :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem horizontal_unchanged (t s x : ℝ) (h : x=0) :
    s+t*x^2=s := by rw [h]; ring

theorem projection_square (x y : ℝ) :
    x^2+2*x*y=(x+y)^2-y^2 := by ring

theorem localization_pair (x y u v : ℝ) (h : x^2+u^2=1)
    (k : y^2+v^2=1) : x*y+u*v=1-((x-y)^2+(u-v)^2)/2 := by nlinarith

theorem two_derivative_cancellation (a b c d : ℝ) :
    (a-b-c+d)+(-a+c+b-d)=0 := by ring

theorem orthogonal_test (d p : ℝ) :
    4*p+(d-1)*(p/2)/(3/8)=4*(d+2)*p/3 := by ring

theorem explicit_box_four (p G : ℝ) (hp : p < 10) (hg : 9/64 < G) :
    3/2-36*G+4*(4+2)*p/(3*32^2) < -2 := by linarith

theorem explicit_box_three (p G I : ℝ) (hp : p < 10)
    (hg : 9/64 < G) (hi : 1/48 ≤ I) :
    1-64*G/3-20*I+4*(3+2)*p/(3*32^2) < -2 := by linarith

theorem limit_count (G : ℝ) :
    (0-(3/2-36*G))^2=(36*G-3/2)^2 := by ring

end UnifiedTheory.Audit.WilsonHorizontalChecks
