/-
  The signed rank argument and the reflected angular penalty.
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
namespace UnifiedTheory.Audit.WilsonPenalizedGramBounds
open Finset
open scoped RealInnerProductSpace


theorem variance_remainder (a b c : ℝ) (h : a/3 ≤ b) (k : b-a/6 ≤ 2*c) :
    a ≤ 12*c := by linarith

theorem rank_with_penalty (x n q a : ℝ)
    (hx : 0 ≤ x) (hn : 0 < n) (hr : n^2 ≤ 12*q)
    (ha : a = x*q/n^2 - 27*(1/(24*27))*x) :
    x ≤ 24*a := by
  have h : x/12 ≤ x*q/n^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hn)]
    nlinarith [mul_le_mul_of_nonneg_left hr hx]
  linarith

theorem total_penalty {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (x : ℝ) (hc : (s.card : ℝ) = 27)
    (hs : x ≤ 12*∑ i ∈ s, v i^2) :
    x ≤ 24*∑ i ∈ s, (v i^2 - (1/(24*27))*x) := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  linarith

theorem odd_square_subtraction (a b η : ℝ) :
    (-a)^2 - η*b^2 = a^2 - η*b^2 := by ring

theorem reflected_penalty (w z d a η p r : ℝ)
    (h : w ≤ d/2) (k : d ≤ a*z+p+4*r)
    (ha : a ≤ 2*η) (hz : 0 ≤ z) :
    w - η*z ≤ p/2+2*r := by
  linarith [mul_le_mul_of_nonneg_right ha hz]

theorem comparison_output (x y h a d d' f r : ℝ)
    (h1 : x ≤ h + 2*y - 4*a*d + r)
    (h2 : y ≤ f+a*(d+d')) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    x ≤ h + 2*f + 2*a*d' + r := by
  linarith [mul_nonneg ha hd]

theorem radial_budget (a b t v w : ℝ)
    (ht : 0 ≤ t) (h1 : |a| ≤ t) (h2 : |b| ≤ t)
    (hv : v = a-b) (hw : w = v^2) : w ≤ 4*t^2 := by
  have u : |a-b| ≤ 2*t := by
    have e := abs_sub a b
    linarith
  rw [hw,hv]
  have g := mul_le_mul u u (abs_nonneg (a-b)) (by positivity : 0 ≤ 2*t)
  nlinarith [sq_abs (a-b)]

theorem product_angular_cost (p q r s a b : ℝ)
    (hp : |p| ≤ 1) (hr : 0 ≤ r)
    (h1 : |s-r| ≤ a) (h2 : |p-q| ≤ b) :
    |s*p-r*q| ≤ a+r*b := by
  have h3 := mul_le_mul h1 hp (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  rw [show s*p-r*q = (s-r)*p+r*(p-q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr]
  linarith

end UnifiedTheory.Audit.WilsonPenalizedGramBounds

