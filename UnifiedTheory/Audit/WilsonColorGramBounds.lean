/-
  Three-color trace inequality, reflection differences and a rank obstruction.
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
namespace UnifiedTheory.Audit.WilsonColorGramBounds
open Finset
open scoped RealInnerProductSpace


theorem rank_three {ι : Type*} (S : Finset ι) (x y z : ι → ℝ) :
    (∑ i ∈ S, (x i ^ 2 + y i ^ 2 + z i ^ 2))^2 ≤
     3 * ∑ i ∈ S, ∑ j ∈ S, (x i*x j+y i*y j+z i*z j)^2 := by
  have h : ∀ i j, (x i*x j+y i*y j+z i*z j)^2 =
      x i^2*x j^2 + y i^2*y j^2 + z i^2*z j^2 +
      2*((x i*y i)*(x j*y j)) + 2*((x i*z i)*(x j*z j)) +
      2*((y i*z i)*(y j*z j)) := by
    intro i j
    ring
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  have corr (a b c d e f : ℝ) :
      (a+b+c)^2 ≤ 3*(a*a+b*b+c*c+2*(d*d)+2*(e*e)+2*(f*f)) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c),
      sq_nonneg d,sq_nonneg e,sq_nonneg f]
  exact corr _ _ _ _ _ _

theorem six_gram (n s v o d : ℝ)
    (hrank : n^2 ≤ 3*s) (hgram : s-n^2/6 = 2*o+v)
    (hdiag : 6*v ≤ 7*d) (hd : 0 ≤ d) :
    n^2 ≤ 12*(o+d) := by linarith

theorem bridge_pair (a b c : ℝ) :
    (a-b)^2 ≤ 2*((a-c)^2+(c-b)^2) := by
  nlinarith only [sq_nonneg (a-2*c+b)]

theorem odd_pair (a b c : ℝ) (hr : 0 ≤ -c) (h : a = b) :
    a ≤ (a+b-2*c)/2 := by linarith

theorem odd_entry (a b x : ℝ) (h : a*b = -1) :
    a*b*x= -x := by rw [h]; ring

theorem swap_diagonal (a b : ℝ) : b-a= -(a-b) := by ring

theorem nonzero_moment (x y : ℝ) (n : ℕ) (hx : 0 < x)
    (h : x^(n+2) ≤ x^n*y) : x^2 ≤ y := by
  rw [pow_add] at h
  exact le_of_mul_le_mul_left h (pow_pos hx n)

theorem rank_control_fails :
    ¬ ((6:ℝ)^2 ≤ 3*6) := by norm_num

end UnifiedTheory.Audit.WilsonColorGramBounds

