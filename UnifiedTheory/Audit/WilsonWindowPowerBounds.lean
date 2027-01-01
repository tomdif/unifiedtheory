/-
  Optimal radius in the displayed power budgets and scalar normalizations.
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
namespace UnifiedTheory.Audit.WilsonWindowPowerBounds
open Finset
open scoped RealInnerProductSpace


theorem scale_budget (a s : ℝ) (hl : 1/2 ≤ a) (hu : a ≤ 3/4)
    (hs : s = min a (2/3)) :
    -1+a-2*s ≤ -(3/2) ∧ -3+a+s ≤ -(3/2) ∧ -1+a+s < 1/2 := by
  rcases le_total a (2/3) with h|h
  · rw [min_eq_left h] at hs
    constructor
    · linarith
    · constructor <;> linarith
  · rw [min_eq_right h] at hs
    constructor
    · linarith
    · constructor <;> linarith

theorem two_error_powers (a : ℝ) (hu : a ≤ 3/4) :
    -3 ≤ -(3/2)-2*a ∧ -(3/2)-2*a ≤ -4*a ∧ -1+a < -(1/8) := by
  constructor
  · linarith
  · constructor <;> linarith

theorem insufficient_absolute_bound (a : ℝ) (h : 2/3 < a) :
    -2+a > -2*a := by linarith

theorem needed_residual (a : ℝ) : -(3/2) ≤ -2*a ↔ a ≤ 3/4 := by
  constructor <;> intro h <;> linarith

theorem path_partner (a : ℝ) (hu : a ≤ 3/4) :
    (-1/2+1/2+(-1+a))/2 ≤ -(1/8) := by linarith

theorem centered_square_tail (d t y : ℝ) (hd : 0 ≤ d)
    (hr : |y-t| ≤ d) (ht : |t| ≤ 1) :
    |y^2-t^2| ≤ 2*d+d^2 := by
  have h : |y+t| ≤ d+2 := by
    rw [show y+t=y-t+2*t by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  rw [sq_sub_sq, abs_mul]
  nlinarith only [mul_le_mul h hr (abs_nonneg _) (by linarith : 0 ≤ d+2)]

theorem pole_ratio (S d : ℝ) (hs : 0 < S) (hd : 0 < d) :
    (1/S^6)*(1/d^2) = (1/d^8)*(d/S)^6 := by field_simp

theorem integrated_response (h x a : ℝ)
    (h1 : x ≥ -h) (h2 : x ≤ a) :
    |x| ≤ max h a := by
  rw [abs_le]
  constructor
  · linarith only [h1,le_max_left h a]
  · exact h2.trans (le_max_right h a)

theorem mass_and_energy :
    (3/512:ℝ)/6 = 1/1024 ∧
    (3/512:ℝ)*4*(1/3-2/5+1/7)*5040=9 ∧
    (4/2560:ℝ)*(1/3-2/5+1/7+2/3*(1/5-1/7)+8/15/7)*5040=3/2 := by
  norm_num

theorem pressure_error_exponents :
    (-4:ℝ)*(3/8)-1+2=-(1/2) ∧ (-4:ℝ)*(3/8)-1+1=-(3/2) ∧
    (-6:ℝ)*(3/8)=-(9/4) ∧ (-8:ℝ)*(3/8)=-3 := by norm_num

end UnifiedTheory.Audit.WilsonWindowPowerBounds

