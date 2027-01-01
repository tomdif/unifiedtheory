/-
  Scale losses and margins in the finite weak flow.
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
namespace UnifiedTheory.Audit.WilsonRunningPowerBounds
open Finset
open scoped RealInnerProductSpace


theorem force_order (n d : ℝ) (hn : 1 ≤ n) (hd : 3*d ≤ 2*(n-1)) :
    -n+51/50*d ≤ -1 := by linarith

theorem mark_order (n d : ℝ) (hn : 1 ≤ n) (hd : 3*d ≤ 2*n-1) :
    -n+51/50*d ≤ 0 := by linarith

theorem discarded_force (i j a b r : ℝ) (h : 5 ≤ i+j)
    (ha : 3*a ≤ 2*(i-1)) (hb : 3*b ≤ 2*(j-1))
    (hr : 0 ≤ r) (hr' : r ≤ 51/50) :
    -(i+j)+r*(a+b-3) ≤ -5 := by
  by_cases ht : 0 ≤ a+b-3
  · linarith only [ha,hb,h,mul_le_mul_of_nonneg_right hr' ht]
  · linarith only [h,mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge ht)]

theorem discarded_price (i j a b r : ℝ) (h : 5 ≤ i+j)
    (ha : 3*a ≤ 2*i-1) (hb : 3*b ≤ 2*(j-1))
    (hr : 0 ≤ r) (hr' : r ≤ 51/50) :
    -(i+j)+r*(a+b-4) ≤ -5 := by
  by_cases ht : 0 ≤ a+b-4
  · linarith only [ha,hb,h,mul_le_mul_of_nonneg_right hr' ht]
  · linarith only [h,mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge ht)]

theorem residual_mark (r : ℝ) (hr : r ≤ 51/50) :
    -5+4*r+1/10 < -(4/5) ∧ -2+r+1/10 < -(4/5) := by
  constructor <;> linarith

theorem residual_product (r : ℝ) (hr : r ≤ 51/50) :
    -5+3*r+1/25 < -(9/5) ∧ -2+1/25 < (-(9/5) : ℝ) := by
  constructor <;> linarith

theorem comparison_margin : 4*(50/51 : ℝ)-4= -(4/51) := by norm_num

theorem loss_budget : 6*(1/1000 : ℝ)+1/50 < 1/25 := by norm_num

theorem weighted_interval : 2*(51/50 : ℝ)+1-2=26/25 := by norm_num

end UnifiedTheory.Audit.WilsonRunningPowerBounds

