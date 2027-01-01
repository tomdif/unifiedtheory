/-
  Fixed-order counting and growth conditions for the chart induction.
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
namespace UnifiedTheory.Audit.WilsonFlowOrderBounds
open Finset
open scoped RealInnerProductSpace


theorem product_order (i j : ℕ) : i/2+j/2 ≤ (i+j)/2 := by omega

theorem force_slots (k n : ℕ) (hk : 1 ≤ k) (hn : 5 ≤ n) :
    3 ≤ min k 3 + n/2 := by omega

theorem mark_slots (k n : ℕ) (hk : 2 ≤ k) (hn : 5 ≤ n) :
    4 ≤ min k 3 + n/2 := by omega

theorem input_power (n s d : ℝ) (hn : 1 ≤ n) (hs : 0 < s)
    (hu : s < 1/4) (hd : 2*d ≤ n) :
    -n+(2-s)*d+(n+2)*(s/1000) < -(s/4)*n := by
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2-s by linarith),
    mul_le_mul_of_nonneg_right hn hs.le, hs]

theorem time_depth (n s : ℝ) (hs : 0 < s) (hn : 64/s ≤ n) :
    16 ≤ s/4*n := by
  have h := (div_le_iff₀ hs).mp hn
  linarith

theorem enlargement (a s x : ℝ) (ha : a < 2-2*s)
    (hs : 0 < s) (hx : x=s/100000) : a+5*x ≤ 2-s := by linarith

theorem room_for_restriction (s w x : ℝ) (hs : 0 < s) (hu : s < 1/4)
    (hw : w=s/1000) (hx : x=s/100000) :
    10*x+x/4 < 11*x ∧ 12*x < w/2 ∧ -1+24*x < 0 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem oscillation_margin (a x : ℝ) :
    11*x+3*((a+x)-(a+5*x)) = -x := by ring

theorem predicted_price (r s w : ℝ) (hs : 0 < s) (hu : s < 1/4)
    (hw : w=s/1000) (hr : r ≤ 2-2*s) :
    -12+4*r+3*w < -(s/4) ∧ -2+5*w+r < -(s/4) := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonFlowOrderBounds

