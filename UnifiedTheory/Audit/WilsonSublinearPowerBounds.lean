/-
  Affine power estimates, relative errors and recovery of one coefficient.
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
namespace UnifiedTheory.Audit.WilsonSublinearPowerBounds
open Finset
open scoped RealInnerProductSpace


theorem chart_margin (s e : ℝ) (hs : 0 < s) (he : e ≤ s/20) :
    -1+(1-s)+2*e < 0 := by linarith

theorem relative_powers (a s : ℝ) (h : a=1-s) (hs : 0 < s) :
    (-1-3*a=-4*a-s) ∧ (-2-2*a=-4*a-2*s) ∧ -1-3*a < -4*a := by
  constructor
  · linarith
  · constructor <;> linarith

theorem subscale_reading (a t : ℝ) (ha : a ≤ 1) (ht : t ≤ a) :
    (a-1)+2*t-2*a ≤ a-1 ∧ -1+t ≤ a-1 ∧ -2+2*t ≤ a-1 := by
  constructor
  · linarith
  · constructor <;> linarith

theorem endpoint_pressure (s : ℝ) :
    -4*((1-s)/2)+1= -1+2*s ∧
    -4*((1-s)/2)-1= -3+2*s ∧
    -8*((1-s)/2)= -4+4*s ∧
    -6*((1-s)/2)= -3+3*s := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem geometric_recovery (s : ℝ) (hs : s < 1/4) :
    2-4*(1-s) = -2+4*s ∧ -2+4*s < 0 := by
  constructor <;> linarith

theorem margin_for_measure (a : ℝ) (ha : a < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1/4 ∧ -1+2*s+a < 0 := by
  refine ⟨min (1/8) ((1-a)/4), ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · linarith only [ha,min_le_right (1/8) ((1-a)/4)]

theorem coefficient_difference (b c d r s x : ℝ) (hb : 0 < b)
    (hu : |x-c/b| ≤ r) (hv : |x-d/b| ≤ s) : |c-d| ≤ b*(r+s) := by
  have ht : |(c-d)/b| ≤ r+s := by
    rw [sub_div,show c/b-d/b=-(x-c/b)+(x-d/b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact add_le_add hu hv
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb] at ht
  rwa [mul_comm b]

theorem fourth_price (b y f : ℝ) (h : y=f+b*y^2/2) :
    y^2=f^2+b*y^2*(y+f)/2 := by
  have hu := congrArg (fun z : ℝ => z*(y+f)) h
  dsimp at hu
  linarith

end UnifiedTheory.Audit.WilsonSublinearPowerBounds

