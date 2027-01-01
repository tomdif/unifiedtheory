/-
  Window margins, Gaussian color coefficient and signs in pressure extrapolation.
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
namespace UnifiedTheory.Audit.WilsonLongerEnergyBounds
open Finset
open scoped RealInnerProductSpace


theorem positive_scale (s : ℝ) (hs : s < 1/4) : 0 < 2-2*s := by linarith

theorem low_order (s j : ℝ) (hs : s < 1/4) (hj : j ≤ 3) :
    2*j/(2-2*s)-4 < 0 := by
  rw [sub_neg,div_lt_iff₀ (positive_scale s hs)]
  linarith

theorem high_order (s j : ℝ) (h0 : 0 < s) (hs : s < 1/4) (hj : 4 ≤ j) :
    0 < 2*j/(2-2*s)-4 := by
  rw [sub_pos,lt_div_iff₀ (positive_scale s hs)]
  linarith

theorem interpolation_power (j a : ℝ) (ha : 0 < a) :
    -2*j+a*(2*j/a-4) = -4*a := by
  field_simp
  ring

theorem centered_squares (a b c : ℝ) :
    (3*(a*b+2*c^2)+6*a*b)/4-(3*a/2)*(3*b/2)=3*c^2/2 := by ring

theorem prediction_budget (r s w : ℝ) (hs : 0 < s)
    (hu : s < 1/4) (hw : w=s/1000) (hr : r ≤ 2-2*s) :
    -12+4*r+3*w < -(s/4) ∧ -2+5*w+r < -(s/4) ∧
    -1+2*w < -(s/4) := by refine ⟨?_,?_,?_⟩ <;> linarith

theorem spectrum_room (s e : ℝ) (h : s < e) : 1-e < 1-s := by linarith

theorem derivative_margin (s : ℝ) :
    -(2*(2-2*s))-1+2 = -3+4*s := by ring

end UnifiedTheory.Audit.WilsonLongerEnergyBounds

