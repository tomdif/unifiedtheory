/-
  Margins for the joined chart and for converting local line estimates.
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
namespace UnifiedTheory.Audit.WilsonChartScaleBounds
open Finset
open scoped RealInnerProductSpace


theorem chart_budget (d s m e : ℝ) (hd : 0 < d)
    (hs : s=1-d/4) (hm : m ≤ 1/2-3*d/4) (he : e=d/500) :
    -1+e+2*m < -d ∧ e+m-s < -(1/2) ∧ e+m-s/2 < 0 ∧
      -1+m+s/2 ≤ -7*d/8 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem coarse_ratio (d L s : ℝ) (hl : L ≤ 3/2-d) (hs : s = 1-d/4) :
    L-s ≤ 1/2-3*d/4 := by linarith

theorem segment_chord_power (s r : ℝ) :
    2*(-1+(r-s)+s/2) = -2+2*r-s := by ring

theorem coupling_ceiling (a s : ℝ) (hs : s ≤ 1) (h : -1+2*(a-s)<0) :
    a < 3/2 := by linarith

theorem short_word_cost (n q a g : ℝ) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (h : g*n ≤ 1) (hq : q ≤ g*a+g^2*n*a) :
    q ≤ 2*g*a := by
  nlinarith only [hq,mul_le_mul_of_nonneg_right h (mul_nonneg hg ha)]

theorem partition_budget (n s c : ℝ) (hc : 0 ≤ c) (hs : 0 < s)
    (hn : s ≤ n) : (1+n/s)*c ≤ 2*(n/s)*c := by
  have hu : 1 ≤ n/s := (one_le_div hs).mpr hn
  exact mul_le_mul_of_nonneg_right (by linarith) hc

end UnifiedTheory.Audit.WilsonChartScaleBounds

