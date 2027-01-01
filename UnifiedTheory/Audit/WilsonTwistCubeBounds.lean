/-
  Scalar estimates for the sector pair sum and single cube implication.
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
namespace UnifiedTheory.Audit.WilsonTwistCubeBounds
open Finset
open scoped RealInnerProductSpace


theorem folded_cost (x y c : ℝ) :
    2*(x^2+y^2-2*x*y*c) - (x^2+y^2-2*x*y*c^2)
      = (x-y)^2 + 2*x*y*(1-c)^2 := by ring

theorem prefix_two (x y a b : ℝ) (hx : 0 ≤ x)
    (h : 0 ≤ x+y) (ha : b ≤ a) (hb : 0 ≤ b) :
    0 ≤ a*x + b*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx, mul_nonneg hb h]

theorem pair_low (u c d : ℝ) (hc : 0 ≤ c) (hd : c ≤ u)
    (hp : 0 ≤ 1-c) (ht : d ≤ u) : (1-c)*d ≤ u-c^2 := by
  nlinarith [mul_le_mul_of_nonneg_left ht hp, mul_le_mul_of_nonneg_left hd hc]

theorem merge_cost (u x y : ℝ) :
    (u+x+y)^2-(x^2+y^2) - ((u+x+y)^2-(x+y)^2) = 2*x*y := by ring

theorem merge_gain (v x y w : ℝ) (h : x ≤ v-x-y)
    (hp : 0 ≤ x) (hw : y ≤ w) (hy : 0 ≤ y) :
    0 ≤ (v-x-y)*w-x*y := by
  nlinarith [mul_le_mul h hw hy (le_trans hp h)]

theorem pair_amgm (x y : ℝ) : x*y ≤ ((x+y)/2)^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem four_ticks : 16*((103:ℝ)/200)^8 < 1/12 := by norm_num

theorem five_ticks : 16*((7:ℝ)/12)^10 < 1/12 := by norm_num

theorem neutral_first (u Y : ℝ) (hy : 0 ≤ Y)
    (h : 2*u+2*Y ≤ (8+u+Y)/12) : u ≤ 8/23 := by linarith

theorem neutral_second (u Y : ℝ) (hy : 0 ≤ Y) (hu : u ≤ 8/23)
    (h : 2*u+2*Y ≤ (8+u^2+Y)/12) : u < 17/50 := by
  by_contra! hh
  have ht := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 24-(17/50+u) by linarith)
  nlinarith

theorem purity_tail (u : ℝ) (h : 0 ≤ u) :
    1-1/(1+u)^2 ≤ 2*u := by
  have hh : 0 < (1+u)^2 := by positivity
  rw [sub_le_comm, le_div_iff₀ hh]
  nlinarith [sq_nonneg u, pow_nonneg h 3]

theorem power_margin : 2*((17:ℝ)/50)^145 < 1/2^224 := by norm_num

theorem clocks_ordered : ((91:ℝ)/100-2/96)/(1-2/96) > 904/1000 := by norm_num

theorem rescale_loss (r t e : ℝ) (hr : 0 < r) :
    4 * (2*(t/r)) * (r*e/4) = 2*t*e := by field_simp

theorem transverse_tail (T e : ℝ) (hT : T ≤ 3/1000000)
    (he : e ≤ 1/100000000) : 7*T+8*e < 22/1000000 := by linarith

theorem rectangle_log (x y z e : ℝ) (h : x ≤ y*z)
    (hz : z ≤ e) (hy : 0 ≤ y) (hv : y*e ≤ 1/40) :
    x ≤ 1/40 := le_trans h (le_trans (mul_le_mul_of_nonneg_left hz hy) hv)

theorem terminal_rate :
    (9306742357:ℝ)/100000000/1800 - 3003/1000/1799 > 1/20 := by norm_num

end UnifiedTheory.Audit.WilsonTwistCubeBounds

