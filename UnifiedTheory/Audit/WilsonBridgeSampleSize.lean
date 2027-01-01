/-
  Sample-size, trace excess and modal bounds for rank-one bridge contributions.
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
namespace UnifiedTheory.Audit.WilsonBridgeSampleSize
open Finset
open scoped RealInnerProductSpace


theorem trace_excess (x y a h : ℝ) (hh : 0 ≤ h)
    (hy : y ≤ x + a*(1+h*x)) :
    1+h*y ≤ (1+a*h)*(1+h*x) := by
  nlinarith [mul_le_mul_of_nonneg_left hy hh]

theorem trace_iterate (x : ℕ → ℝ) (a h : ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hz : x 0 = 0)
    (step : ∀ i, x (i+1) ≤ x i + a*(1+h*x i))
    (n : ℕ) : 1+h*x n ≤ (1+a*h)^n := by
  induction n with
  | zero => simp [hz]
  | succ i hi =>
    rw [pow_succ, mul_comm _ (1+a*h)]
    exact (trace_excess _ _ a h hh (step i)).trans
      (mul_le_mul_of_nonneg_left hi (by positivity))

theorem upper_margin (t : ℝ) (h : t ≤ 27/200) :
    1/50 ≤ 1/8 * (5/4) - t := by linarith

theorem tail_margin (b t : ℝ) (hb : 0 ≤ b) (h : t ≤ 2) :
    b/1000 ≤ b/500 - t*(b/2500) := by nlinarith

theorem sample_lower_error (j n d : ℝ)
    (hj : j ≤ 2) (hn : 1000000 ≤ n*d) :
    100*j/(n*d) ≤ 1/5000 := by
  rw [div_le_iff₀ (by linarith : 0 < n*d)]
  linarith

theorem projected_plane (m b w : ℝ) (hb : 0 < b)
    (hw : 0 ≤ w) (hm : 9/10*b ≤ m) (hu : m*w ≤ b/500) :
    w ≤ 1/450 := by
  apply le_of_mul_le_mul_left _ hb
  nlinarith [mul_le_mul_of_nonneg_right hm hw]

theorem plane_margin : (5:ℝ)/64 + 1/450 < 81/1000 := by norm_num

theorem nodal_margin (x a : ℝ) (hx : 43/100 < x) (ha : a ≤ 81/1000) :
    81/100 < 1-a/x := by
  have : a/x < 19/100 := by
    rw [div_lt_iff₀ (by linarith : 0 < x)]
    linarith
  linarith

theorem large_ratio (u v x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (ha : u ≤ 5/4*x) (hb : 9/10*(x*y) ≤ v) :
    y/2 < v/u := by
  rw [lt_div_iff₀ hu]
  nlinarith [mul_pos hx hy, mul_le_mul_of_nonneg_right ha hy.le]

theorem small_ratio (u v x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 9/10*x ≤ u) (hb : v ≤ (x*y)/500) :
    v/u < y/2 := by
  rw [div_lt_iff₀ (by linarith : 0 < u)]
  nlinarith [mul_pos hx hy, mul_le_mul_of_nonneg_right ha hy.le]

end UnifiedTheory.Audit.WilsonBridgeSampleSize
