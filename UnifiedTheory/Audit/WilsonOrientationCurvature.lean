/-
Scalar and finite-sum steps of WILSON_ORIENTATION_CURVATURE.md.
The geometric and measure-theoretic inputs are hypotheses here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonOrientationCurvature

theorem row_or_difference {x y d : ℝ} (hx : 0 ≤ x)
    (h : (2 * (x - y)) ^ 16 ≤ d * x ^ 15) :
    x ≤ 2 * y ∨ x ≤ d := by
  by_cases hi : x ≤ 2 * y
  · exact Or.inl hi
  by_cases hz : x = 0
  · left
    have hn : 0 < (2 * (x - y)) ^ 16 := pow_pos (by linarith) _
    rw [hz] at h hn
    norm_num at h
    linarith
  right
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have h1 : x ^ 16 ≤ d * x ^ 15 :=
    le_trans (pow_le_pow_left₀ hx (show x ≤ 2 * (x - y) by linarith) 16) h
  apply le_of_mul_le_mul_right _ (pow_pos hp 15)
  convert h1 using 1
  ring

theorem shift_comparison {x y u v d : ℝ}
    (h : x ≤ 2 * y ∨ x ≤ d) (hu : u ≤ d) (huv : v ≤ u)
    (hy : y ≤ v) (hd : 0 ≤ d) : x ≤ 2 * d := by
  rcases h with h | h <;> linarith

theorem row_budget {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {u : ℝ}
    (hc : ∀ i ∈ s, |a i| ≤ -b i)
    (hp : 0 ≤ u + ∑ i ∈ s, b i) :
    ∑ i ∈ s, |a i| ≤ u := by
  have h := sum_le_sum hc
  rw [sum_neg_distrib] at h
  linarith

theorem denominator {r t : ℝ} (ht : -1 ≤ t) (ht1 : t ≤ 1) (hr : 0 ≤ r) :
    (1 + r ^ 2) * ((1 - t) / 2) ≤ 1 - 2 * r * t + r ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg (r - 1)) (show 0 ≤ t + 1 by linarith),
             mul_nonneg hr (sub_nonneg.mpr ht1)]

theorem angular_cost {s x y z : ℝ} (hs1 : s ≤ 1)
    (hz : 0 ≤ z) (h : s * (x - z) ≤ 2 * (y - z)) :
    s * x ≤ 2 * y := by
  nlinarith [mul_le_mul_of_nonneg_right hs1 hz]

theorem remove_averaging {s x u h : ℝ} (hx : 0 ≤ x) (hu : u ≤ 4 * s ^ 2)
    (hh : s ^ 2 * x ≤ h) : u * x ≤ 4 * h := by
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem two_orientations {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem reflected_signs {h pos neg x y : ℝ}
    (ha : pos ≤ h * x) (hb : neg ≤ h * y) :
    2 * (pos + neg) ≤ 2 * h * (x + y) := by linarith

end UnifiedTheory.Audit.WilsonOrientationCurvature
