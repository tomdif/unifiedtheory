/-
  Strong gauge approximation, harmonic control and elementary power comparisons.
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
namespace UnifiedTheory.Audit.WilsonStrongGaugeChecks
open Finset
open scoped RealInnerProductSpace


theorem kernel_mixture (n : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range n, (a i - a (i+1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    ring

theorem gauge_filter (x y z s k : ℝ)
    (h : s=y+z) (h' : s=x-k) : x-y=z+k := by linarith

theorem positive_link (x y : ℝ) (h : x^2+y=1) (hx : 0 ≤ x) (hu : x ≤ 1) :
    1-x ≤ y := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem overlap_fraction (a r : ℝ) (hr : 0 ≤ r) (h : r ≤ a) :
    a^4-(a-r)^4 ≤ 4*r*a^3 := by
  have h' : 0 ≤ a := le_trans hr h
  have h1 : 0 ≤ (r^2)*((a-r)^2+2*a*(a-r)+3*a^2) := by
    have ha : 0 ≤ a-r := sub_nonneg.mpr h
    positivity
  linarith

theorem mean_residual (a b c : ℝ) (h : a ≤ b) (h' : b ≤ c) :
    a-b+b-c ≤ 0 := by linarith

theorem positive_compression (a b x : ℝ) (h : 0 ≤ x) (hab : a ≤ b) :
    a*x ≤ b*x := mul_le_mul_of_nonneg_right hab h

theorem comparison_ratio (x z a u : ℝ) (hz : 0 < z)
    (h : x ≤ u*a) (k : a ≤ z) (hu : 0 ≤ u) :
    x/z ≤ u := (div_le_iff₀ hz).mpr (le_trans h (mul_le_mul_of_nonneg_left k hu))

theorem gauge_decay : (1:ℝ)/10000000-(1/100)*(3/16) < -1/600 := by norm_num

theorem polynomial_error : (63:ℝ)/10000000-1/600 < -1/1000 := by norm_num

theorem conditional_error : (-100:ℝ)+31 < -100/2 := by norm_num

theorem covariance_loss : (2:ℝ)/100-2 < -1/16 := by norm_num

theorem drift_loss : (1:ℝ)/100+1/10000000-1/8 < -1/16 := by norm_num

theorem product_hoelder : (1:ℝ)/64+7/32+1/16 < 1/3 := by norm_num

theorem energy_exponent : (1:ℝ)+1/8 < 2 := by norm_num

end UnifiedTheory.Audit.WilsonStrongGaugeChecks
