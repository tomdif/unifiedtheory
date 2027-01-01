/-
  Side lengths and the entropy induction for finite chart estimates.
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
namespace UnifiedTheory.Audit.WilsonChartEntropyBounds
open Finset
open scoped RealInnerProductSpace


theorem log_margins :
    let x : ℝ := 1/128
    let d : ℝ := 1/100000
    4*x+8*d < 1 ∧ 10*x+18*d+x/2 < 11*x ∧
    23*x/2+2*d < 12*x ∧ 5*d < x/4 ∧ 6*d < x/4 := by norm_num

theorem prior_volume (m D r V A : ℝ)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : m*r ≤ D) (hv : V ≤ m^4 * (r^4*A)) :
    V ≤ D^4*A := by
  have u := pow_le_pow_left₀ (mul_nonneg hm hr) h 4
  rw [mul_pow] at u
  exact hv.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right u hA)

theorem net_volume (n r D B a : ℝ)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (ha : 0 ≤ a) (h : n*r ≤ B*D) :
    n^4 * (r^4*a) ≤ B^4 * D^4*a := by
  have H := pow_le_pow_left₀ (mul_nonneg hn hr) h 4
  rw [mul_pow,mul_pow] at H
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right H ha

theorem pay_prior (a h D u d b : ℝ)
    (hh : h ≤ a*(u+d))
    (hd : b ≤ a) (hk : 0 ≤ d) (hw : D ≤ h + b*d) :
    D ≤ a*(u+2*d) := by
  linarith [mul_le_mul_of_nonneg_right hd hk]

theorem chart_step (A B f h : ℝ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hh : 0 ≤ h) (hf : f ≤ B^30*A*h) :
    f ≤ B^100*A*h := by
  have H : B^30 ≤ B^100 := pow_le_pow_right₀ hB (by norm_num)
  exact hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hA) hh)

theorem step_budget (t u : ℝ) (h : u/128 ≤ 3*t) :
    100*u ≤ 38400*t := by linarith

theorem finite_tail (t : ℝ) (h : 1000 ≤ t) :
    50006*t - t^3 ≤ -t^3/4 := by
  have H : 1000000 ≤ t^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right H (by linarith : 0 ≤ t)]

theorem local_fraction :
    (4 : ℝ)*(3/2)+50000 < 4*20000 := by norm_num

theorem cutoff_saving (t : ℝ) (h : 1000 ≤ t) :
    100*(4/3)*t-t^3/10 ≤ -t^3/12 := by
  have H : 1000000 ≤ t^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right H (by linarith : 0 ≤ t)]

theorem count_pressure (x y a t h d : ℝ) (ha : t*a = 1/2)
    (ht : 0 ≤ t) (hy : y ≤ x+a*d) (hh : h ≤ t*y-d) :
    h ≤ t*x-d/2 := by
  have h0 : t*a*d = (1/2)*d := by rw [ha]
  linarith [mul_le_mul_of_nonneg_left hy ht]

end UnifiedTheory.Audit.WilsonChartEntropyBounds

