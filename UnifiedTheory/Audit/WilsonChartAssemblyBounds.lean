/-
  Cost of correcting the assembled chart, and line estimates.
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
namespace UnifiedTheory.Audit.WilsonChartAssemblyBounds
open Finset
open scoped RealInnerProductSpace


theorem edge_cost (t m s L r : ℝ) (ht : 0 ≤ t) (hm : 0 ≤ m) (hs : 0 < s)
    (hL : 0 ≤ L) (h : L ≤ m*s) (hr : r ≤ t*m/s) :
    L*r ≤ m^2*t := by
  apply (mul_le_mul_of_nonneg_left hr hL).trans
  rw [← mul_div_assoc, div_le_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ht hm)]

theorem gauge_charge (a b w : ℝ) :
    a*w-b*w = (a-b)*w := by ring

theorem overlap_absorb (t m a : ℝ) (hm : 0 ≤ m)
    (hu : a*t ≤ 1/2) (h : m ≤ t+a*t*m) : m ≤ 2*t := by
  linarith only [h,mul_le_mul_of_nonneg_right hu hm]

theorem primitive_scale (s m t L : ℝ) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hs : 0 < s) (h : L ≤ m*s) :
    t + L*(m*t/s) ≤ 2*m^2*t := by
  have hm' : 0 ≤ m := by linarith
  have hu : L*(m*t/s) ≤ m^2*t := by
    rw [← mul_div_assoc,div_le_iff₀ hs]
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hm' ht)]
  nlinarith only [hu, mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hm) ht]

theorem signed_step (p q a b : ℝ) :
    q*(a+b)-p*a-(q-p)*a=q*b := by ring

theorem line_cost (g n : ℝ) (hn : 0 ≤ n) (h : g*n ≤ 1) :
    n+g*n^2 ≤ 2*n := by
  nlinarith only [mul_le_mul_of_nonneg_right h hn]

theorem combined_root_cost (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a^2 ≤ x*y) : 2*|a| ≤ x+y := by
  by_contra! hh
  have ht := mul_self_lt_mul_self (by linarith : 0 ≤ x+y) hh
  nlinarith only [ht,h,sq_abs a,sq_nonneg (x-y)]

end UnifiedTheory.Audit.WilsonChartAssemblyBounds

