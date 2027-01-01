/-
  Selected scalar steps in the quotient overlap test.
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
namespace UnifiedTheory.Audit.WilsonQuotientOverlapBounds
open Finset
open scoped RealInnerProductSpace


theorem orbit_sandwich (h t c : ℝ) (lo : c*t ≤ h) (hi : h ≤ t) :
    h^2 + c*t^2 ≤ (1+c)*t*h := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem overlap_excess (h t v : ℝ) (hv : 0 ≤ v) (hi : h ≤ t) (ht : v ≤ t) :
    h*(t-v) ≤ t^2-v^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr ht),
             mul_nonneg hv (sub_nonneg.mpr ht)]

theorem unit_reading (u v : ℝ) :
    (u^2-v^2)^2 + (2*u*v)^2 = (u^2+v^2)^2 := by ring

theorem diagonal_centering (p q x y m : ℝ) :
    (p+q)*(p*(x-m)^2+q*(y-m)^2) - p*q*(x-y)^2 =
      (p*(x-m)+q*(y-m))^2 := by ring

theorem two_weights (u v b d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : b+d = 2) :
    4*u^2*v^2/(u+v)^2 ≤ u^2*v^2/(u^2+v^2)*b^2+u*v/2*d^2 := by
  have hh : (u+v)^2 * (2*u*v*b^2+(u^2+v^2)*d^2) -
       8*u*v*(u^2+v^2) = (2*u*v*b-(u^2+v^2)*d)^2 := by
    rw [show d = 2-b by linarith]
    ring
  field_simp
  nlinarith [sq_nonneg (2*u*v*b-(u^2+v^2)*d)]

theorem reading_cap (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : 4*u^2*v^2/(u+v)^2 ≤ 1/16) : (8*u-1)*v ≤ u := by
  have hs := (div_le_iff₀ (show 0 < (u+v)^2 by positivity)).mp h
  have h' : 8*u*v ≤ u+v := by
    by_contra! hn
    have hc := mul_pos (sub_pos.mpr hn) (show 0 < 8*u*v+(u+v) by positivity)
    nlinarith
  linarith

theorem perron_floor (a : ℝ) (h : (353:ℝ)/1000*(1-1/32) ≤ a) :
    341/1000 ≤ a := by linarith

theorem clock_ratio (a : ℝ) (h : 341/1000 ≤ a) :
    1 < (17/50)*(8*a-1)^2 := by
  nlinarith [sq_nonneg (a-341/1000)]

theorem polynomial_slack (a : ℝ) :
    27/20*(a+1/32)-7/20 < a^2*(1+(17/50)^2*(8*a-1)^2) := by
  nlinarith [sq_nonneg (a*(8*a-1)-5/8), sq_nonneg (a-2989/8624)]

theorem second_moment (a w x : ℝ)
    (hw : w ≤ 27/20*(a+1/32)-7/20) (hx : 0 ≤ x)
    (h : x*(8*a-1)^2 ≤ 1) :
    (w-a^2)*x ≤ a^2*(17/50)^2 := by
  have hs := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_le_of_lt hw
    (polynomial_slack a))) hx
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ a^2*(17/50)^2 by positivity)
  linarith

theorem small_overlap (w a : ℝ)
    (hw : w ≤ 1353/1000*(a+1/128)-353/1000) :
    w < (1+17/50)*a^2 := by
  nlinarith [sq_nonneg (a-1353/2680)]

theorem trace_ratio (w a : ℝ)
    (hw : w ≤ 27/20*(a+1/32)-7/20) :
    w < (3/2)*a^2 := by
  nlinarith [sq_nonneg (a-9/20)]

theorem pair_price (a u v : ℝ) (ha : 341/1000 ≤ a)
    (hu : u ≤ a) (hv : v ≤ u) (hn : 0 ≤ v)
    (h : (8*u-1)*v ≤ u) :
    u*v*(8*a-1) ≤ a^2 := by
  by_cases hsmall : u ≤ 1/4
  · have hp : u*v ≤ (1/4)^2 := by
      rw [pow_two]
      exact mul_le_mul hsmall (hv.trans hsmall) hn (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 8*a-1 by linarith),
               sq_nonneg (a-1/4)]
  · have hl : 0 ≤ 8*a*u-a-u := by
      nlinarith [mul_nonneg (show 0 ≤ a-1/4 by linarith) (show 0 ≤ u-1/4 by linarith)]
    have hk := mul_nonneg (sub_nonneg.mpr hu) hl
    have hm := mul_le_mul_of_nonneg_left h
      (show 0 ≤ u*(8*a-1) by
        exact mul_nonneg (hn.trans hv) (by linarith))
    apply le_of_mul_le_mul_left _ (show 0 < 8*u-1 by linarith)
    nlinarith

theorem six_periods : (3/2:ℝ)*(17/50)^5 < (341/1000)^2/12 := by norm_num

end UnifiedTheory.Audit.WilsonQuotientOverlapBounds

