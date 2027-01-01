/-
  Trace and information bounds for the transmission of a skew vector.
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
namespace UnifiedTheory.Audit.WilsonSkewChannelPower
open Finset
open scoped RealInnerProductSpace


theorem conditional_variance (x e : ℝ) (h : 1-e ≤ x) :
    1-x^2 ≤ 2*e := by nlinarith [sq_nonneg (1-x)]

theorem trace_loss (r e t d : ℝ) (ht : 0<t)
    (h : 1-2*e/t ≤ r+(1-r)*4*t*d) :
    t*(1-r)*(1-4*t*d) ≤ 2*e := by
  have he : 1-(r+(1-r)*4*t*d) ≤ 2*e/t := by linarith
  rw [le_div_iff₀ ht] at he
  linarith

theorem rank_rate (ρ e d : ℝ) (hd : 0 < d)
    (h : 1-2*e/(1/(8*d)) ≤ ρ^2+(1-ρ^2)*4*(1/(8*d))*d) :
    (1-ρ^2)/(32*d) ≤ e := by
  have h1 := trace_loss _ _ _ _ (by positivity) h
  have h2 : 4 * (1/(8*d))*d = 1/2 := by field_simp; norm_num
  rw [h2] at h1
  field_simp at h1 ⊢
  linarith

theorem partial_sum_cost (m e s : ℝ) (hm : 0 < m)
    (h : 1-2*e/(1/(4*m)) ≤ s/m) :
    (m-s)/(8*m^2) ≤ e := by
  field_simp at h ⊢
  linarith


theorem fill_budget (a b u v r : ℝ) (hr : 0≤r)
    (hc : b≤1-a) (ha : u+r*(1-a)≤v) :
    u+r*b ≤ v := by nlinarith

theorem paired_variance (e v c : ℝ) (hv : v≤1) (hc : 0≤c)
    (h : 4*e^2 ≤ 2*v-2*c) :
    e ≤ 1/Real.sqrt 2 := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have ha : (e*Real.sqrt 2)^2 ≤ 1 := by
    rw [mul_pow,h2]
    linarith
  nlinarith

theorem entropy_coefficient : 0 ≤ 1-1/Real.sqrt 2 := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 := Real.sqrt_nonneg 2
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  nlinarith

theorem single_row (m r e : ℝ) (he : (1-1/Real.sqrt 2)*m ≤ e)
    (h : 2*r ≤ m) : 2*(1-1/Real.sqrt 2)*r ≤ e := by
  linarith [mul_le_mul_of_nonneg_left h entropy_coefficient]

theorem copied_letter (n : ℝ) (h : 0 < n) :
    1-(n^2-n)/n^2 = 1/n := by field_simp; ring

theorem event_cost (d D p : ℝ) (hd : 0 < d) (h : d≤D) (hp : 0≤p) :
    p/D ≤ p/d :=
  div_le_div_of_nonneg_left hp hd h

theorem bound_exponent (d a z : ℝ) (hd : 10 < d)
    (h : a+z < (d-10)/(d+10)) :
    (d/2+5)*(a+z+1) < d := by
  rw [lt_div_iff₀ (by linarith)] at h
  linarith

end UnifiedTheory.Audit.WilsonSkewChannelPower
