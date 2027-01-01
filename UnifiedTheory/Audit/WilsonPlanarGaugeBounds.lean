/-
  Scalar steps for the transverse-plane gauge estimate and the response.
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
namespace UnifiedTheory.Audit.WilsonPlanarGaugeBounds
open Finset
open scoped RealInnerProductSpace


theorem projected_square (x v : ℝ) (hx : x^2 ≤ v) (a : ℝ) :
    (a*x)^2 ≤ a^2*v := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg a)

theorem greedy_capture (x m b : ℝ) (hl : 2*m ≤ x) (hu : x ≤ b+m) : x ≤ 2*b := by
  linarith

theorem greedy_stop (x m b : ℝ) (hl : 2*m ≤ x) (hu : x ≤ b+m) : m ≤ b := by
  linarith

theorem response_cost (z s f : ℝ)
    (hz : 0 ≤ z) (h : z ≤ s+f*z) (hf : f ≤ 1/2) :
    z ≤ 2*s := by
  nlinarith

theorem first_failure (A b r k e : ℝ)
    (h : b < A) (h0 : A ≤ e+k*r) (he : e ≤ b/2) :
    b/2 < k*r := by linarith

theorem exceptional_count {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (b K : ℝ) (hb : 0 ≤ b) (h : ∀ i ∈ s, b ≤ z i)
    (hu : (∑ i ∈ s, (z i)^2) ≤ K) : (s.card:ℝ)*b^2 ≤ K := by
  have he : (∑ _i ∈ s, b^2) = (s.card:ℝ)*b^2 := by simp
  rw [← he]
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro i hi
  exact pow_le_pow_left₀ hb (h i hi) 2

theorem corner_bound (t : ℝ) (ht : 0 < t) :
    2*t*(8*(t-1))/t^4 ≤ 16/t^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 ≤ t^3 by positivity]

theorem four_staples (b : ℝ) (hb : b < 1/24) :
    1 < 4*(1-6*b)-2 := by linarith

theorem annulus_decay (x y C e : ℝ) (hc : 0 ≤ C)
    (h : x ≤ C*(y-x)+e) : x ≤ (C*y+e)/(1+C) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+C)]
  linarith

theorem contraction_factor (C : ℝ) (hc : 0 ≤ C) :
    0 ≤ C/(1+C) ∧ C/(1+C) < 1 := by
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity : 0 < 1+C)]
    linarith

theorem resampling_transfer (x y z b : ℝ) (hb : 0 ≤ b)
    (hx : x ≤ 2*b) (hy : y ≤ 12*b) (hz : z ≤ b) :
    x+y+z ≤ 17*b := by linarith

theorem profile_interval_weight (m r b : ℝ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : (b+m-1)^2 = m^2+r^2) : b ≤ r := by
  have hi := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hr)
  by_contra! hb
  have hh : 0 < (b-r)*(b+r+2*m-2) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem inverse_plateaus (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1/(min 1 (min a b)) ≤ 1+1/a+1/b := by
  have h1 : 0 ≤ 1/a := by positivity
  have h2 : 0 ≤ 1/b := by positivity
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    rcases le_total 1 a with i | i
    · rw [min_eq_left i]
      linarith
    · rw [min_eq_right i]
      linarith
  · rw [min_eq_right h]
    rcases le_total 1 b with i | i
    · rw [min_eq_left i]
      linarith
    · rw [min_eq_right i]
      linarith

theorem charge_interval (a b q X : ℝ) (h : a < b) (hq : 0 < q)
    (hc : 8 ≤ (2*q/(b-a))*(6*X)) :
    2*(b-a)/(3*q) ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h)] at hc
  rw [div_le_iff₀ (by positivity : 0 < 3*q)]
  linarith

theorem half_cost (q : ℝ) :
    2*((1:ℝ)/2-0)/(3*q) = 1/(3*q) := by ring

theorem full_allowance (q : ℝ) :
    (1-3/10)/(3*q) = 7/(30*q) := by ring

theorem charge_ratio (q : ℝ) :
    1/(3*q) = (3/2)*(2/(9*q)) := by ring

end UnifiedTheory.Audit.WilsonPlanarGaugeBounds

