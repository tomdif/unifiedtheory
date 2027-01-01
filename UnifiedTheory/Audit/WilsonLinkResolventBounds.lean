/-
  Scalar and Hilbert space steps in the local resampling comparison.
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
namespace UnifiedTheory.Audit.WilsonLinkResolventBounds
open Finset
open scoped RealInnerProductSpace


theorem axial_face (d : ℝ) (h : 0 ≤ d) (k : d ≤ 2) :
    -(1 + d) ≤ 3 * (1 - d^2/2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 2+3*d/2 by positivity)]

theorem ordered_cost (b : ℝ) (hb : 0 < b) :
    18 * (1/(6*b)) * (1/6)^2 = 1/(12*b) := by
  field_simp
  ring

theorem angular_square (t r : ℝ) (ht : -1 < t) :
    3 + r*t - ((1-t^2)*2/(1+t)^2 + (5*t-r*(1-t^2))/(1+t)) =
      r + 1/2 + (1-t)/(2*(1+t)) := by
  have hh : 0 < 1+t := by linarith
  field_simp
  ring

theorem radial_reflection (z x : ℝ) :
    z - x/2 = 2/3*(z-3*x/2)+1/3*(z+3*x/2) := by ring

theorem cross_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y a b : E) :
    -(‖a‖^2 + ‖b‖^2)/2 ≤ ⟪y+a,y+b⟫ := by
  have h := sq_nonneg ‖(y+a)+(y+b)‖
  have k := sq_nonneg ‖a+b‖
  rw [norm_add_sq_real] at h k
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm a y] at h
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

theorem projection_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 2 * ⟪x,y⟫ - ‖y‖^2 ≤ ‖x‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem star_rate (b : ℝ) (hb : 0 < b) :
    (3/8)/(3/8+6*b) = 1/(1+16*b) := by
  field_simp
  ring

theorem variance_smoothing (x y m q r : ℝ) (hm : 0 < m) (hq : 0 < q)
    (hr : 0 < r) :
    r/(q+r/m^2) * x^2 ≤ m^2 * (x-y)^2 + (r/q) * y^2 := by
  field_simp
  nlinarith [sq_nonneg (m^2*q*(x-y)-r*y)]

theorem resolvent_difference (s x q m : ℝ) (hs : 0 < s) (hx : 0 ≤ x)
    (hq : 1 ≤ q) (hm : 0 < m) :
    (q+x/m^2)/(q+x/m^2+s*x) - 1/(1+s*x) ≤ (q-1)/4 + 1/(s*m^2) := by
  have hq' : 0 < q := by linarith
  apply (sub_le_iff_le_add).mpr
  rw [div_le_iff₀ (by positivity : 0 < q+x/m^2+s*x)]
  have h1 : 1/(1+s*x) + (q-1)/4 + 1/(s*m^2) ≥ 0 := by
    have : 0 ≤ q-1 := by linarith
    positivity
  have h2 := mul_nonneg h1 (show 0 ≤ x/m^2 by positivity)
  have h3 : q + x/m^2 ≤ ((q-1)/4 + 1/(s*m^2) + 1/(1+s*x)) * (q+s*x) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ s*m^2*(q-1) by
                 exact mul_nonneg (by positivity) (by linarith))
                  (sq_nonneg (1-s*x)),
               mul_nonneg (show 0 ≤ s*m^2*(q-1) by
                 exact mul_nonneg (by positivity) (by linarith))
                 (show 0 ≤ (q-1)*(1+s*x) by
                   exact mul_nonneg (by linarith) (by positivity)),
               show 0 ≤ q*(1+s*x) by positivity]
  linarith

theorem budget_critical (I J M s : ℝ) (hI : 0 < I) (hm : 0 < M)
    (h : J + s^2*M = I) :
    (I^2/I-J)/(8*M) = s^2/8 := by
  rw [show I^2/I = I by field_simp]
  field_simp
  linarith

theorem green_diagonal (x y g : ℝ) (hg : 0 ≤ g) :
    2*g*x*y ≤ g*x^2+g*y^2 := by
  nlinarith [mul_nonneg hg (sq_nonneg (x-y))]

theorem torsion_identity (x y t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    (x-y)^2 - (t-u)*(x^2/t-y^2/u) = t*u*(x/t-y/u)^2 := by
  field_simp
  ring

end UnifiedTheory.Audit.WilsonLinkResolventBounds
