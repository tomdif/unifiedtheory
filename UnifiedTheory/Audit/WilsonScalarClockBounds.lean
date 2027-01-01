/-
  Scalar identities for angular signs, inversion and selecting a distance.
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
namespace UnifiedTheory.Audit.WilsonScalarClockBounds
open Finset
open scoped RealInnerProductSpace


theorem fourth_mode (x : ℝ) :
    2*(1+2*x^2)^2-1=1+8*x^2+8*x^4 := by
  ring

theorem eighth_mode (x : ℝ) :
    2*(1+8*x^2+8*x^4)^2-1=1+32*x^2+160*x^4+256*x^6+128*x^8 := by
  ring

theorem opposite_sign (a b : ℝ) (ha : a=0)
    (h1 : 0 ≤ a+b) (h2 : 0 ≤ a-b) : b=0 := by
  linarith

theorem leading_coefficient (a b : ℝ)
    (h : 128*a=0) (hc : 8*b+8*a=0) :
    a=0 ∧ b=0 := by
  constructor <;> linarith

theorem derivative_weight (U A B : ℝ)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (h : A < B) :
    (U+A)^2 < (U+B)^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*U+A+B by linarith)]

theorem proper_time_cost (s u : ℝ) (hu : 0 < u) :
    s ≤ u+s^2/(4*u) := by
  have h1 : s-u ≤ s^2/(4*u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*u-s)]
  linarith

theorem local_mass_upper (N w r : ℝ)
    (hr : 0 < r) (h : r*w ≤ N) : w ≤ N/r := by
  rw [le_div_iff₀ hr]
  linarith

theorem one_energy_exclusion (M a w : ℝ) (hM : 0 < M) (ha : 0 < a)
    (hw : 0 ≤ w) (h : M^2*a*w ≤ 0) : w=0 := by
  by_contra hne
  exact (not_lt_of_ge h) (mul_pos (by positivity) (lt_of_le_of_ne hw (Ne.symm hne)))

theorem fraction_bounds (A q w : ℝ)
    (hq : 0 < q) (hq' : q < 1)
    (hlo : q*w ≤ A) (hhi : A ≤ w+q*(1-w)) :
    (A-q)/(1-q) ≤ w ∧ w ≤ A/q := by
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < 1-q)]
    nlinarith
  · rw [le_div_iff₀ hq]
    nlinarith

theorem envelope_one (k : ℝ) (hk : 0 ≤ k) :
    (1+k*1)/(1+k)=1 := by
  have hp : 0 < 1+k := by linarith
  rw [mul_one,div_self hp.ne']

theorem envelope_bound (p q k : ℝ)
    (hq : q < 2) (hk : 0 ≤ k)
    (h : 2 ≤ (p+k*q)/(1+k)) : k ≤ (p-2)/(2-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 2-q)]
  rw [le_div_iff₀ (by linarith : 0 < 1+k)] at h
  nlinarith

theorem envelope_saturation (p q k : ℝ)
    (hk : 0 ≤ k) (h : (2-q)*k=p-2) :
    (p+k*q)/(1+k)=2 := by
  rw [div_eq_iff (show 1+k ≠ 0 by linarith)]
  nlinarith

theorem threshold_nine (k : ℝ) (hk : 0 ≤ k)
    (h : 2 ≤ (9+k)/(1+k)) : k ≤ 7 := by
  rw [le_div_iff₀ (by linarith : 0 < 1+k)] at h
  linarith

theorem profile_upper (d r : ℝ) (hr : r ≠ 0) :
    r^2*(1/r^8+d^6/r^2)=1/r^6+d^6 := by
  field_simp

theorem leading_constant :
    (4:ℝ)*(3/512)*(8/105)*5040 = 9 ∧ (3:ℝ)/512/6=1/1024 := by
  norm_num

theorem slope_upper (k u v : ℝ) (hk : 0 ≤ k) (h : u ≤ v) :
    (u+k*v)/(1+k) ≤ v := by
  rw [div_le_iff₀ (show 0 < 1+k by linarith)]
  nlinarith

end UnifiedTheory.Audit.WilsonScalarClockBounds

