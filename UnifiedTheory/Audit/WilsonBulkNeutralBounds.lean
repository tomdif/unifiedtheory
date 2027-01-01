/-
  Clock interpolation and decay recurrence, algebraic implications.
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
namespace UnifiedTheory.Audit.WilsonBulkNeutralBounds
open Finset
open scoped RealInnerProductSpace


theorem reciprocal_step (c r s t : ℝ) (hs : c+r*s ≠ 0)
    (ht : c+r*t ≠ 0) (hne : s ≠ t) :
    (1/(c+r*s)-1/(c+r*t))/(s-t) = -r/((c+r*s)*(c+r*t)) := by
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

theorem width_contact (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (2*(1-r)-t)/((1-r)^2+r*t) =
      -1/r+(1-r^2)/(r*((1-r)^2+r*t)) := by
  have h : 0 < (1-r)^2+r*t := by positivity
  field_simp
  ring

theorem reciprocal_extrapolation (t u c r : ℝ)
    (ht : 0 < t) (hu : t ≤ u) (hc : 0 ≤ c) (hr : 0 < r) :
    (c+r*u)/(c+r*t) ≤ u/t := by
  have hp : 0 < c+r*t := by positivity
  rw [div_le_div_iff₀ hp ht]
  nlinarith only [mul_le_mul_of_nonneg_left hu hc]

theorem third_difference_sign (x a b c m : ℝ)
    (hx : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) (hm : 0 ≤ m) :
    m*((x-a)*(x-b)*(x-c)) ≤ 0 := by
  have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
    (sub_nonpos.mpr hb)
  exact mul_nonpos_of_nonneg_of_nonpos hm
    (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hc))

theorem first_lagrange (x h a b : ℝ) (hh : h ≤ x)
    (ha : x < a) (hb : x < b) :
    1 ≤ ((a-h)*(b-h))/((a-x)*(b-x)) := by
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)), one_mul]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem even_lower_angle (Fh Ft Dh Dt t₂ t₃ y₂ y₃ L m n e : ℝ)
    (hL : 1 ≤ L) (ht : 0 ≤ Ft - Dt)
    (hc : L*Ft+m*t₂+n*t₃ ≤ Fh)
    (hd : Dh ≤ L*Dt+m*y₂+n*y₃+e)
    (h2 : -e ≤ m*(t₂-y₂)) (h3 : -e ≤ n*(t₃-y₃)) :
    Ft-Dt ≤ Fh-Dh+3*e := by
  nlinarith only [hc,hd,h2,h3,mul_le_mul_of_nonneg_right hL ht]

theorem odd_comparison (Ft Dt t₁ t₂ t₃ y₁ y₂ y₃ L m n e : ℝ)
    (hc : Ft ≤ L*t₁+m*t₂+n*t₃)
    (hd : L*y₁+m*y₂+n*y₃ ≤ Dt+e)
    (h1 : L*(t₁-y₁) ≤ e) (h2 : m*(t₂-y₂) ≤ e) (h3 : n*(t₃-y₃) ≤ e) :
    Ft-Dt ≤ 4*e := by linarith

theorem fold_upper (v w e : ℝ) (hw : 0 ≤ w) (h : (v+w)/2 ≤ e) :
    v ≤ 2*e := by linarith

theorem scaled_direction (s V M S : ℝ) (hs : 0 < s) (hS : 0 < S)
    (hv : V ≤ M/(S^6*s^2)) :
    s^2*V ≤ M/S^6 := by
  rw [le_div_iff₀ (by positivity)] at hv ⊢
  nlinarith only [hv]

theorem projection_budget (x y z h : ℝ)
    (hx : x ≤ h) (hy : y ≤ h) (hz : z^2 ≤ x*y) (hn : 0 ≤ x) :
    |z| ≤ |h| := by
  have hp : x*y ≤ h*h := by
    have hh := mul_le_mul_of_nonneg_left hy hn
    have hh' := mul_le_mul_of_nonneg_right hx (hn.trans hx)
    exact hh.trans hh'
  rw [← sq_le_sq]
  nlinarith

theorem oscillation_step (M N k a K : ℝ) (h : M ≤ a+k*N)
    (hk : 0 ≤ k) (hn : N ≤ K*a) (hc : k*K ≤ 1) (ha : 0 ≤ a) :
    M ≤ 2*a := by
  nlinarith only [h, mul_le_mul_of_nonneg_left hn hk,
    mul_le_mul_of_nonneg_right hc ha]

theorem iterate_oscillation (M : ℕ → ℝ) (C : ℝ) (hb : M 0 ≤ 2*C)
    (ht : ∀ n, M (n+1) ≤ C+M n/2) : ∀ n, M n ≤ 2*C := by
  intro n
  induction n with
  | zero => exact hb
  | succ n ih => linarith [ht n]

theorem matching_powers (r S : ℝ) (hr : 0 < r) (hS : 0 < S) (hs : S ≤ r) :
    1/(S^4*r^4) ≤ 1/(S^6*r^2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show S^2 ≤ r^2 by nlinarith) (show 0 ≤ S^4*r^2 by positivity)]

theorem integral_split (p a x y b e : ℝ)
    (hp : |p-a| ≤ b) (h : x-y=p-a) (hn : y ≤ e) :
    x+y ≤ b+2*e := by
  rw [abs_le] at hp
  linarith

end UnifiedTheory.Audit.WilsonBulkNeutralBounds
