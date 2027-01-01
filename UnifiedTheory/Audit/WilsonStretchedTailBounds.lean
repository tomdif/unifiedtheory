/-
  Bounded tests, geometric reflection iteration and exceptional probabilities.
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
namespace UnifiedTheory.Audit.WilsonStretchedTailBounds
open Finset
open scoped RealInnerProductSpace

theorem clipped_slope (h a : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ha : 0 ≤ a) : 0 ≤ a*h*(1-h) ∧ a*h*(1-h) ≤ a*h := by
  exact ⟨mul_nonneg (by positivity) (by linarith),
    mul_le_of_le_one_right (by positivity) (by linarith)⟩

theorem cut_test (h e : ℝ) (he : 0 ≤ e) (heu : e ≤ 1) (hdef : h*(1+e)=1) :
    1/2 ≤ h := by
  have hn : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*(1+e)) (by linarith)
  nlinarith

theorem reflected_difference (f c d : ℝ) (hc : c ≤ 0)
    (hd : d = f+f-2*c) : f ≤ d/2 := by linarith

theorem angular_step (f v q a : ℝ) (hv : 0 ≤ v) (ha : 12*a ≤ 1/2)
    (h : f ≤ 12*(a*v+q)) : f ≤ v/2+12*q := by nlinarith

theorem bounded_iteration (p : ℕ → ℝ) (q : ℝ)
    (h₀ : p 0 ≤ 1) (hr : ∀ i, p (i+1) ≤ p i/2+q) (hq : 0 ≤ q) (n : ℕ) :
    p n ≤ (1/2)^n+2*q := by
  induction n with
  | zero => simp only [pow_zero]; linarith
  | succ i ih =>
    rw [pow_succ]
    linarith [hr i]

theorem bad_event_recurrence (p : ℕ → ℝ) (q a : ℝ) (ha : 1 ≤ a)
    (hq : 0 ≤ q) (h₀ : p 0 ≤ q) (hr : ∀ i, p (i+1) ≤ a*p i+q) (n : ℕ) :
    p n ≤ (n+1:ℝ)*a^n*q := by
  induction n with
  | zero => simpa using h₀
  | succ i ih =>
    have ha' : 0 ≤ a := by linarith
    have hpow : 1 ≤ a^(i+1) := one_le_pow₀ ha
    have hx := mul_le_mul_of_nonneg_right hpow hq
    have hy := mul_le_mul_of_nonneg_left ih ha'
    rw [Nat.cast_succ,pow_succ]
    rw [pow_succ] at hx
    linarith only [hr i,hx,hy]

theorem gaussian_absorption (z a c : ℝ) (hz : 4*c ≤ z) (ha : 0 ≤ a)
    (hc : c*a ≤ z/4) : -a*z+c*a+c*a^2 ≤ -a*z/2 := by
  nlinarith [mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left hc ha]

theorem normalization (P R v : ℝ) (hr : 0 < R) (hv : 0 ≤ v)
    (hP : |P| ≤ R^2) : |v*P/R^2| ≤ v := by
  rw [abs_div, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sq_nonneg R)]
  exact (div_le_iff₀ (by positivity : 0 < R^2)).mpr (mul_le_mul_of_nonneg_left hP hv)

end UnifiedTheory.Audit.WilsonStretchedTailBounds

