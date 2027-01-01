/-
  Preserving signs, the pressure estimate and propagation to later odd times.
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
namespace UnifiedTheory.Audit.WilsonSingleKleinClosing
open Finset
open scoped RealInnerProductSpace


theorem signed_cubic (a s : ℝ) (h : s^2=1) :
    (s*a)^3=s*a^3 := by
  rw [mul_pow,show s^3=s^2*s by ring,h,one_mul]

theorem signed_seventh (a s : ℝ) (h : s^2=1) :
    (s*a)^7=s*a^7 := by
  rw [mul_pow,show s^7=(s^2)^3*s by ring,h,one_pow,one_mul]

theorem odd_clock (k : ℕ) (a s : ℝ) (h : s^2=1) :
    (s*a)^(2*k+3)=s*a^(2*k+3) := by
  rw [mul_pow, pow_add, pow_mul, h, one_pow, one_mul,
    show s^3=s^2*s by ring,h,one_mul]

theorem from_width (B P w h δ : ℝ) (hB : 0<B)
    (hw : 0≤w) (h1 : h ≤ P/(2*B))
    (h2 : w*P/B ≤ δ) :
    2*w*h ≤ δ := by
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hB] at h2
  apply le_of_mul_le_mul_right _ hB
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hw]

theorem log_drop (B w h₁ h₄ : ℝ) (hB : 0<B) (hw : 0≤w) (hh : 0≤h₄)
    (h : B*h₄≤B*(1-3*w/4)*h₁) (hw1 : w≤1) :
    3*w*h₄/4 ≤ h₁-h₄ := by
  have h1 : h₄≤(1-3*w/4)*h₁ := by
    apply le_of_mul_le_mul_left _ hB
    linarith
  have h2 : 0≤h₁ := by
    by_contra! hn
    linarith only [hh,h1,mul_neg_of_pos_of_neg (show 0<1-3*w/4 by linarith) hn]
  have h3 : h₄≤h₁ := by nlinarith
  nlinarith

theorem lost_mean (k : ℕ) (a u : ℝ) (ha : 0≤a) (hu : 1-u ≤ a) :
    1-(k:ℝ)*u ≤ a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    rcases le_total a 1 with h|h
    · have h1 : 0≤u := by linarith
      have h2 := mul_le_mul_of_nonneg_right ih ha
      have h3 := mul_le_mul_of_nonneg_left h
        (show 0 ≤ (k:ℝ)*u by positivity)
      linarith
    · have h1 := one_le_pow₀ h (n:=k)
      nlinarith

theorem propagated_cost (x y c u v : ℝ) (hx : 0 ≤ x) (hy : x ≤ y)
    (hv : 0≤v) (h1 : 1-v ≤ c) (h2 : y^2 ≤ u) :
    x^2-v*u ≤ c*y^2 := by
  nlinarith only [pow_le_pow_left₀ hx hy 2,mul_le_mul_of_nonneg_left h2 hv,
                   mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]

theorem odd_extension (j : ℕ) :
    3*(2*j+1) = 2*(3*j)+3 := by ring

end UnifiedTheory.Audit.WilsonSingleKleinClosing
