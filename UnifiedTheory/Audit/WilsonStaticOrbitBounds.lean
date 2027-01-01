/-
  Crossing offsets and resolvent estimates for time-invariant orbit readings.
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
namespace UnifiedTheory.Audit.WilsonStaticOrbitBounds
open Finset
open scoped RealInnerProductSpace


theorem reflected_pair (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem local_mass (a b d t : ℝ) (ha : 1-t ≤ a) (hb : 1-t ≤ b)
    (h : t ≤ 1) (ht : 0 ≤ t) (hd : d ≤ 1) (hd' : 0 ≤ d) :
    d-4*t ≤ a*b*d-(1-a*b) := by
  have h' := mul_le_mul ha hb (sub_nonneg.mpr h) (by linarith)
  nlinarith only [h', sq_nonneg t, mul_le_mul_of_nonneg_right h' hd',
      mul_nonneg (sq_nonneg t) hd',mul_le_mul_of_nonneg_left hd ht]

theorem width_threshold :
    (1:ℝ)/2^68 < 1/10^20-4/2^132 := by norm_num

theorem norm_exception (v : ℝ) (hv : v ≥ 0) (h : 1-v^2 < 1/256) :
    7/8 < v := by nlinarith

theorem good_profile_fraction :
    (1:ℝ)-1/4-1/16 > 2/3 := by norm_num

theorem level_choice :
    (1:ℝ)/3 - 16/128 > 1/8 := by norm_num

theorem center_length (m r : ℝ) (h : 2 ≤ r*m) :
    r*m ≤ 3*r/2*m-1 := by linarith

theorem occurrence_count (m : ℝ) (hm : 2^28 ≤ m) :
    (1/2^24:ℝ)*m ≥ 2 := by linarith

theorem missing_offset (m : ℝ) (hm : 2^28 ≤ m) :
    1/16 < 3/16-(2*256)^2*(4/2^24+1/m) := by
  have h' : 1/m ≤ 1/2^28 := one_div_le_one_div_of_le (by norm_num) hm
  linarith

theorem product_replacement (x y a b e : ℝ)
    (hx : 0 ≤ x) (hb : b ≤ 1)
    (he : 0 ≤ e) (h₁ : a ≤ x+e) (h₂ : b ≤ y+e)
    (hx' : x ≤ 1) (hb' : 0 ≤ b) :
    a*b ≤ x*y+2*e := by
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hb',mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left hx' he,mul_le_mul_of_nonneg_left hb he]

theorem mean_survival (x : ℝ) (h : 1/2^27 ≤ x) :
    1/2^55 < x^2 - 4*(1/2^132)*2^34*2^31 := by
  nlinarith only [mul_self_le_mul_self (by norm_num) h]

theorem zero_event (x p v : ℝ) (hp : 1/16 ≤ p) (hx : 1/2^55 ≤ x)
    (h : p*x^2 ≤ v) : 1/2^114 ≤ v := by
  have h₁ : (1/2^55:ℝ)^2 ≤ x^2 := by nlinarith only [mul_self_le_mul_self (by norm_num) hx]
  nlinarith only [h,h₁,mul_le_mul_of_nonneg_right hp (sq_nonneg x)]

theorem profile_ratio : (2*2^31*2^34:ℝ)^2*(2*256+1) < (2^71)^2 := by norm_num

theorem rescaled_test (v : ℝ) (hv : 1/2^114 ≤ v) :
    1/2^256 ≤ (1/2^71)^2*v := by linarith

theorem cut_phase (a b x : ℝ) : a*x+b*x=(a+b)*x := by ring

theorem modulation_cost (A U E J s Q : ℝ) (hE : 0 ≤ E)
    (hJ : J ≤ s) (ha : A ≤ U+J*E) (hu : Q = U+s*E) : A ≤ Q := by
  nlinarith only [ha,hu,mul_le_mul_of_nonneg_right hJ hE]

theorem two_sign_bound (Q U A : ℝ) (ha : 0 ≤ A) (hu : U ≤ Q)
    (h : Q^2 ≤ A*U) : Q ≤ A := by
  by_contra! hn
  have h₁ : 0 < Q := by linarith
  nlinarith only [h,mul_le_mul_of_nonneg_left hu ha,mul_lt_mul_of_pos_right hn h₁]

theorem band_average {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (x : ℝ) (h : ∀ i, x ≤ (p i+q i)/2) (hp : ∑ i, p i ≤ 1)
    (hq : ∑ i, q i ≤ 1) : (Fintype.card ι : ℝ)*x ≤ 1 := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const, nsmul_eq_mul, card_univ, ← sum_div, sum_add_distrib] at hh
  linarith

theorem high_weight (t s l : ℝ) (hl : 0 < l) (hs : 0 < s)
    (ht : l ≤ t) : 1 ≤ (1+s/l)*(t/(t+s)) := by
  have h' : 0 < t+s := by linarith
  field_simp
  nlinarith

theorem sector_slack :
    (1:ℝ)/2^257 + 2*(2*256+1)/2^268 < 1/2^256 := by
  rw [show (257:ℕ) = 256+1 from rfl, show (268:ℕ) = 256+12 from rfl,
      pow_add, pow_add]
  norm_num

end UnifiedTheory.Audit.WilsonStaticOrbitBounds

