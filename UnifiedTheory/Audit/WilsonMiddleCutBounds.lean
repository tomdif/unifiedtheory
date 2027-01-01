/-
  Three-time prediction and loss from a midpoint bridge.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMiddleCutBounds
open Finset
open scoped RealInnerProductSpace


theorem conditional_state (x y z M V : ℝ) (h : M+V=y) :
    M+(V-(x+z)/2) = y-(x+z)/2 := by linarith

theorem additive_minimum (p y : ℝ) :
    (1+y^2)*(1-4*y*p+2*(1+y^2)*p^2) =
    1-y^2+2*((1+y^2)*p-y)^2 := by ring

theorem additive_cap (y : ℝ) : 2*y ≤ 1+y^2 := by
  nlinarith [sq_nonneg (y-1)]

theorem additive_norm (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ y/(1+y^2) ∧ y/(1+y^2) ≤ 1/2 := by
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 1+y^2) (by norm_num : (0:ℝ) < 2)]
    nlinarith [additive_cap y]

theorem polynomial_remainder (y D S q : ℝ) (hd : D=(1-y^2)/2)
    (hs : (1-D)*S=1-q) :
    y-(1+y^2)*(y/2*S) = y*q := by
  subst D
  linear_combination -y*hs

theorem positive_hole (z r : ℝ) (hz : z < 1) (hp : 0 ≤ z)
    (h : 1 < r*(1+z)) :
    (1-z)/(1+z) - r*(1-z) < 0 := by
  rw [sub_neg, div_lt_iff₀ (by linarith : 0 < 1+z)]
  nlinarith [mul_pos (sub_pos.mpr hz) (sub_pos.mpr h)]

theorem longer_pair (z t r : ℝ) :
    (1-z)-r*((1-z)*t)*(1+z)=(1-z)*(1-r*(1+z)*t) := by ring

theorem excess_at_half (z : ℝ) (h : 0 ≤ z) :
    (1-z)/(1+z)-(1-z)/2=(1-z)^2/(2*(1+z)) := by
  have hp : 0 < 1+z := by linarith
  field_simp
  ring

theorem predictive_loss (y : ℝ) :
    3/2-2*y+y^2/2-(1-y^2)/(1+y^2)=(1-y)^4/(2*(1+y^2)) := by
  have hp : 0 < 1+y^2 := by positivity
  field_simp
  ring

theorem double_commutator (c₀ c₁ c₂ d m : ℝ)
    (h : d+m/4=3*c₀/2-2*c₁+c₂/2) :
    d-(c₀-c₂)/2=c₀-2*c₁+c₂-m/4 := by linarith

theorem diagonal_fraction (D B keep r c η : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (h : c*keep ≤ D) (h' : (1-η)*B ≤ keep)
    (hr : r ≤ c*(1-η)) : r*B ≤ D := by
  calc
    _ ≤ c*(1-η)*B := mul_le_mul_of_nonneg_right hr hb
    _ = _ := mul_assoc c (1-η) B
    _ ≤ _ := mul_le_mul_of_nonneg_left h' hc
    _ ≤ _ := h

theorem classify_failure (m p p₀ d t : ℝ) (hp : p₀ ≤ m) (h : p+d*t ≤ p₀)
    (hd : 0 ≤ d*t) : (d*t)^2 ≤ (m-p)^2 := by
  have hm : d*t ≤ m-p := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m-p+d*t by linarith)]

theorem two_or_more (k : ℝ) (h : 2 ≤ k) : k ≤ k*(k-1) ∧ 2 ≤ k*(k-1) := by
  have h' : k ≤ k*(k-1) := by nlinarith [sq_nonneg (k-2)]
  exact ⟨h', h.trans h'⟩

theorem single_lower (μ p N A : ℝ) (h : μ ≤ p+N) (h' : N ≤ 2*μ*A) :
    μ*(1-2*A) ≤ p := by linarith

theorem bit_denominators (k : ℝ) (h : 1 ≤ k) :
    k+1 ≤ 2*k ∧ (k+1)*(k+2) ≤ 6*k^2 := by
  constructor
  · linarith
  · nlinarith [sq_nonneg (k-1)]

theorem odd_mode (a lam G k : ℝ) (h : 2*k*G+a=lam*G)
    (hd : lam < 2*k) : G = -a/(2*k-lam) := by
  rw [eq_div_iff (by linarith : 2*k-lam ≠ 0)]
  linarith

theorem endpoint_error (B D A c μ : ℝ) (hc : 0 ≤ c)
    (h : 2*μ*(1-2*A) ≤ B) (h' : D ≤ 4*μ*c) (ha : 2*A ≤ 1) :
    D*(1-2*A) ≤ 2*c*B := by
  nlinarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left h hc]

end UnifiedTheory.Audit.WilsonMiddleCutBounds
