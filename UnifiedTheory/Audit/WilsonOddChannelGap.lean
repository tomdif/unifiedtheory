/-
  Gap estimates, entropy inequalities and the two clock thresholds.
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
namespace UnifiedTheory.Audit.WilsonOddChannelGap
open Finset
open scoped RealInnerProductSpace


theorem two_matches (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min a b * min c d ≤ min (a*d) (b*c) := by
  refine le_min ?_ ?_
  · exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hc hd) hb

theorem symmetric_overlap (x y : ℝ) :
    x+y-|x-y|=2*min x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]
    ring

theorem optimal_cut (x y L : ℝ) (hl : 0 < L)
    (hx : 2 ≤ x) (hy : x^2 ≤ 2*L*y) :
    2/L ≤ y := by
  rw [div_le_iff₀ hl]
  nlinarith

theorem independent_min (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    x^2 ≤ y^2 := by nlinarith

theorem incidence (p : ℝ) (hp : 0 < p) :
    1/p^2+(1-1/p)*(1/p^2)=(2-1/p)/p^2 := by
  field_simp
  ring

theorem lag_loss (n : ℕ) (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1) :
    1-x^n ≤ (n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hp := pow_le_one₀ h h1 (n:=n)
    nlinarith

theorem phase_pair (x q d : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 < d) (ha : 1-q^2 ≤ (1-x)/d) :
    1-x^n*q^2 ≤ (n+1/d)*(1-x) := by
  have h0 := pow_le_one₀ hx hx' (n:=n)
  have hh := mul_le_mul_of_nonneg_left ha (pow_nonneg hx n)
  have h2 : x^n*((1-x)/d) ≤ (1-x)/d := by
    exact mul_le_of_le_one_left (div_nonneg (by linarith) hd.le) h0
  linarith only [lag_loss n x hx hx', hh, h2,
    show 1/d*(1-x)=(1-x)/d by ring]

theorem channel_to_energy (ρ R δ V e : ℝ) (hv : 0 < V)
    (hh : (1-ρ^2)*R/48 ≤ V*e)
    (hr : 4800*δ*V ≤ (1-ρ^2)*R) :
    100*δ ≤ e := by
  apply le_of_mul_le_mul_left _ hv
  linarith

theorem sufficient_rank (ρ R δ B : ℝ) (hr : ρ^2 < 1)
    (h : 9600*δ*B/(1-ρ^2) ≤ R) :
    4800*δ*(B+B) ≤ (1-ρ^2)*R := by
  rw [div_le_iff₀ (by linarith)] at h
  linarith

theorem first_width (P B w δ : ℝ)
    (hp : 0 < P) (hb : 0 < B)
    (h : w ≤ δ*B/(32*P)) :
    2*w*(P/(2*B)) ≤ δ/32 := by
  field_simp at h ⊢
  linarith

theorem width_gain (w δ H : ℝ) (hd : 0 ≤ δ) (hw : w ≤ 1/4)
    (h : 2*w*H ≤ δ) :
    40*δ ≤ (1-2*w)*100*δ-2*w*H := by
  nlinarith

theorem second_width (δ H : ℝ) (h : H ≤ δ) (hd : 0 ≤ δ) :
    40*δ ≤ (1-2*(1/4))*100*δ-2*(1/4)*H := by linarith

theorem allowed_count (d η : ℝ) (hd : 10 < d)
    (h : η < (d-10)/(2*(d+10))) :
    2*η*(d/2+5) < d-(d/2+5) := by
  rw [lt_div_iff₀ (by linarith)] at h
  linarith

end UnifiedTheory.Audit.WilsonOddChannelGap

