/-
  Orbit normalization, energy comparison and the two wall thresholds.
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
namespace UnifiedTheory.Audit.WilsonReflectionOrbitGap
open Finset
open scoped RealInnerProductSpace


theorem orbit_dirichlet {H : Type*} [NormedAddCommGroup H] (a b : H) :
    (‖a‖-‖b‖)^2 ≤ ‖a-b‖^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) 2

theorem orbit_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖x‖ = 0
  · simp [h]
  field_simp

theorem normalize_skew {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) :
    ‖-x‖⁻¹ • (-x) = -(‖x‖⁻¹ • x) := by simp

theorem normalize_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) :
    ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖x‖ = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

theorem modulus_from_gap (x y g : ℝ) (hg : 0<g) (h : g*(1-y^2) ≤ 1-x) :
    1-y^2 ≤ (1-x)/g := by
  rw [le_div_iff₀ hg]
  linarith

theorem single_projection (a x r g t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hg : 0 < g) (h : 1-r^2 ≤ x/g) (h1 : 1-a ≤ t*x) :
    1-a*r^2 ≤ (t+1/g)*x := by
  have h2 := mul_le_mul_of_nonneg_left h ha
  have h3 := mul_le_of_le_one_left (div_nonneg hx hg.le) ha'
  linarith only [h1,h2,h3,show 1/g*x=x/g by ring]

theorem max_loss (a b c d : ℝ) (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    max a (max b c) ≤ d := max_le ha (max_le hb hc)

theorem channel_threshold (ρ B δ R : ℝ) (h : ρ^2<1)
    (hr : 6400*δ*B/(1-ρ^2) ≤ R) :
    200*δ*B ≤ (1-ρ^2)*R/32 := by
  rw [div_le_iff₀ (by linarith)] at hr
  linarith

theorem information_threshold (e c B δ : ℝ) (hc : 0<c)
    (h : 200*δ*B/c ≤ e) : 200*δ*B ≤ c*e := by
  rw [div_le_iff₀ hc] at h
  linarith

theorem exchange_budget (B b δ L : ℝ) (hB : 0<B) (hb : 0<b)
    (h : 100*δ*(B+1/b) ≤ L) : 100*δ ≤ L/(B+1/b) := by
  exact (le_div_iff₀ (by positivity)).mpr h

theorem long_test (B g δ L : ℝ) (hB : 0<B) (hg : 0<g)
    (hd : 0 ≤ δ) (h : 1/g ≤ B) (hL : 200*δ*B ≤ L) :
    100*δ ≤ L/(B+1/g) := by
  apply exchange_budget B g δ L hB hg
  nlinarith

end UnifiedTheory.Audit.WilsonReflectionOrbitGap
