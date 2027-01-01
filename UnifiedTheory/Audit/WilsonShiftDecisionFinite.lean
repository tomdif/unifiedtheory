/-
  Finite inequalities for translating one endpoint of a thermal pair.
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
namespace UnifiedTheory.Audit.WilsonShiftDecisionFinite
open Finset
open scoped RealInnerProductSpace


theorem centered_shift (c p z : ℝ) (hp : p ≤ z) :
    2*((z-c*p)) ≥ (1-c)*(2*p) := by
  linarith

theorem overlap_mass (ω p r : ℝ) (h : ω ≤ p+r) (h' : r ≤ p) :
    ω ≤ 2*p := by linarith

theorem centered_lower (ω c p z : ℝ) (h : c ≤ 1) (ho : ω ≤ 2*p)
    (hp : p ≤ z) : (1-c)*ω ≤ 2*(z-c*p) := by
  exact (mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 1-c)).trans
    (centered_shift c p z hp)

theorem shifted_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c z : ℝ) (hx : ‖x‖ ^ 2 = z) (hy : ‖y‖ ^ 2 = z)
    (hp : ⟪x,y⟫ = c*z) : ‖x-c • y‖ ^ 2 = z*(1-c^2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hx, hy, hp]
  ring

theorem thermal_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (a d c : ℝ) (hx : ‖x‖ ^ 2 = d) (hy : ‖y‖ ^ 2 = 1-c^2)
    (h : ⟪x,y⟫ = a) : a^2 ≤ d*(1-c^2) := by
  rw [← h, ← hx, ← hy, ← mul_pow, ← sq_abs ⟪x,y⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

theorem shift_comparison (a d c ω : ℝ)
    (hc : c < 1) (ho : 0 ≤ ω)
    (h : (1-c)*ω ≤ a) (h' : a^2 ≤ d*(1-c^2)) :
    (1-c)*ω^2 ≤ (1+c)*d := by
  have hv : 0 < 1-c := by linarith
  have ha := pow_le_pow_left₀ (mul_nonneg hv.le ho) h 2
  apply le_of_mul_le_mul_left _ hv
  nlinarith

theorem endpoint (d ω : ℝ) (hd : 0 ≤ d) :
    (1-(1:ℝ))*ω^2 ≤ (1+1)*d := by nlinarith

theorem affinity_to_tv (c a : ℝ) (hc : 9/10 ≤ c)
    (h : a^2 ≤ 1-c^2) : a < 7/16 := by
  nlinarith

theorem common_floor (ω a u : ℝ) (ha : a < 7/16)
    (hu : u ≤ 1/32) (h : 1-a-2*u ≤ ω) : 1/2 < ω := by
  linarith

theorem character_cost (ω d c : ℝ) (hd : 0 ≤ d) (hc : c ≤ 1) (ho : 1/2 ≤ ω)
    (h : (1-c)*ω^2 ≤ (1+c)*d) : 1-c ≤ 8*d := by
  have ha : 1/4 ≤ ω^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-c),
    mul_nonneg (by linarith : 0 ≤ 1-c) hd]

theorem forbidden_window (c d : ℝ) (h : 1-c ≤ 8*d)
    (hd : d ≤ 1/256) : 19/20 < c := by linarith

theorem step_bound (x y s : ℝ) (hs : 999/1000 ≤ s)
    (h : (y-x)^2 ≤ 2*(1-s)) : x-1/20 < y := by nlinarith

theorem crossing (x y : ℝ) (hx : 19/20 < x) (hxy : x-1/20 < y)
    (h : 9/10 ≤ y → 19/20 < y) : 19/20 < y := by
  apply h
  linarith

theorem whole_path (f : ℕ → ℝ) (h : f 0 = 1)
    (hg : ∀ i, f i - 1/20 < f (i+1))
    (hc : ∀ i, 9/10 ≤ f i → 19/20 < f i) (n : ℕ) :
    19/20 < f n := by
  induction n with
  | zero => rw [h]; norm_num
  | succ n ih => exact crossing _ _ ih (hg n) (hc (n+1))

theorem weighted_cost {ι : Type*} [Fintype ι] (p c : ι → ℝ) (d : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h : ∀ i, 1-c i ≤ 8*d) :
    1-∑ i, p i*c i ≤ 8*d := by
  have hw := sum_le_sum (s := (univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))
  simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, hs, one_mul] at hw
  exact hw

theorem short_gap (u w m : ℝ) (hw : 0 < w)
    (h : 2048*u*m ≤ w) : 64*u*m/w ≤ 1/32 := by
  apply (div_le_iff₀ hw).mpr
  linarith

theorem label_overlap (p q a b : ℝ) (hp : a ≤ 2*p) (hq : b ≤ 2*q) :
    min a b ≤ 2*min p q := by
  rcases le_total p q with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hp
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hq

theorem coarse_test (χ tv ν ε e : ℝ) (h : 1-tv ≤ χ)
    (hv : tv ≤ ν+2*ε) (he : 1-ν=2*e) : 2*e-2*ε ≤ χ := by
  linarith

end UnifiedTheory.Audit.WilsonShiftDecisionFinite

