/-
  Bounds for the modulus net, sector events, thermal rounding and the dyadic seed.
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
namespace UnifiedTheory.Audit.WilsonFiniteMultiplicityReturn
open Finset
open scoped RealInnerProductSpace


theorem close_moduli (a b q : ℝ) (hq : 0 < q)
    (ha : a ≤ 1/(8*q)) (hb : b ≤ 1/(8*q)) : a+b ≤ 1/(3*q) := by
  have h : 1/(8*q) + 1/(8*q) ≤ 1/(3*q) := by
    field_simp
    norm_num
  linarith

theorem minimum_energy_step (r s d c a : ℝ)
    (hd : |r-s| ≤ d) (hc : c ≤ d) (h1 : a ≤ |r-s| + c) :
    a ≤ 2*d := by linarith

theorem phase_cost (r s c : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (min r s * c)^2 ≤ (r-s)^2 + r*s*c^2 := by
  have h : (min r s)^2 ≤ r*s := by
    rcases le_total r s with h|h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg c)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem minimum_norm (a b q ε : ℝ) (h1 : 1 ≤ b + q*ε)
    (he : q*ε ≤ 1/3) (h2 : b ≤ a) : 1/2 ≤ a := by linarith

theorem sum_energy (q e n : ℝ)
    (u v w : ℝ)
    (h1 : u^2 ≤ 2*e/n)
    (h2 : 0 ≤ v) (h3 : v ≤ 2*q*u)
    (h4 : w ≤ v^2) :
    w ≤ 8*q^2*e/n := by
  calc
    w ≤ (2*q*u)^2 := h4.trans (pow_le_pow_left₀ h2 h3 2)
    _ = 4*q^2*u^2 := by ring
    _ ≤ 4*q^2*(2*e/n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem rayleigh_normalization (w r B : ℝ) (hw : w ≤ 8*B)
    (hr : 1/2 ≤ r) (hB : 0 ≤ B) : w ≤ 32*B*r^2 := by
  have h : (1:ℝ)/4 ≤ r^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hB]

theorem trace_absorb (z b e p : ℝ) (hp : p < 1/8)
    (hz : z ≤ 8*(b+e+p*z)) : z ≤ 8*(b+e)/(1-8*p) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-8*p)]
  linarith

theorem small_trace_drop (a b : ℕ → ℝ) (ε : ℝ)
    (step : ∀ i, a (i+1) ≤ b i + ε/2)
    (n : ℕ) (hd : ∀ i < n, ε < a i - b i) :
    a n ≤ a 0 - n*ε/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have h := hd n (Nat.lt_succ_self n)
    have hs := step n
    push_cast
    linarith

theorem round_half (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    |x - (if x ≥ 1/2 then 1 else 0)| ≤ 2*(x-x^2) := by
  split
  · rw [abs_of_nonpos (by linarith : x-1 ≤ 0)]
    nlinarith
  · rw [sub_zero, abs_of_nonneg hx]
    nlinarith

theorem both_clocks (x y k ε : ℝ) (hy : y ≤ x)
    (hd : x-y ≤ ε) (hx : |x-k| ≤ 2*(x-y)) :
    |x-k| ≤ 2*ε ∧ |y-k| ≤ 3*ε := by
  rw [abs_le] at hx
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem rank_ceiling (x k b ε : ℝ) (hx : x ≤ 8*b + ε)
    (hk : |x-k| ≤ 2*ε) (he : ε < 1/10) :
    k < 8*b + 1 := by
  rw [abs_le] at hk
  linarith

end UnifiedTheory.Audit.WilsonFiniteMultiplicityReturn
