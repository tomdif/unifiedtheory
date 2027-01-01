/-
  Algebra of signed row splits and the finite iteration.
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
namespace UnifiedTheory.Audit.WilsonPatchIterationBounds
open Finset
open scoped RealInnerProductSpace


theorem kernel_split (a b d : ℝ) (h : d ≤ a+b) :
    d ≤ 2*a ∨ d ≤ 2*b := by
  rcases le_total a b with hu|hu
  · right
    linarith
  · left
    linarith

theorem signed_kernel (a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (h : d ≤ 2*b) :
    (1/a^3)*(1/b^3) ≤ (1/a^3)*(8/d^3) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ hd.le h 3]

theorem exponent_gain (s n : ℝ) (h : 2 < n*s) : 2-n*s < 0 := by linarith

theorem regularity_cost (L g a u : ℝ) (hL : 0 < L) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hx : g*L ≤ 1) :
    g^2*L*u ≤ g*u ∧ g^2*L^2*a ≤ a := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hg hu)]
  · have h : (g*L)^2 ≤ 1 := by
      nlinarith only [mul_self_le_mul_self (mul_nonneg hg hL.le) hx]
    nlinarith only [mul_le_mul_of_nonneg_right h ha]

theorem row_reduction (f a q c M x : ℝ)
    (hc : 1 ≤ c) (hm : 1 ≤ M) (hx : 0 ≤ x) (hs : x ≤ 1)
    (hf : f ≤ c+c*x*(1+M)) (ha : a ≤ c*(1+f+x*M))
    (hq : q ≤ c*(1+f+x^2*M+x*M)) :
    1+f+a+q ≤ 12*c^2*(1+x*M) := by
  have hc' : 0 ≤ c := by linarith
  have hm' : 0 ≤ M := by linarith
  have hr : f ≤ 2*c*(1+x*M) := by
    nlinarith only [hf, hc', mul_le_mul_of_nonneg_left hm (mul_nonneg hc' hx)]
  have ht : x^2*M ≤ x*M := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hx) hm']
  have h1 : 1+x*M ≤ c*(1+x*M) := le_mul_of_one_le_left (by positivity) hc
  have h2 := le_mul_of_one_le_left
    (show 0 ≤ c*(1+x*M) by positivity) hc
  have hu := mul_le_mul_of_nonneg_left hr hc'
  nlinarith only [ha,hq,hr,hu,h1,h2, mul_nonneg hx hm',
    mul_le_mul_of_nonneg_left ht hc',hc']

theorem unroll (M : ℕ → ℝ) (a c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (h : ∀ i, i < n → M i ≤ a+c*M (i+1)) :
    M 0 ≤ a*(∑ i ∈ range n, c^i)+c^n*M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := mul_le_mul_of_nonneg_left (h n (Nat.lt_succ_self _)) (pow_nonneg hc n)
    rw [sum_range_succ,pow_succ]
    linarith

theorem unroll_small (M : ℕ → ℝ) (a c : ℝ) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (n : ℕ)
    (h : ∀ i, i < n → M i ≤ a+c*M (i+1)) :
    M 0 ≤ 2*a+c^n*M n := by
  have hz : (∑ i ∈ range n, c^i) ≤ 2 := by
    have hu : ∀ m : ℕ, (∑ i ∈ range m, c^i) + 2*c^m ≤ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,pow_succ]
        linarith only [ih,mul_le_mul_of_nonneg_left hc' (pow_nonneg hc m)]
    linarith only [hu n,pow_nonneg hc n]
  apply (unroll M a c hc n h).trans
  linarith only [mul_le_mul_of_nonneg_left hz ha]

end UnifiedTheory.Audit.WilsonPatchIterationBounds

