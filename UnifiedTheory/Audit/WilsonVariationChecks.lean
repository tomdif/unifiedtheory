/-
  Finite identities used for the exterior error and weighted variance estimates.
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
namespace UnifiedTheory.Audit.WilsonVariationChecks
open Finset
open scoped RealInnerProductSpace

theorem common_exterior (x y g : ℝ) :
    (x-y)^2 ≤ 2*((x-g)^2+(y-g)^2) := by
  nlinarith [sq_nonneg (x+y-2*g)]

theorem split_positive (a b c : ℝ) (ha : c ≤ a) (hb : c ≤ b)
    (hc : 0 ≤ c) : 0 ≤ a*b-c^2 := by
  have h := mul_le_mul ha hb hc (le_trans hc ha)
  nlinarith

theorem conditional_pair (s t p q : ℝ) :
    s*p-s*q+t*q-t*p = (s-t)*(p-q) := by ring

theorem conditional_triangle (p x y z : ℝ) (hp : 0 ≤ p) (h : x ≤ z)
    (h' : y ≤ z) : 2*p*(x+y) ≤ 4*p*z := by
  linarith [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_left h' hp]

theorem min_square (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ^ 2 ≤ a*b := by
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

theorem variance_projection (a b c : ℝ) (h : c=a*b) :
    a^2-2*c+b^2=(a-b)^2 := by rw [h]; ring

theorem variance_chain (V L : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, L k = V k - V (k+1)) :
    ∑ k ∈ range n, L k = V 0 - V n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,h n]
    ring

theorem accumulated_gain (E D Y : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 1 ≤ r) (hd : ∀ k, 0 ≤ D k) (hy : ∀ k, 0 ≤ Y k)
    (step : ∀ k, E (k+1)+D k ≤ r*E k+Y k) :
    E n + ∑ k ∈ range n, D k ≤ r^n*(E 0 + ∑ k ∈ range n, Y k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have rp : 0 ≤ r := by linarith
    have d : 0 ≤ ∑ k ∈ range n, D k := sum_nonneg fun i _ => hd i
    have d' := mul_le_mul_of_nonneg_right hr d
    have y := mul_le_mul_of_nonneg_right (show 1 ≤ r^(n+1) from one_le_pow₀ hr) (hy n)
    have h := mul_le_mul_of_nonneg_left ih rp
    rw [sum_range_succ, sum_range_succ]
    rw [pow_succ] at y ⊢
    linarith only [d',y,h,step n]

theorem inverse_weight (x s t : ℝ) (hs : 0 < s)
    (h : x ≤ s*t) : x/s ≤ t := (div_le_iff₀ hs).mpr (by linarith)

theorem absorbed_exponent (r k p B c : ℝ)
    (h : r ≤ k+B) (hp : 0 ≤ p) (h1 : p*k ≤ c/2)
    (h2 : p*B ≤ c/2) : p*r ≤ c := by
  linarith [mul_le_mul_of_nonneg_left h hp]

end UnifiedTheory.Audit.WilsonVariationChecks

