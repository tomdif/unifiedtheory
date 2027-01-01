/-
  Burn-in, coupling, local relaxation and variance arithmetic.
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
namespace UnifiedTheory.Audit.WilsonPosteriorArithmetic
open Finset
open scoped RealInnerProductSpace

theorem binary_cell (j : ℕ) :
    15*(∑ i ∈ range j, 49*(16:ℤ)^i) = 49*(16^j-1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem chord_return (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

theorem absorb_local (r y p s : ℝ)
    (hy : 0 ≤ y) (hs : s ≤ 1/2) (h : y ≤ p*r+s*y) : y ≤ 2*p*r := by
  linarith [mul_le_mul_of_nonneg_right hs hy]

theorem energy_step (a A s t n z : ℝ) (hpos : 0 < a+A)
    (hz : a*s-A*(t-s)-A*n ≤ z) : s ≤ A/(a+A)*t+(A*n+z)/(a+A) := by
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hpos]
  linarith

theorem coarse_retention (a A : ℝ) (ha : 0 < a) (hA : 0 ≤ A) :
    0 ≤ A/(a+A) ∧ A/(a+A) < 1 := by
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem saturated_circle (R L : ℕ) (h : R ≤ L)  :
    L+R ≤ 2*L := by omega

theorem packing_fraction (k L R m : ℕ)
    (hk : 1 ≤ k) (hL : R ≤ L) (hm : m < (k+1)*(L+R)) :
    m ≤ 4*k*L := by
  apply le_trans (le_of_lt hm)
  have h₁ : k+1 ≤ 2*k := by omega
  have h₂ : L+R ≤ 2*L := by omega
  apply (Nat.mul_le_mul h₁ h₂).trans
  exact le_of_eq (by ring)

theorem site_contraction (p h : ℝ) (hp : (1:ℝ)/256 ≤ p) (hh : h ≤ p/2) :
    1-p+h ≤ 1-1/512 := by linarith

theorem heated_bound (x D A t y : ℝ) (ht : 0 ≤ t)
    (h : x ≤ t*D+A) (hy : D ≤ y) : x ≤ t*y+A := by
  linarith [mul_le_mul_of_nonneg_left hy ht]

theorem transport_sign (p : ℝ) (h : 0 < p) :
    2-p-1/p ≤ 0 := by
  rw [sub_nonpos,le_div_iff₀ h]
  nlinarith [sq_nonneg (p-1)]

theorem coupled_transport (d m k : ℝ)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (h : m*d^2 ≤ k*d) : m*d ≤ k := by
  rcases eq_or_lt_of_le hd with hh | hh
  · rw [← hh,mul_zero]
    exact hk
  apply le_of_mul_le_mul_right _ hh
  linarith

theorem reset_gap (z a : ℝ) (ha : 0 < a) (ha1 : a < 1) (n : ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1 ≤ (1-z)/(1-a) + z^(2*n) / a^(2*n) := by
  rcases le_total z a with h|h
  · have h₁ : 1 ≤ (1-z)/(1-a) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  · have h₁ : 1 ≤ z^(2*n)/a^(2*n) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ ha.le h _
    exact h₁.trans (le_add_of_nonneg_left
      (div_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr ha1.le)))

theorem first_moment_control (a x v : ℝ)
    (ha : 0 < a) (hv : a*x ≤ v) : x ≤ v/a := by
  rw [le_div_iff₀ ha]
  linarith

theorem restricted_law (p x y : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h : x ≤ y) (hy : 0 ≤ y) : p^2*x ≤ p*y := by
  calc
   _ ≤ p^2*y := mul_le_mul_of_nonneg_left h (sq_nonneg _)
   _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hy

theorem capped_density (w a b : ℝ) (hw : 0 ≤ w)
    (ha : w ≤ a) (hb : w ≤ b) : w^2 ≤ a*b := by
  rw [sq]
  exact mul_le_mul ha hb hw (hw.trans ha)

theorem residual_loss (b n p : ℝ) (hp : 0 < p) (hn : n ≤ 2*b) :
    -b/p+2*(1/(16*p))*n ≤ -(3*b)/(4*p) := by
  field_simp
  linarith

theorem count_budget (u : ℝ) (hu : 0 ≤ u) :
    2*u - 100*(1+u)/32 ≤ -3 := by linarith

theorem higher_power (p : ℝ) (hp : 1 < p) :
    1 < 2*p/(p+1) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem cluster_extension (x y w : ℝ) (hw : 0 < w)
    (h : x ≤ 2*w*y) : x/w ≤ 2*y := by
  rw [div_le_iff₀ hw]
  linarith

end UnifiedTheory.Audit.WilsonPosteriorArithmetic
