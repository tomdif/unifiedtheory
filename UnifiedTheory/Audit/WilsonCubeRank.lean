/-
Finite inequalities for WILSON_CUBE_RANK.md. No theorem here assumes
the conclusion of any of the dynamical tests for a Wilson measure.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCubeRank

theorem half_clock {A g c y : ℝ} (hg : 0 ≤ g) (hc : c ≤ 16*g)
    (hA : 0 ≤ A) (hy : y ≤ A+7*g+c/2) : y ≤ 16*(g+A) := by linarith

theorem tail {u v e p : ℝ} (he : 0 < e) (h : p*e ≤ v-u) :
    p ≤ (v-u)/e := (le_div_iff₀ he).mpr h

theorem normalized_angular (x y : ℝ) :
    1 - (x^2 + y^2) ≤ 2*(1-x) := by nlinarith [sq_nonneg (1-x)]

theorem outer_map {r s x y : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r-s)^2+2*r*s*(1-(x^2+y^2)) ≤ 2*((r-s)^2+2*r*s*(1-x)) := by
  have hx := mul_le_mul_of_nonneg_left (normalized_angular x y)
    (show 0 ≤ 2*r*s by positivity)
  linarith only [hx, sq_nonneg (r-s)]

theorem off_diagonal {d a b t : ℝ} (h : a^2+b^2+2*d ≤ 2*t) :
    d ≤ t := by nlinarith

theorem spectral_project {q y top cost delta : ℝ} (hd : 0 < delta)
    (ha : top ≤ y) (he : (delta/4)*(y-q) ≤ cost) :
    top-4*cost/delta ≤ q := by
  rw [sub_le_comm, le_div_iff₀ hd]
  linarith only [he, mul_le_mul_of_nonneg_right ha hd.le]

theorem projected_modulus {q e d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hl : 1/h-4*(2*e)/d ≤ q) (he : 16*h*e ≤ d) :
    1/(2*h) ≤ q := by
  apply le_trans _ hl
  field_simp
  linarith

theorem gram_bound {k m h w t : ℝ} (hk : 0 < k) (hh : 0 < h) (hm : 0 ≤ m)
    (ht : m/(2*h) ≤ t) (hw : t^2 ≤ k*w) :
    1/(4*h^2*k)*m^2 ≤ w := by
  have hp : 0 ≤ m/(2*h) := by positivity
  have hs : (m/(2*h))^2 ≤ k*w := le_trans (pow_le_pow_left₀ hp ht 2) hw
  field_simp at hs ⊢
  linarith

theorem bessel_columns {ι κ τ : Type*} (I : Finset ι) (J : Finset κ)
    (X : Finset τ) (s : ι → κ → ℝ) (v : ι → τ → ℝ) (w : τ → ℝ)
    (h : ∀ i ∈ I, ∑ j ∈ J, s i j ≤ ∑ x ∈ X, w x * v i x)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hn : ∀ x ∈ X, ∑ i ∈ I, v i x ≤ 1)
    (hu : ∑ x ∈ X, w x ≤ 1) :
    ∑ i ∈ I, ∑ j ∈ J, s i j ≤ 1 := by
  refine le_trans (Finset.sum_le_sum h) (le_trans ?_ hu)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left (hn x hx) (hw x hx)

theorem character_count {r h d e k : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    (hd : 0 < d) (he : 32*h*e ≤ d)
    (hb : r*(1/h-16*e/d) ≤ k) : r ≤ 2*h*k := by
  have hl : 1/(2*h) ≤ 1/h-16*e/d := by field_simp; linarith
  have ht := le_trans (mul_le_mul_of_nonneg_left hl hr) hb
  field_simp at ht
  linarith

theorem ratio_pair {q w e s : ℝ} (hw : 0 < w)
    (hs : w ≤ 2*s) (hq : 0 ≤ q) (hc : q*s ≤ 4*e) :
    q ≤ 8*e/w := by
  rw [le_div_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_left hs hq,hc]

theorem difference_weight {w e t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (ht : 0 ≤ t) (ht1 : 1-8*e/w ≤ t) : w ≤ t+8*e := by
  have h : 1-t ≤ 8*e/w := sub_le_comm.mp ht1
  rw [le_div_iff₀ hw] at h
  nlinarith

theorem leaf_pairs {ι : Type*} (S : Finset ι) (q : ι → ℝ)
    (t m : ℝ) (h : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ t) (hm : ∑ i ∈ S, q i = m) :
    ∑ i ∈ S, (q i)^2 ≤ t*m := by
  rw [← hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

theorem smaller_child {left right p : ℝ} (h : left+right ≤ p)
    (hc : left ≤ right) : left ≤ p/2 := by linarith

theorem halving_path (n : ℕ) (a : ℕ → ℝ)
    (h : ∀ i, i < n → 2*a (i+1) ≤ a i) : 2^n * a n ≤ a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hm := mul_le_mul_of_nonneg_left (h n (Nat.lt_succ_self n))
      (show (0:ℝ) ≤ 2^n by positivity)
    rw [pow_succ, mul_assoc]
    exact le_trans hm hn

theorem charge_budget {r z m : ℝ} (hm : 0 < m) (hz : z ≤ 2*m)
    (hr : 0 ≤ r) : 4*r*z*m ≤ 8*r*m^2 := by
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ r*m by positivity)]

theorem split_absurd {a m e r : ℝ} (ha : 0 < a) (hm : 0 < m)
    (he : 32*e ≤ a) (hr : 64*r ≤ a)
    (h : a*m^2 ≤ a*m^2/4 + 8*r*m^2 + 8*e*m^2) : False := by
  linarith only [h,mul_le_mul_of_nonneg_right he (sq_nonneg m),
    mul_le_mul_of_nonneg_right hr (sq_nonneg m),
    show 0 < a*m^2 by positivity]

theorem weighted_scale {g n rho c : ℝ} (hn : 0 < n)
    (hr : rho ≤ 4*c*g) (hg : n*g ≤ 2) (hc : 0 ≤ c) :
    n*rho ≤ 8*c := by
  linarith only [mul_le_mul_of_nonneg_left hr hn.le, mul_le_mul_of_nonneg_left hg hc]

end UnifiedTheory.Audit.WilsonCubeRank
