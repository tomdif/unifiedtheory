/-
  Two affine-arm modes and the parity-selected heat transfer.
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
namespace UnifiedTheory.Audit.WilsonAffineArmBounds
open Finset
open scoped RealInnerProductSpace


theorem positive_line_jacobian (x y s h : ℝ) :
    (s*x+h) - (s*y+h) = s*(x-y) := by ring

theorem ordered_image (x y s h : ℝ) (hs : 0 < s) (hxy : y < x) :
    s*y+h < s*x+h := by linarith [mul_lt_mul_of_pos_left hxy hs]

theorem exponent_gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1-((a-b)/(a+b))^2 = 4*a*b/(a+b)^2 := by
  have hd : a+b ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem gap_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1-((a-b)/(a+b))^2 ≤ 4*b/a := by
  rw [exponent_gap a b ha hb]
  apply (div_le_div_iff₀ (by positivity) ha).2
  nlinarith [mul_pos ha (sq_pos_of_pos hb), pow_pos hb 3]

theorem odd_ratio (a b : ℝ) (hab : b < a) (hb : 0 < b) :
    0 < (a-b)/(a+b) ∧ (a-b)/(a+b) < 1 := by
  have hd : 0 < a+b := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩

theorem finite_time_gap (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) (k : ℕ) :
    1 - x^k ≤ (k : ℝ) * (1-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hk : x^k ≤ 1 := pow_le_one₀ hx h
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]

theorem large_cells (a b N S : ℝ) (ha : 0 < a)
    (hS : 0 < S) (hb : b = 16*N/9) (h : N/2*S ≤ a) :
    4*b/a ≤ 128/(9*S) := by
  rw [div_le_div_iff₀ ha (by positivity), hb]
  nlinarith

variable {ι : Type} (s : Finset ι) (g h : ι → ℝ)

def paired (f : ι → ℝ) (i : ι) :=
  ∑ j ∈ s, (g i*g j + h i*h j) * f j

theorem paired_sum (f : ι → ℝ) (i : ι) :
    paired s g h f i =
    g i * (∑ j ∈ s, g j*f j) + h i * (∑ j ∈ s, h j*f j) := by
  simp only [paired, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem paired_even (a b : ℝ) (hg : ∑ j ∈ s, g j*g j = a)
    (hh : ∑ j ∈ s, h j*h j = a) (hc : ∑ j ∈ s, g j*h j = b) (i : ι) :
    paired s g h (fun j => g j+h j) i = (a+b)*(g i+h i) := by
  have h' : ∑ j ∈ s, h j*g j = b := by
    simpa only [mul_comm] using hc
  rw [paired_sum]
  simp only [mul_add, Finset.sum_add_distrib, hg, hh, hc, h']
  ring

theorem paired_odd (a b : ℝ) (hg : ∑ j ∈ s, g j*g j = a)
    (hh : ∑ j ∈ s, h j*h j = a) (hc : ∑ j ∈ s, g j*h j = b) (i : ι) :
    paired s g h (fun j => g j-h j) i = (a-b)*(g i-h i) := by
  have h' : ∑ j ∈ s, h j*g j = b := by
    simpa only [mul_comm] using hc
  rw [paired_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, hg, hh, hc, h']
  ring

theorem select_even (a b h : ℝ) (hd : 0 < a+b) :
    (h*(a+b) + h*(a+b))/(2*(a+b)) = h := by
  field_simp
  ring

theorem select_odd (a b h : ℝ) (hd : 0 < a+b) :
    (h*(a-b) - h*(-(a-b)))/(2*(a+b)) = h*((a-b)/(a+b)) := by
  field_simp
  ring

theorem kill_wrong_parity (h x : ℝ) : h*x+h*(-x) = 0 := by ring

theorem gaussian_tail_ratio (j : ℕ) :
    (2*(j : ℝ)+1)^2 ≥ 1+8*(j : ℝ) := by
  cases j with
  | zero => norm_num
  | succ j =>
    rw [Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]

theorem mesh_decay (A t : ℝ) (hA : 1 ≤ A) (ht : t ≤ 6*A) :
    t/A^3 ≤ 6/A^2 := by
  have ha : 0 < A := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg A)]

end UnifiedTheory.Audit.WilsonAffineArmBounds

