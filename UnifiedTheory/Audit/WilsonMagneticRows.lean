/-
Finite exterior-square calculation and final closure implication for
WILSON_MAGNETIC_ROWS. The probability estimates and spectral limits are
proved separately in the accompanying note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMagneticRows

theorem minor_identity {ι : Type*} (s : Finset ι) (x y w : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i*y j - y i*x j)^2 =
    2*((∑ i ∈ s, w i*(x i)^2)*(∑ i ∈ s, w i*(y i)^2) -
       (∑ i ∈ s, w i*(x i*y i))^2) := by
  let a (i : ι) := w i*(x i)^2
  let b (i : ι) := w i*(y i)^2
  let c (i : ι) := w i*(x i*y i)
  have hh : ∀ i j, w i * w j * (x i*y j - y i*x j)^2 =
      a i*b j+b i*a j-2*(c i*c j) := by
    intro i j
    dsimp [a,b,c]
    ring
  simp only [hh, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  dsimp [a,b,c]
  ring

theorem exterior_inequality {ι : Type*} (s : Finset ι) (x y w : ι → ℝ)
    (l : ℝ) (hp : 0 ≤ l) (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i*w j ≤ l) :
    (∑ i ∈ s, w i*(x i)^2)*(∑ i ∈ s, w i*(y i)^2) -
      (∑ i ∈ s, w i*(x i*y i))^2 ≤ l*(∑ i ∈ s, (x i)^2)*(∑ i ∈ s, (y i)^2) := by
  have h : ∑ i ∈ s, ∑ j ∈ s, w i*w j*(x i*y j-y i*x j)^2 ≤
      l * (∑ i ∈ s, ∑ j ∈ s, (1:ℝ)*1*(x i*y j-y i*x j)^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    by_cases hne : i=j
    · subst j
      rw [mul_comm (x i) (y i)]
      simp
    · simp only [one_mul]
      exact mul_le_mul_of_nonneg_right (hl i hi j hj hne) (sq_nonneg _)
  rw [minor_identity s x y w, minor_identity s x y (fun _ => (1:ℝ))] at h
  simp only [one_mul] at h
  nlinarith [mul_nonneg hp (sq_nonneg (∑ i ∈ s, (x i*y i)))]

theorem product_loss {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ x i) (h' : ∀ i ∈ s, x i ≤ 1) :
    1-(∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1-x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hn : ∀ j ∈ s, 0 ≤ x j := fun j hj => h j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ s, x j ≤ 1 := fun j hj => h' j (mem_insert_of_mem hj)
    have h0 := h i (mem_insert_self i s)
    have h1 := h' i (mem_insert_self i s)
    have aux := mul_le_mul_of_nonneg_left (ih hn ht) (sub_nonneg.mpr h1)
    rw [prod_insert his,sum_insert his]
    nlinarith [mul_nonneg h0 (sum_nonneg hn)]

theorem scalar_radius : (0.00351:ℝ) < 0.00371*(1-0.00371)^12 := by norm_num

theorem weighted_square (s t d : ℝ) (hs : s ≤ 0.033886*t) :
    (s + d)/2 ≤ d/2 + 0.016943*t := by linarith

-- Y is the fourth root of U(4). We derive the test without assuming it initially.
theorem threshold (y : ℝ)
    (h : y^2 ≤ 0.1014889 + 0.016943*(y-0.31858)) :
    y^2 < 0.1014889 := by
  by_contra! hy
  have h' : 0.31858 ≤ y := by linarith
  nlinarith [mul_nonneg (show 0 ≤ y-0.31858 by linarith)
    (show 0 ≤ y+0.31858-0.016943 by linarith)]

theorem simple_test (y B : ℝ) (hB : B ≤ 0.06672)
    (h : y^2 ≤ 0.056187+B/1.67219 + 0.016943*y) :
    y^2 < 0.1014889 := by
  apply threshold
  have b := div_le_div_of_nonneg_right hB (show (0:ℝ) ≤ 1.67219 by norm_num)
  norm_num at b h ⊢
  linarith

theorem dressed_test (y B : ℝ) (hB : B ≤ 0.05000)
    (h : y^2 ≤ 0.066186+B/1.67219 + 0.016943*y) :
    y^2 < 0.1014889 := by
  apply threshold
  have b := div_le_div_of_nonneg_right hB (show (0:ℝ) ≤ 1.67219 by norm_num)
  norm_num at b h ⊢
  linarith

theorem clock_input (y : ℝ) (h : y^2 < 0.1014889) : y^4 < 0.01030 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 0.1014889+y^2 by positivity)]

end UnifiedTheory.Audit.WilsonMagneticRows
