/-
Finite measure steps in WILSON_EXPONENTIAL_TESTS.md.
The Wilson strip and conditional mixture bounds are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset Real
namespace UnifiedTheory.Audit.WilsonExponentialTests

theorem marked_tail {p a u : ℝ} (h : p * exp u ≤ exp a) :
    p ≤ exp (a - u) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos u)]
  exact h

theorem normalized_leaf {ι : Type*} (s : Finset ι) (p f : ι → ℝ) {a : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i * (f i) ^ 2 ≤ 1)
    {j : ι} (hj : j ∈ s) (ha : a ≤ p j) : a * (f j) ^ 2 ≤ 1 := by
  have h' := Finset.single_le_sum
    (f := fun i => p i * (f i) ^ 2)
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) hj
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (h'.trans h)

theorem relative_test {ι : Type*} (s : Finset ι) (p u f : ι → ℝ) {ε : ℝ}
    (h : ∀ i ∈ s, |p i - u i| ≤ ε * u i) :
    |(∑ i ∈ s, p i * f i) - ∑ i ∈ s, u i * f i| ≤
      ε * ∑ i ∈ s, u i * |f i| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [← sub_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

theorem residue_l2 {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ 2 * (s.card : ℝ) * p i)
    (hf : ∑ i ∈ s, p i * (f i) ^ 2 ≤ 1) :
    (∑ i ∈ s, |f i|) ^ 2 ≤ 2 * (s.card : ℝ) ^ 2 := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |f i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h₁
  have h₂ : ∑ i ∈ s, (f i) ^ 2 ≤ 2 * (s.card : ℝ) := by
    calc
      _ ≤ 2 * (s.card : ℝ) * ∑ i ∈ s, p i * (f i) ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg (f i))
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hf
                    (show 0 ≤ 2 * (s.card : ℝ) by positivity)
  calc
    _ ≤ _ := h₁
    _ ≤ (s.card : ℝ) * (2 * s.card) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem signed_heat {ι : Type*} (s : Finset ι) (w E : ι → ℝ) {j θ : ℝ}
    (hj : 0 ≤ j) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s with E i ≤ θ, w i ≤
      exp (j * θ) * ∑ i ∈ s, w i * exp (-j * E i) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ s with E i ≤ θ, exp (j * θ) * (w i * exp (-j * E i)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hθ⟩ := mem_filter.mp hi
      have ha : 1 ≤ exp (j * θ + -j * E i) := by
        rw [Real.one_le_exp_iff]
        nlinarith [mul_le_mul_of_nonneg_left hθ hj]
      rw [Real.exp_add] at ha
      simpa only [mul_one, mul_left_comm (w i) (exp (j * θ))] using
        mul_le_mul_of_nonneg_left ha (hw i hi)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro i hi _
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw i hi) (Real.exp_pos _).le)

end UnifiedTheory.Audit.WilsonExponentialTests
