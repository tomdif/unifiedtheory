/-
  Finite algebra in WILSON_RAY_RESPONSE.md. The Wilson law, dynamics,
  conditional expectation estimates and passage to the limit are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRayResponse
open Finset

theorem mixed_cancellation {Ω : Type*} (s : Finset Ω)
    (p x y u v : Ω → ℝ)
    (h₁ : ∑ w ∈ s, p w * u w * v w = ∑ w ∈ s, p w * x w * y w)
    (h₂ : ∑ w ∈ s, p w * u w * y w = ∑ w ∈ s, p w * x w * y w)
    (h₃ : ∑ w ∈ s, p w * x w * v w = ∑ w ∈ s, p w * x w * y w) :
    ∑ w ∈ s, p w * (u w - x w) * (v w - y w) = 0 := by
  calc
    _ = ∑ w ∈ s, (p w*u w*v w - p w*u w*y w - p w*x w*v w + p w*x w*y w) := by
      apply sum_congr rfl
      intro w _
      ring
    _ = 0 := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h₁, h₂, h₃]
      ring

theorem expand_square {Ω : Type*} (s : Finset Ω) (p a b : Ω → ℝ) :
    ∑ w ∈ s, p w * (a w + b w)^2 =
      (∑ w ∈ s, p w * (a w)^2) + (∑ w ∈ s, p w * (b w)^2)
       + 2 * (∑ w ∈ s, p w * a w * b w) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  ring

theorem last_neighbor {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) (x : ℕ → Ω → ℝ)
    (h : ∀ i j : ℕ, i+1 < j → ∑ w ∈ s, p w*x i w*x j w = 0) (n : ℕ) :
    ∑ w ∈ s, p w*(∑ i ∈ range (n+1), x i w)*x (n+1) w =
      ∑ w ∈ s, p w*x n w*x (n+1) w := by
  calc
    _ = ∑ w ∈ s, ∑ i ∈ range (n+1), p w*x i w*x (n+1) w := by
      apply sum_congr rfl
      intro w _
      rw [mul_sum, sum_mul]
    _ = _ := by
      rw [sum_comm, sum_range_succ]
      have z : ∑ i ∈ range n, ∑ w ∈ s, p w*x i w*x (n+1) w = 0 := by
        apply sum_eq_zero
        intro i hi
        exact h i (n+1) (Nat.succ_lt_succ (mem_range.mp hi))
      rw [z, zero_add]

theorem adjacent_identity {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) (x : ℕ → Ω → ℝ)
    (h : ∀ i j : ℕ, i+1 < j → ∑ w ∈ s, p w*x i w*x j w = 0) (n : ℕ) :
    ∑ w ∈ s, p w*(∑ i ∈ range (n+1), x i w)^2 =
      (∑ i ∈ range (n+1), ∑ w ∈ s, p w*(x i w)^2) +
        2 * ∑ i ∈ range n, ∑ w ∈ s, p w*x i w*x (i+1) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∑ w ∈ s, p w*((∑ i ∈ range (n+1), x i w)+x (n+1) w)^2 := by
        apply sum_congr rfl
        intro w _
        rw [sum_range_succ]
      _ = _ := by
        rw [expand_square s p (fun w => ∑ i ∈ range (n+1), x i w) (x (n+1))]
        rw [ih, last_neighbor s p x h n]
        rw [sum_range_succ (fun i => ∑ w ∈ s, p w*(x i w)^2) (n+1),
            sum_range_succ (fun i => ∑ w ∈ s, p w*x i w*x (i+1) w) n]
        ring

theorem measure_budget {ι : Type*} (s : Finset ι) (u d a : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i)
    (hb : ∀ i ∈ s, u i ≤ 4 * a i * (d i)^2) :
    ∑ i ∈ s, u i / (d i)^2 ≤ 4 * ∑ i ∈ s, a i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact (div_le_iff₀ (pow_pos (hd i hi) 2)).mpr (hb i hi)

theorem vector_allowance {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → κ → ℝ) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (h : ∀ i ∈ s, ∑ j ∈ t, (a i j)^2 ≤ 1) :
    ∑ j ∈ t, ∑ i ∈ s, (a i j)^2*z i ≤ ∑ i ∈ s, z i := by
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_mul]
  exact mul_le_of_le_one_left (hz i hi) (h i hi)

theorem terminal_cost {x t : ℝ} (h : x ≤ t^2/4 + t/2) :
    x ≤ (t/2+1/2)^2 := by
  linarith

theorem covariance_coefficient (e : ℝ) : e + (8-e) - 2*2 = 4 := by ring

theorem sweep_coefficient (m : ℝ) : (8*m + 2*(4*m))/16 = m := by ring

end UnifiedTheory.Audit.WilsonRayResponse
