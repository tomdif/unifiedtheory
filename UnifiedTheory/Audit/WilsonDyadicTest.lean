/-
Finite comparison and cancellation for WILSON_DYADIC_TEST.md.
No upper bound on the Wilson partition differences is assumed by the identities.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonDyadicTest

/-- One common bulk counterterm at two different aspect ratios. -/
theorem bulk_cancel (log₁ log₂ f n m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    (log₁ - f * m * n ^ 4) / m -
    (log₂ - f * k * (2 * n) ^ 4) / (16 * k) = log₁ / m - log₂ / (16 * k) := by
  field_simp
  ring

/-- Shift to the right by one scale while preserving the discounted sum. -/
theorem tail_identity (B : ℕ → ℝ) (j r : ℕ) :
    (∑ k ∈ range r, (1 / 16 : ℝ) ^ k *
      (B (j + k) - B (j + k + 1) / 16)) =
      B j - (1 / 16 : ℝ) ^ r * B (j + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, pow_succ, ← Nat.add_assoc]
    ring

/-- The integral of the cubic chord is bounded by the two endpoint readings. -/
theorem integrated_chord {h₀ h₁ h₂ h₃ B C : ℝ}
    (hx : h₀ ≤ B) (hy : h₁ ≤ 2 * h₀) (hz : h₂ ≤ 4 * h₀) (ht : 2 * h₃ ≤ C) :
    (h₀ + h₁ + h₂ + h₃) / 4 ≤ 2 * (B - C / 16) + (C - B) / 4 := by
  linarith

theorem cumulative_cost (A B : ℕ → ℝ)
    (h : ∀ j, A j ≤ 2 * (B j - B (j + 1) / 16) + (B (j + 1) - B j) / 4)
    (n : ℕ) :
    (∑ j ∈ range n, A j) ≤
      2 * (∑ j ∈ range n, (B j - B (j + 1) / 16)) + (B n - B 0) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [h n]

end UnifiedTheory.Audit.WilsonDyadicTest
