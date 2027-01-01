/-
Finite steps of WILSON_ORIENTATION_SUM.md, including the uniform bound for
the sum over any number of dyadic scales. Positivity of the Wilson transfers
and the upper bound on the variance are inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonOrientationSum

theorem fejer_weight (r : ℝ) {n : ℝ} (hn : 0 < n) :
    (1 - r / (2 * n)) - (1 - r / n) = r / (2 * n) := by
  field_simp
  ring

theorem fejer_constant {n : ℝ} (hn : 0 ≤ n) :
    n ^ 4 ≤ 10 * (n / 4 * (3 * n / 4) ^ 3) := by
  linarith [pow_nonneg hn 4]

theorem step_sum {B N : ℕ → ℝ}
    (h : ∀ j, N j ≤ 10 * (B (j + 1) - B j)) (k : ℕ) :
    ∑ j ∈ range k, N j ≤ 10 * (B k - B 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith [h k]

theorem dyadic_budget {B N : ℕ → ℝ} {U C : ℝ}
    (h : ∀ j, N j ≤ 10 * (B (j + 1) - B j))
    (hu : B 0 = U) (hc : ∀ j, B j ≤ C) (k : ℕ) :
    256 * (∑ j ∈ range k, N j) + 64 * U ≤ 2560 * (C - U) + 64 * U := by
  linarith [step_sum h k, hc k]

theorem shell_size (r : ℝ) :
    (2 * r + 1) ^ 4 - (2 * r - 1) ^ 4 = 64 * r ^ 3 + 16 * r := by ring

theorem shell_upper {r : ℝ} (hr : 1 ≤ r) :
    64 * r ^ 3 + 16 * r ≤ 80 * r ^ 3 := by
  have h : r ≤ r ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ r by linarith)]

theorem swap_witness {x c : ℝ} (hx : 0 ≤ x) (h : x < 1) (hc : c ≤ 1) :
    0 < 1 + x ^ 2 - 2 * x * c := by
  have hs : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hc hx]

end UnifiedTheory.Audit.WilsonOrientationSum
