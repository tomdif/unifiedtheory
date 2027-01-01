/-
Finite time support sum, normalized eigenvalue error, and trial rotation
cost from WILSON_NEUTRAL_REDUCTION.md. The Wilson path integrals and
operator comparisons are analytic arguments in the accompanying note.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonNeutralReduction

open Finset

/-- Nonempty subsets of the B available boxes in one slice. -/
def active (B : ℕ) : Finset (Finset (Fin B)) :=
  (univ : Finset (Fin B)).powerset.erase ∅

theorem one_slice (B : ℕ) (z : ℝ) :
    (∑ a ∈ active B, z ^ a.card) = (1 + z) ^ B - 1 := by
  have total : (∑ a ∈ (univ : Finset (Fin B)).powerset, z ^ a.card) =
      (1 + z) ^ B := by
    simpa [add_comm] using sum_pow_mul_eq_add_pow z 1 (univ : Finset (Fin B))
  unfold active
  rw [sum_erase_eq_sub (by simp), total]
  simp

/-- A nonempty active set is required at every time. -/
theorem all_times (B T : ℕ) (z : ℝ) :
    (∑ a ∈ Fintype.piFinset (fun _ : Fin T => active B),
      ∏ i, z ^ (a i).card) = ((1 + z) ^ B - 1) ^ T := by
  rw [← one_slice, Finset.sum_pow']

/-- The top normalization costs at most one more eigenvalue error. -/
theorem normalized_error (x y top ε : ℝ) (hy : 0 ≤ y) (ht : 0 < top)
    (hyt : y ≤ top) (htop : |top - 1| ≤ ε) (hxy : |y - x| ≤ ε) :
    |y / top - x| ≤ 2 * ε := by
  have hs : |y / top - y| ≤ ε := by
    rw [show y / top - y = y / top * (1 - top) by
      rw [mul_sub, mul_one, div_mul_cancel₀ _ ht.ne'], abs_mul,
      abs_of_nonneg (div_nonneg hy ht.le), abs_sub_comm 1 top]
    exact (mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hyt)
      (abs_nonneg (top - 1))).trans ((one_mul _).le.trans htop)
  exact (abs_sub_le _ y _).trans ((add_le_add hs hxy).trans (by linarith))

/-- The neighboring rotations have cos = 5/r and sin = 1/r. -/
theorem trial_cost (r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = 26) :
    4 + 8 * (1 - 5 / r) + 2 * (1 - 5 / r) + 2 * (1 - 1 / r) =
      16 - 2 * r := by
  have h : 26 / r = r := (div_eq_iff hr.ne').mpr (by nlinarith)
  linarith [show (26 : ℝ) / r = 5 * (5 / r) + 1 / r by ring]

/-- Both trials for the two neighboring times are unit rotations. -/
theorem five_slice_pairs :
    (99 / 101 : ℝ) ^ 2 + (20 / 101) ^ 2 = 1 ∧
    (3599 / 3601 : ℝ) ^ 2 + (120 / 3601) ^ 2 = 1 := by
  norm_num

/-- Dot products give the cosines of the intermediate temporal angles. -/
theorem five_slice_cost :
    let c₁ : ℝ := 99 / 101
    let s₁ : ℝ := 20 / 101
    let c₂ : ℝ := 3599 / 3601
    let s₂ : ℝ := 120 / 3601
    4 + 8 * (2 - c₁ - c₂) + 2 * (1 - s₁) +
      2 * (1 - c₁ * c₂ - s₁ * s₂) + 2 * (1 - c₂) = 2107802 / 363701 := by
  norm_num

theorem five_slice_gain (r : ℝ) (hr : r ^ 2 = 26) :
    2107802 / 363701 < 16 - 2 * r := by
  have h : r < 5.1 := by
    by_contra! hc
    nlinarith
  linarith

end UnifiedTheory.Audit.WilsonNeutralReduction
