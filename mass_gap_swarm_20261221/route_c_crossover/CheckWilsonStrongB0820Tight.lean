/-
Auto-generated and verified by verify_b0820_tight_sectors.py --lean.
Certifies infinite-tail induction for upgraded 5-digit sectorwise b = 0.820 (41/50)
with gap >= 11/200 from terminal clock t = 1800 (z >= 15, c = 3003/1000).
-/
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace Wave11StrongB0820Tight

theorem tail_820_tight (z : ℕ → ℝ)
    (start : (11 : ℝ) / 200 + (3003 / 1000) / 1799 ≤ z 1800 / 1800)
    (step : ∀ j : ℕ, 1800 ≤ j → 15 ≤ z j →
      z j / j - (3003 / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 1800 ≤ n) :
    (11 : ℝ) / 200 + (3003 / 1000) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at start ⊢; exact start
  | succ j hj ih =>
    have hj' : (1800 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (3 : ℝ) / j ≤ (3003 / 1000 : ℝ) / ((j : ℝ) - 1) := by
      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]
      linarith
    have h : (11 : ℝ) / 200 * j + 3 ≤ z j := by
      have h' : (11 : ℝ) / 200 + 3 / j ≤ z j / j := by linarith
      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne'] at h'
      exact h'
    have hstep := step j hj (by linarith)
    have hsub : (0 : ℝ) < (j : ℝ) - 1 := sub_pos.mpr hj1
    have hstep2 : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 ≥ 1 / (j : ℝ) := by
      have h1 : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj0
      rw [ge_iff_le, sub_eq_add_neg, ← sub_eq_add_neg]
      have hmul : (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 - 1 / (j : ℝ)) * (((j : ℝ) - 1) * (j : ℝ) ^ 2) = 1 := by
        field_simp [hsub.ne', hj0.ne']
        ring
      nlinarith [mul_pos hsub h1]
    have hfin : (11 : ℝ) / 200 + (3003 / 1000 : ℝ) / (j : ℝ) ≤ z (j + 1) / ((j : ℝ) + 1) := by
      have hc : (0 : ℝ) ≤ (3003 / 1000 : ℝ) := by norm_num
      have hmul2 : ((3003 : ℝ) / 1000) * (1 / (j : ℝ)) ≤ ((3003 : ℝ) / 1000) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hc
      rw [mul_sub, mul_one_div, mul_one_div, mul_one_div] at hmul2
      linarith
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hfin

#print axioms tail_820_tight
end Wave11StrongB0820Tight
