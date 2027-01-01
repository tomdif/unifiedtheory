/-
The clipped growth argument and the per-volume trace criterion.
The step bounds come from the Wilson transfer comparisons and the Arb replay.
-/
import UnifiedTheory.Audit.WilsonEntropyExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonAspectSeed

/-- A deficient step pays its own lower rate and restores the main bound at
the very next step. No gap between two such pairs is required. -/
theorem clipped (P : ℕ → Prop) (B : ℕ → Prop) (start : P 0)
    (step : ∀ j, P j → P (j + 1) ∨ (B (j + 1) ∧ P (j + 2))) (n : ℕ) :
    P n ∨ (B n ∧ P (n + 1)) := by
  induction n with
  | zero => exact Or.inl start
  | succ j ih =>
    rcases ih with h | ⟨_, h⟩
    · exact step j h
    · exact Or.inl h

/-- Every side beyond the stated cutoff fits the same two starting clocks. -/
theorem scaling (n : ℕ) (hn : 1522 ≤ n) :
    39 * ((n + 39) / 40) ≤ n ∧ n ≤ 40 * ((n + 39) / 40) := by
  omega

theorem physical_rate {n m : ℝ} (hm : 0 < m) (hn : 39 * m ≤ n) :
    1 / (25 * n) ≤ 1 / (975 * m) := by
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem tail (z : ℕ → ℝ)
    (start : 18894062709942 / 1000000000000 ≤ z 15000)
    (step : ∀ j : ℕ, 15000 ≤ j → 15 ≤ z j →
      z j / j - (3003 / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 15000 ≤ n) :
    1 / 975 + (3003 / 1000) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at *; linarith
  | succ j hj ih =>
    have h : (15000 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hp : 0 < 3003 / 1000 / ((j : ℝ) - 1) :=
      div_pos (by norm_num) (sub_pos.mpr hj1)
    have hz : 1 / 975 ≤ z j / j := by linarith
    have hz' := (le_div_iff₀ hj0).mp hz
    have ht := WilsonEntropyExtension.reserve_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ht

open Real

def y (x : ℝ) := log (1 + exp (-x))
def signTerm (d x : ℝ) := 3 * (1 + exp x) * (y x - d) - x

theorem y_deriv (x : ℝ) :
    HasDerivAt y (-(1 / (1 + exp x))) x := by
  have h : 1 + exp (-x) ≠ 0 := by positivity
  have h' := (((hasDerivAt_id' x).neg.exp).const_add (1 : ℝ)).log h
  unfold y
  convert h' using 1
  simp only [Pi.neg_apply, exp_neg]
  field_simp
  ring

theorem merit_deriv (d x : ℝ) :
    HasDerivAt (fun a => a ^ 3 * (y a - d)) (x ^ 2 / (1 + exp x) * signTerm d x) x := by
  have h := ((hasDerivAt_id' x).pow 3).mul ((y_deriv x).sub_const d)
  convert h using 1
  unfold signTerm
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem sign_deriv (d x : ℝ) :
    HasDerivAt (signTerm d) (3 * exp x * (y x - d) - 4) x := by
  have h := ((((hasDerivAt_exp x).const_add (1 : ℝ)).const_mul (3 : ℝ)).mul
    ((y_deriv x).sub_const d)).sub (hasDerivAt_id' x)
  unfold signTerm
  convert h using 1
  field_simp
  ring

theorem sign_slope {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    3 * exp x * (y x - d) - 4 ≤ -1 := by
  have hm : y x - d ≤ exp (-x) := by
    unfold y
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + exp (-x) by positivity)]
  have ht := mul_le_mul_of_nonneg_left hm (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at ht
  linarith

end UnifiedTheory.Audit.WilsonAspectSeed
