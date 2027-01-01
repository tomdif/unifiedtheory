import Mathlib

/-! Scalar power and resolvent estimates for comparing two positive contractions. -/

namespace YangMillsMassGap.SynchronizedUpdate

theorem remaining_power (n : ℕ) {t : ℝ} (ht' : t ≤ 1) :
    (1 + (n : ℝ) * t) * (1 - t) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : (1 + ((n : ℝ) + 1) * t) * (1 - t) ≤ 1 + (n : ℝ) * t := by
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg t)]
    calc
      _ = ((1 + ((n : ℝ) + 1) * t) * (1 - t)) * (1 - t) ^ n := by ring
      _ ≤ (1 + (n : ℝ) * t) * (1 - t) ^ n :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (sub_nonneg.mpr ht') _)
      _ ≤ 1 := ih

theorem saved_power (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 - (1 - t) ^ n ≤ (n : ℝ) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hpow : (1 - t) ^ n ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr ht') (by linarith)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hpow)]

theorem power_resolvent_sandwich (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((n : ℝ) * t) / (1 + (n : ℝ) * t) ≤ 1 - (1 - t) ^ n ∧
    1 - (1 - t) ^ n ≤ 2 * ((n : ℝ) * t) / (1 + (n : ℝ) * t) := by
  have hz : 0 < 1 + (n : ℝ) * t := by positivity
  have hp : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht') _
  constructor
  · apply (div_le_iff₀ hz).2
    nlinarith [remaining_power n ht']
  · apply (le_div_iff₀ hz).2
    have hs := saved_power n ht ht'
    have hprod : 0 ≤ ((n : ℝ) * t) * (1 - t) ^ n := by positivity
    nlinarith

end YangMillsMassGap.SynchronizedUpdate

#print axioms YangMillsMassGap.SynchronizedUpdate.power_resolvent_sandwich
