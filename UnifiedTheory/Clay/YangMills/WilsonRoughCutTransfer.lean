import Mathlib

/-! Repeatedly censoring middle time cuts of a contraction. The Wilson
input is a two-tick estimate after integrating the center slice. -/

namespace UnifiedTheory.Clay.YangMills.WilsonRoughCutTransfer

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- If one insertion changes a two-step transfer by at most p, the error
over n intermediate cuts is at most n p. No commutation is required. -/
theorem middle_cut_error (M keep : A) (p : ℝ) (hM : ‖M‖ ≤ 1)
    (hkeep : ‖keep‖ ≤ 1) (hone : ‖M * M - M * keep * M‖ ≤ p) (n : ℕ) :
    ‖M ^ (n + 1) - M * (keep * M) ^ n‖ ≤ n * p := by
  have hm : ∀ k : ℕ, ‖M ^ k‖ ≤ 1 := fun k =>
    (norm_pow_le M k).trans (by simpa using pow_le_pow_left₀ (norm_nonneg M) hM k)
  have hk : ‖keep * M‖ ≤ 1 := calc
    _ ≤ ‖keep‖ * ‖M‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul hkeep hM (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : M ^ (n + 1 + 1) - M * (keep * M) ^ (n + 1) =
        (M ^ (n + 1) - M * (keep * M) ^ n) * (keep * M) +
          M ^ n * (M * M - M * keep * M) := by
      rw [pow_succ (keep * M) n, pow_succ M (n+1), pow_succ M n]
      noncomm_ring
    rw [hid]
    calc
      _ ≤ ‖M ^ (n + 1) - M * (keep * M) ^ n‖ * ‖keep * M‖ +
          ‖M ^ n‖ * ‖M * M - M * keep * M‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖M ^ (n + 1) - M * (keep * M) ^ n‖ * 1 +
          1 * ‖M * M - M * keep * M‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _))
      _ ≤ n * p + p := by simpa using add_le_add ih hone
      _ = _ := by push_cast; ring

end UnifiedTheory.Clay.YangMills.WilsonRoughCutTransfer
