/-
  Operator estimates used in WILSON_FLUX_GAP.md.
  The gauge integral, the twist estimates and the spectral min–max
  argument are analytic inputs. The estimates here hold without
  commutativity, a finite dimension or a spectral gap.
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonFluxGap

section
variable {R : Type*} [NormedRing R] {P B : R} {ε η q : ℝ}

/-- One endpoint may be changed at quadratic cost. -/
theorem mixed_error (hP : ‖P‖ ≤ 1) (he : ‖B - P‖ ≤ ε)
    (ht : ‖P * (B - P) * P‖ ≤ η) :
    ‖B * (B - P) * P‖ ≤ η + ε ^ 2 := by
  have he0 := (norm_nonneg _).trans he
  calc
    ‖B * (B - P) * P‖ = ‖P * (B - P) * P + (B - P) * (B - P) * P‖ := by
      congr 1
      noncomm_ring
    _ ≤ η + ‖(B - P) * (B - P) * P‖ := (norm_add_le _ _).trans (add_le_add_left ht _)
    _ ≤ η + ε ^ 2 := by
      gcongr
      calc
        ‖(B - P) * (B - P) * P‖ ≤ ‖(B - P) * (B - P)‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ (ε * ε) * 1 := mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul he he (norm_nonneg _) he0)) hP (norm_nonneg _) (by positivity)
        _ = ε ^ 2 := by ring

/-- Both endpoints can be changed. This is the error in the variational argument. -/
theorem sandwich_error (hP : ‖P‖ ≤ 1) (he : ‖B - P‖ ≤ ε)
    (ht : ‖P * (B - P) * P‖ ≤ η) :
    ‖B * (B - P) * B‖ ≤ η + (2 + ε) * ε ^ 2 := by
  have he0 := (norm_nonneg _).trans he
  have hb : ‖B‖ ≤ 1 + ε := by
    calc
      ‖B‖ = ‖P + (B - P)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hP he)
  calc
    ‖B * (B - P) * B‖ = ‖B * (B - P) * P + B * (B - P) * (B - P)‖ := by
      congr 1
      noncomm_ring
    _ ≤ (η + ε ^ 2) + ‖B * (B - P) * (B - P)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (mixed_error hP he ht) _)
    _ ≤ (η + ε ^ 2) + (1 + ε) * ε * ε := by
      apply add_le_add le_rfl
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hb he (norm_nonneg _) (by positivity))) he (norm_nonneg _) (by positivity))
    _ = η + (2 + ε) * ε ^ 2 := by ring

variable [NormOneClass R]

theorem middle_error (hP : ‖P‖ ≤ 1) (hb : ‖B‖ ≤ q) (hq : 1 ≤ q)
    (n : ℕ) :
    ‖B ^ (n + 1) * P - B * P ^ (n + 1)‖ ≤ n * q ^ n * ‖B * (B - P) * P‖ := by
  have hq0 : 0 ≤ q := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ‖P ^ n‖ ≤ 1 := (norm_pow_le P n).trans (pow_le_one₀ (norm_nonneg P) hP)
    calc
      ‖B ^ (n + 1 + 1) * P - B * P ^ (n + 1 + 1)‖ =
          ‖B * (B ^ (n + 1) * P - B * P ^ (n + 1)) + B * (B - P) * P * P ^ n‖ := by
        congr 1
        rw [pow_succ' B (n + 1), pow_succ' P (n + 1), pow_succ' P n]
        noncomm_ring
      _ ≤ ‖B‖ * ‖B ^ (n + 1) * P - B * P ^ (n + 1)‖ + ‖B * (B - P) * P‖ * ‖P ^ n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ q * (n * q ^ n * ‖B * (B - P) * P‖) + ‖B * (B - P) * P‖ * q ^ (n + 1) :=
        add_le_add (mul_le_mul hb ih (norm_nonneg _) hq0)
          (mul_le_mul_of_nonneg_left (hp.trans (one_le_pow₀ hq)) (norm_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) * ‖B * (B - P) * P‖ := by
        push_cast
        rw [pow_succ]
        ring

/-- Only the two ends pay the raw norm error. Each additional tick
    pays the smaller sandwiched error and a quadratic correction. -/
theorem power_error (hP : ‖P‖ ≤ 1) (hb : ‖B‖ ≤ q) (hq : 1 ≤ q)
    (he : ‖B - P‖ ≤ ε) (ht : ‖P * (B - P) * P‖ ≤ η) (n : ℕ) :
    ‖B ^ (n + 2) - P ^ (n + 2)‖ ≤ q ^ (n + 1) * ε + n * q ^ n * (η + ε ^ 2) + ε := by
  have hq0 : 0 ≤ q := by linarith
  have hb' : ‖B ^ (n + 1)‖ ≤ q ^ (n + 1) :=
    (norm_pow_le B _).trans (pow_le_pow_left₀ (norm_nonneg _) hb _)
  have hp : ‖P ^ (n + 1)‖ ≤ 1 :=
    (norm_pow_le P _).trans (pow_le_one₀ (norm_nonneg P) hP)
  have he0 := (norm_nonneg _).trans he
  calc
    ‖B ^ (n + 2) - P ^ (n + 2)‖ =
        ‖B ^ (n + 1) * (B - P) + (B ^ (n + 1) * P - B * P ^ (n + 1)) + (B - P) * P ^ (n + 1)‖ := by
      congr 1
      rw [pow_succ B (n + 1), pow_succ' P (n + 1)]
      noncomm_ring
    _ ≤ ‖B ^ (n + 1) * (B - P)‖ + ‖B ^ (n + 1) * P - B * P ^ (n + 1)‖ + ‖(B - P) * P ^ (n + 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      apply add_le_add
      · apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul hb' he (norm_nonneg _) (by positivity))
        · exact (middle_error hP hb hq n).trans
            (mul_le_mul_of_nonneg_left (mixed_error hP he ht) (by positivity))
      · exact (norm_mul_le _ _).trans ((mul_le_mul he hp (norm_nonneg _) he0).trans
          (le_of_eq (mul_one _)))

end
end UnifiedTheory.Audit.WilsonFluxGap
