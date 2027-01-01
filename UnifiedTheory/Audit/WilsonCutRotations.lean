/-
Scalar part of WILSON_CUT_ROTATIONS.md. The Haar flow, kernel derivatives,
and the spectral and measure-theoretic statements are analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Audit.WilsonCutRotations

theorem four_velocities (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem log_kernel_curvature (B : ℝ) : 4 * 4 * B / 2 + B = 9 * B := by ring

theorem acceptance_weights {h k L p q m : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hL : 0 ≤ L)
    (hm : 0 ≤ m) (hmh : m ≤ h ^ 2) (hmk : m ≤ k ^ 2)
    (hgood : p ≤ L * q) :
    m * p ≤ h ^ 2 * p ∧ m * p ≤ h * (L * k * q) := by
  have hmk' : m ≤ h * k := by
    rcases le_total h k with hle | hle
    · nlinarith [mul_le_mul_of_nonneg_left hle hh.le]
    · nlinarith [mul_le_mul_of_nonneg_left hle hk.le]
  exact ⟨mul_le_mul_of_nonneg_right hmh hp,
    calc
      m * p ≤ m * (L * q) := mul_le_mul_of_nonneg_left hgood hm
      _ ≤ h * k * (L * q) := mul_le_mul_of_nonneg_right hmk' (mul_nonneg hL hq)
      _ = h * (L * k * q) := by ring⟩

theorem score_tail_cost (x y : ℝ) :
    x ^ 2 ≤ (x - y) ^ 2 + 2 * x * y := by nlinarith [sq_nonneg y]

theorem two_endpoint_loss {G₁ G₂ B₁ B₂ D L T : ℝ}
    (g₁ : G₁ ≤ 2 * (1 + L) * D) (g₂ : G₂ ≤ 2 * (1 + L) * D)
    (b₁ : B₁ ≤ 4 * (D + 2 * T)) (b₂ : B₂ ≤ 4 * (D + 2 * T)) :
    (G₁ + G₂ + B₁ + B₂) / 4 ≤ (3 + L) * D + 4 * T := by linarith

theorem threshold_balance (u v : ℝ) :
    -u ^ 2 + v ^ 2 + 2 * v * (u - v) = -(u - v) ^ 2 := by ring

theorem tail_balance (u v : ℝ) :
    (u - v) ^ 2 - 2 * (u - v) ^ 2 = -(u - v) ^ 2 := by ring

theorem cutoff_sum {D L T R : ℝ} (hd : D ≤ R) (hl : L * D ≤ R) (ht : T ≤ R) :
    (3 + L) * D + 4 * T ≤ 8 * R := by linarith

end UnifiedTheory.Audit.WilsonCutRotations
