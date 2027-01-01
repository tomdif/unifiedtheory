/-
Finite implications for WILSON_ODD_UPPER.md. All transfer, Fourier,
integration and passage-to-the-limit hypotheses are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonOddUpper

theorem cube_shell (n : ℝ) :
    (2 * n+1) ^ 3 - (2 * n-1) ^ 3 = 24 * n ^ 2+2 := by ring

theorem odd_direction {s h a : ℝ} (ha : 0 ≤ a) (he : s = h - a) :
    s ≤ h := by linarith

theorem any_direction {s h a H : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hu : s ≤ H) (hv : h ≤ H) (he : s = h - a ∨ s = h + a) :
    a ≤ 2 * H := by
  rcases he with he | he <;> linarith

theorem poisson_lower {t s q : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (hp : 0 < q) (hq : q ≤ 2 * t ^ 2) :
    1 / (2 * t) ≤ s / q := by
  rw [div_le_div_iff₀ (by linarith) hp]
  nlinarith

theorem multiplier_lower {t r p q w : ℝ} (ht : 0 < t)
    (hr : 1 / (4 * t) ≤ r) (hp : 1 / (2 * t) ≤ p)
    (hq : 1 / (2 * t) ≤ q) (hw : 1 / (2 * t) ≤ w) :
    1 / (32 * t ^ 4) ≤ r * p * q * w := by
  have h : 1 / (32 * t ^ 4) = 1/(4 * t) * (1/(2 * t)) * (1/(2 * t)) * (1/(2 * t)) := by
    field_simp
    ring
  rw [h]
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  exact mul_le_mul (mul_le_mul (mul_le_mul hr hp (by positivity)
    (le_trans (by positivity) hr)) hq (by positivity)
    (mul_nonneg (le_trans (by positivity) hr) hp0)) hw (by positivity)
    (mul_nonneg (mul_nonneg (le_trans (by positivity) hr) hp0) hq0)

theorem bootstrap {t I N H : ℝ} (ht : 0 < t) (hI : I ≤ 2 * H)
    (hN : N / (32 * t ^ 4) ≤ I) :
    N ≤ 64 * t ^ 4 * H := by
  rw [div_le_iff₀ (by positivity)] at hN
  linarith [mul_le_mul_of_nonneg_left hI (show 0 ≤ 32 * t ^ 4 by positivity)]

theorem fourth_budget {I U M : ℝ}
    (hI : (I - M) / 4 ≤ 64 * U) (hM : M ≤ 4 * U) :
    I ≤ 260 * U := by linarith

theorem block_offset (N i j : ℤ) :
    2 * N + 1 + j - (N - 1 - i) = N + 2 + i + j := by ring

theorem geometric_weight {w : ℝ} (hw : 0 < w) :
    w ^ 3 / (1 - w ^ 2) ^ 2 * (w ^ 2 / (1 - w ^ 2) ^ 2) =
      w / (w⁻¹ - w) ^ 4 := by
  have h : w⁻¹ - w = (1 - w ^ 2) / w := by field_simp
  rw [h, div_pow, div_div_eq_mul_div, div_mul_div_comm, ← pow_add]
  ring

theorem variance_budgets {ι : Type*} (s : Finset ι) (u v m : ι → ℝ)
    (hw : ∀ i ∈ s, u i ≤ m i) (hv : ∀ i ∈ s, v i ≤ 4 * m i)
    {U : ℝ} (h : ∑ i ∈ s, m i ≤ 260 * U) :
    ∑ i ∈ s, u i ≤ 260 * U ∧ ∑ i ∈ s, v i ≤ 1040 * U := by
  refine ⟨(sum_le_sum hw).trans h, (sum_le_sum hv).trans ?_⟩
  rw [← mul_sum]
  linarith

end UnifiedTheory.Audit.WilsonOddUpper
