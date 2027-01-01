/-
Finite ingredients of the large periodic Wilson comparison. The actual
Hilbert-space kernels, gauge integration and asymptotic analysis remain
analytic. No assertion here identifies the continuum transfer.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonLargeVolume

open Finset

/-- Squared norm of the kernel obtained by joining two successive strips. -/
theorem join_strips {ι κ ν : Type} (I : Finset ι) (J : Finset κ) (L : Finset ν)
    (a : ι → κ → ℝ) (b : κ → ν → ℝ) :
    (∑ i ∈ I, ∑ l ∈ L, (∑ j ∈ J, a i j * b j l) ^ 2) ≤
    (∑ i ∈ I, ∑ j ∈ J, (a i j) ^ 2) * (∑ j ∈ J, ∑ l ∈ L, (b j l) ^ 2) := by
  calc
    _ ≤ ∑ i ∈ I, ∑ l ∈ L, (∑ j ∈ J, (a i j) ^ 2) * ∑ j ∈ J, (b j l) ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      exact sum_mul_sq_le_sq_mul_sq J (a i) (fun j => b j l)
    _ = _ := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm (s := L) (t := J)]

/-- Close the last two strips without a factor for boundary dimension. -/
theorem close_strips {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a : ι → κ → ℝ) (b : κ → ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, a i j * b j i) ^ 2 ≤
    (∑ i ∈ I, ∑ j ∈ J, (a i j) ^ 2) * ∑ j ∈ J, ∑ i ∈ I, (b j i) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (I ×ˢ J) (fun p => a p.1 p.2) (fun p => b p.2 p.1)
  simp only [Finset.sum_product] at h
  rw [Finset.sum_comm (s := J) (t := I)]
  exact h

/-- Three successively squared estimates give the eighth power. -/
theorem three_reflections (x a b c : ℝ) (h₁ : x ^ 2 ≤ a)
    (h₂ : a ^ 2 ≤ b) (h₃ : b ^ 2 ≤ c) : x ^ 8 ≤ c := by
  have h₄ : x ^ 4 ≤ b := by
    have h := pow_le_pow_left₀ (sq_nonneg x) h₁ 2
    nlinarith
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 4) h₄ 2
  nlinarith

/-- Intersect translations good for the path with the translations having
    small endpoint discrepancies. Inputs are counts, not independent events. -/
theorem translations (n retained cheap both : ℝ)
    (hr : n ≤ 2 * retained) (hc : 3 * n ≤ 4 * cheap)
    (hu : retained + cheap - both ≤ n) : n ≤ 4 * both := by
  linarith

/-- The pinned resistance bound times the mass of one cell controls its
    weighted quadratic form. -/
theorem weighted_cell {ι : Type} (I : Finset ι) (w h : ι → ℝ) (c e ε : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hm : ∑ i ∈ I, w i ≤ ε) (hr : ∀ i ∈ I, (h i) ^ 2 ≤ c * e) :
    (∑ i ∈ I, w i * (h i) ^ 2) ≤ ε * (c * e) := by
  calc
    _ ≤ ∑ i ∈ I, w i * (c * e) := by
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (hw i hi)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm (mul_nonneg hc he)

/-- A product of four conditional lower bounds. No independence hypothesis. -/
theorem root_loops (a u v w z : ℝ) (ha : 0 ≤ a) (hu : a ≤ u)
    (hv : a * u ≤ v) (hw : a * v ≤ w) (hz : a * w ≤ z) :
    a ^ 4 ≤ z := by
  calc
    a ^ 4 = a * (a * (a * a)) := by ring
    _ ≤ a * (a * v) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hu ha).trans hv) ha) ha
    _ ≤ z := (mul_le_mul_of_nonneg_left hw ha).trans hz

/-- Control the vacuum subtraction by adding the two log error budgets. -/
theorem vacuum_subtraction (bulk heat pressure vacuum m δ η : ℝ)
    (hm : 0 ≤ m) (hl : -δ ≤ pressure - m * bulk - heat)
    (hu : pressure - m * bulk - heat ≤ δ)
    (vl : -η ≤ vacuum - bulk) (vu : vacuum - bulk ≤ η) :
    -(δ + m * η) ≤ pressure - m * vacuum - heat ∧
    pressure - m * vacuum - heat ≤ δ + m * η := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left vu hm]
  · linarith [mul_le_mul_of_nonneg_left vl hm]

/-- Log powers are suppressed. Improving the thermal exponent beyond 3/4
    by changing the clock alone would require a better bulk estimate. -/
theorem thermal_clock (g c : ℝ) (h₁ : g - 1 ≤ c) (h₂ : -3 * g ≤ c) :
    -(3 / 4) ≤ c := by
  linarith

theorem coefficient_margin (g : ℝ) : g - 1 < -3 * g ↔ g < 1 / 4 := by
  constructor <;> intro h <;> linarith

end UnifiedTheory.Audit.WilsonLargeVolume
