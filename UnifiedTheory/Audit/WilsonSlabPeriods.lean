/-
Finite inequalities for WILSON_SLAB_PERIODS.md.
The transfer expansion and the infinite sums are analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonSlabPeriods

/-- The diagonal of the nonnegative double sum controls twice the collision term. -/
theorem diagonal_half {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1)
    (hc : ∑ i ∈ s, p i * x i = 0) :
    2 * (∑ i ∈ s, p i ^ 2 * x i ^ 2) ≤ ∑ i ∈ s, p i * x i ^ 2 := by
  let V := ∑ j ∈ s, p j * x j ^ 2
  have hrow (i : ι) (hi : i ∈ s) :
      4 * (p i ^ 2 * x i ^ 2) ≤ p i * x i ^ 2 + p i * V := by
    have hd : p i * p i * (x i + x i) ^ 2 ≤
        ∑ j ∈ s, p i * p j * (x i + x j) ^ 2 :=
      single_le_sum (f := fun j => p i * p j * (x i + x j) ^ 2)
        (fun j hj => mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (sq_nonneg _)) hi
    have he : (∑ j ∈ s, p i * p j * (x i + x j) ^ 2) =
        (p i * x i ^ 2) * (∑ j ∈ s, p j) +
        (2 * p i * x i) * (∑ j ∈ s, p j * x j) + p i * V := by
      unfold V
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [he, hn, hc] at hd
    linarith
  have h := sum_le_sum hrow
  rw [← mul_sum, sum_add_distrib, ← sum_mul, hn] at h
  unfold V at h
  linarith

/-- A shorter spectator with a majority atom. Here b is its top
probability, p the long-period top probability, and u the fraction
of the centered diagonal norm in that entry. -/
theorem spectator_half {b p u : ℝ} (hb : 1 / 2 ≤ b)
    (hp : b ≤ p) (hu : u ≤ 1 - p) :
    b * u + (1 - b) * (1 - u) ≤ 1 / 2 := by
  linarith [mul_le_mul_of_nonneg_left (show u ≤ 1 / 2 by linarith)
    (show 0 ≤ 2 * b - 1 by linarith)]

/-- In a distinct pair, the column's complement includes the row. -/
theorem pair_price {p q t : ℝ} (ht : 0 ≤ t) (hpair : p + q ≤ 1)
    (h : t * p ≤ q) : t / (1 + t) ≤ 1 - p := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + t)]
  linarith

/-- Changing the mean on the doubled ring has a measurable cost. -/
theorem mean_shift {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (u v : ℝ)
    (hc : ∑ i ∈ s, p i ^ 2 * (x i - v) = 0) :
    (∑ i ∈ s, p i ^ 2 * (x i - u) ^ 2) =
      (∑ i ∈ s, p i ^ 2 * (x i - v) ^ 2) + (∑ i ∈ s, p i ^ 2) * (v - u) ^ 2 := by
  have h : (∑ i ∈ s, p i ^ 2 * (x i - u) ^ 2) =
      (∑ i ∈ s, p i ^ 2 * (x i - v) ^ 2) +
      2 * (v - u) * (∑ i ∈ s, p i ^ 2 * (x i - v)) +
      (∑ i ∈ s, p i ^ 2) * (v - u) ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, hc]
  ring

/-- The total decrement bounds a band including zero and negative differences. -/
theorem band_price {a diag off tail long twice price : ℝ}
    (ha : a ≤ 1 / 2) (hd : 0 ≤ diag) (ho : a * off ≤ price)
    (ht : 0 ≤ tail) (he : diag / 2 + price + tail ≤ long - twice) :
    a * (diag + off) ≤ long - twice := by
  linarith [mul_le_mul_of_nonneg_right ha hd]

/-- A centered unit vector can have only a limited component on the low block mean. -/
theorem centered_block {u M N r : ℝ} (hr : r ≤ 1)
    (hu : M * u ≤ N * (1 - u)) :
    (M + N) * (u + r * (1 - u)) ≤ r * M + N := by
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr)]

/-- Apply the projection bound after taking a scalar product with the residual. -/
theorem block_tail {m M N r w v : ℝ} (hm : 0 < m) (hz : 0 ≤ M + N)
    (hv : 0 ≤ v) (hc : m ^ 2 ≤ w * v)
    (hw : (M + N) * w ≤ (r * M + N) * m) :
    (M + N) * m ≤ (r * M + N) * v := by
  apply le_of_mul_le_mul_right _ hm
  linarith [mul_le_mul_of_nonneg_left hc hz, mul_le_mul_of_nonneg_right hw hv]

end UnifiedTheory.Audit.WilsonSlabPeriods
