/-
Finite part of WILSON_AVERAGE_CUT.md. Pressure monotonicity, the two
secant inequalities and the field reconstruction are external inputs.
-/
import UnifiedTheory.Audit.WilsonCumulativePressure

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonAverageCut

/-- Pressures scaled by n^4. Each comparison uses the same short box. -/
theorem three_changes {p a b c short cost : ℝ}
    (hp : short - p = 2 * cost)
    (ha : p - a ≤ (short - p) / 2) (hb : a - b ≤ (short - a) / 2)
    (hc : b - c ≤ (short - b) / 2) :
    p - c ≤ 19 / 4 * cost := by
  linarith

/-- Substitute the spatial and temporal estimates into the cumulative step.
The cost here has already been divided by m. -/
theorem absorb_time {R next Y θ factor δ spatial cost u v : ℝ}
    (h : next + 2 * factor * θ ≤ factor * R + 16 * δ)
    (hs : spatial ≤ 19 / 4 * cost)
    (ht : 16 * (δ - spatial) ≤ (2 * u - v) * Y)
    (hy : Y ≤ next) (hu : 0 ≤ 2 * u - v) :
    (1 - 2 * u + v) * next + 2 * factor * θ ≤ factor * R + 76 * cost := by
  linarith only [h, hs, ht, mul_le_mul_of_nonneg_left hy hu]

/-- Lower bound on the interior coefficient in the weighted sum. -/
theorem interior_weight {j factor : ℝ} (hj : 2 ≤ j)
    (hl : factor ≤ (1 - 1 / j) ^ 3) :
    (j - 1) * (1 / (j + 1) - 1 / j ^ 2) ≤
      (j - 1) * (1 - 2 / j + 1 / (j + 1)) - j * factor := by
  have hp : 0 < j := by linarith
  have he : (j - 1) * (1 / (j + 1) - 1 / j ^ 2) =
      (j - 1) * (1 - 2 / j + 1 / (j + 1)) - j * (1 - 1 / j) ^ 3 := by
    field_simp
    ring
  rw [he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl hp.le) _

/-- On the last half with N at least 16 the weight exceeds one half. -/
theorem weight_half {j : ℝ} (hj : 8 ≤ j) :
    1 / 2 ≤ (j - 1) * (1 / (j + 1) - 1 / j ^ 2) := by
  have hp : 0 < j := by linarith
  have h₁ : 7 / 9 ≤ (j - 1) / (j + 1) :=
    (le_div_iff₀ (by positivity : 0 < j + 1)).mpr (by linarith)
  have h₂ : (j - 1) / j ^ 2 ≤ 1 / 8 :=
    (div_le_iff₀ (by positivity : 0 < j ^ 2)).mpr (by
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hj)])
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  linarith

/-- X is the carried term and Z the nonnegative loss at this index. -/
theorem telescope (X Z cost : ℕ → ℝ) (n : ℕ) (hz : X 0 = 0)
    (step : ∀ i < n, X (i + 1) + Z i ≤ X i + 76 * cost i) :
    X n + ∑ i ∈ range n, Z i ≤ 76 * ∑ i ∈ range n, cost i := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ, sum_range_succ]
    linarith only [h, step n (Nat.lt_succ_self n)]

/-- Last-segment selection from (7), with the same constant as (8).
Index i in range n corresponds to j=i+1. -/
theorem selection (X Z cost Y θ : ℕ → ℝ) {n : ℕ} (s : Finset ℕ)
    (hs : s ⊆ range n) (hne : s.Nonempty) (hsize : (n : ℝ) ≤ 2 * s.card)
    (hz : X 0 = 0) (hx : 0 ≤ X n) (hl : ∀ i < n, 0 ≤ Z i)
    (step : ∀ i < n, X (i + 1) + Z i ≤ X i + 76 * cost i)
    (hseg : ∀ i ∈ s, Y i + (n : ℝ) * θ i ≤ 2 * Z i)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∑ i ∈ range n, cost i ≤ C * n) :
    ∃ i ∈ s, Y i + (n : ℝ) * θ i ≤ 304 * C := by
  have h := telescope X Z cost n hz step
  have hsub : ∑ i ∈ s, Z i ≤ ∑ i ∈ range n, Z i :=
    sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hl i (mem_range.mp hi))
  by_contra! bad
  have hgt : (∑ _i ∈ s, 152 * C) < ∑ i ∈ s, Z i :=
    sum_lt_sum_of_nonempty hne (fun i hi => by linarith only [bad i hi, hseg i hi])
  rw [sum_const, nsmul_eq_mul] at hgt
  linarith only [h, hx, hb, hsub, hgt, mul_le_mul_of_nonneg_left hsize hc]

end UnifiedTheory.Audit.WilsonAverageCut
