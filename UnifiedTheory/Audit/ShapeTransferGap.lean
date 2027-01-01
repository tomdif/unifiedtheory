/-
Algebra behind SHAPE_TRANSFER_GAP.md. The integral identities, spectral
decomposition and integer calculations are separate from these lemmas.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.ShapeTransferGap

/-- The absolute coefficient of a centered arc at any nonzero frequency
is bounded by its first coefficient, after multiplying by the frequency. -/
theorem arc_bound (x : ℝ) (n : ℕ) :
    |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Monotonicity and positivity of the denominator for the reverse moment step. -/
theorem reverse_ratio (k a u v : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hu : u ≤ v) (hv : v ≤ 1) :
    0 < 2 * k + 3 + a - (k + 3) * v ∧
    k / (2 * k + 3 + a - (k + 3) * u) ≤ k / (2 * k + 3 + a - (k + 3) * v) := by
  have hp : 0 < k + 3 := by linarith
  have h : 0 < 2 * k + 3 + a - (k + 3) * v := by
    linarith [mul_le_mul_of_nonneg_left hv hp.le]
  exact ⟨h, div_le_div_of_nonneg_left hk.le h
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hp.le) _)⟩

/-- The bound c_j² ≤ 2j + 1 passes to the next coefficient. -/
theorem coefficient_step (j c : ℝ) (hj : 0 ≤ j) (hc : c ^ 2 ≤ 2 * j + 1) :
    (c * (2 * j + 3)) ^ 2 ≤ (2 * j + 3) * (2 * j + 2) ^ 2 := by
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (2 * j + 3))]

/-- Pair componentwise test-vector bounds with a nonnegative left eigenvector.
The positive pairing is explicit to permit an arbitrary finite index type. -/
theorem positive_test {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (x w : ι → ℝ) (lo hi e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i * x i)
    (he : ∀ j, ∑ i, w i * A i j = e * w j)
    (hx : ∀ i, lo * x i ≤ ∑ j, A i j * x j)
    (hy : ∀ i, ∑ j, A i j * x j ≤ hi * x i) :
    lo ≤ e ∧ e ≤ hi := by
  have pair : ∑ i, w i * ∑ j, A i j * x j = e * ∑ i, w i * x i := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, he]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← pair, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [mul_left_comm lo]
      exact mul_le_mul_of_nonneg_left (hx i) (hw i))
  · apply le_of_mul_le_mul_right _ hp
    rw [← pair, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [mul_left_comm hi]
      exact mul_le_mul_of_nonneg_left (hy i) (hw i))

/-- A denominator with a larger two-hop growth factor forces b₁ to decrease. -/
theorem ratio_step (u v p q a b : ℝ)
    (hu : 0 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (hv : v ≤ a * u) (h : b * p ≤ q) (hab : a ≤ b) :
    v / q ≤ u / p := by
  rw [div_le_div_iff₀ hq hp]
  calc
    _ ≤ a * u * p := mul_le_mul_of_nonneg_right hv hp.le
    _ = u * (a * p) := by ring
    _ ≤ u * q := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hab hp.le).trans h) hu

end UnifiedTheory.Audit.ShapeTransferGap
