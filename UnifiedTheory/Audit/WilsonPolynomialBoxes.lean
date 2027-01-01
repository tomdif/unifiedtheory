/-
Finite estimates in WILSON_HARMONIC_TAIL.md and WILSON_POLYNOMIAL_BOXES.md.
The analytic coordinate and probability bounds are inputs to these results.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonPolynomialBoxes

/-- The retained wall chains account for all but surface intersections
and the uncovered strips in the determinant count. -/
theorem wall_count (V N L : ℝ) :
    3 * V + 1 - N * ((3 * L + 1) * (L - 1)^3) - 8 * N * (L - 2)^2 * (L - 1)
      = 3 * (V - N * L^4) + 1 + N * (34 * L^2 - 64 * L + 33) := by
  ring

/-- The leading volume term cancels in the two-temperature comparison. -/
theorem surface_moment {ι : Type*} (s : Finset ι) (p shift ratio : ι → ℝ)
    (bulk up down : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hu : ∑ i ∈ s, p i * ratio i ≤ Real.exp (bulk + up))
    (hl : ∀ i ∈ s, Real.exp (bulk + shift i - down) ≤ ratio i) :
    (∑ i ∈ s, p i * Real.exp (shift i)) ≤ Real.exp (up + down) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (bulk - down))
  rw [mul_sum, ← Real.exp_add, show bulk - down + (up + down) = bulk + up by ring]
  refine le_trans (sum_le_sum ?_) hu
  intro i hi
  rw [mul_left_comm, ← Real.exp_add, show bulk - down + shift i = bulk + shift i - down by ring]
  exact mul_le_mul_of_nonneg_left (hl i hi) (hp i hi)

/-- Conjugation by 1, i, j, k on an imaginary quaternion cancels
the entire linear term in an affine reading. -/
theorem conjugation_average (x y z a b c : ℝ) (e : Fin 4 → ℝ) :
    ((1 + (a*x + b*y + c*z) + e 0) +
     (1 + (a*x - b*y - c*z) + e 1) +
     (1 + (-a*x + b*y - c*z) + e 2) +
     (1 + (-a*x - b*y + c*z) + e 3)) / 4 - 1 =
      (e 0 + e 1 + e 2 + e 3) / 4 := by
  ring

/-- The absolute error in the normalized four-rotation average is
bounded by the largest quadratic remainder. -/
theorem rotation_remainder (e : Fin 4 → ℝ) (δ : ℝ) (he : ∀ i, |e i| ≤ δ) :
    |(e 0 + e 1 + e 2 + e 3) / 4| ≤ δ := by
  apply abs_le.mpr
  have h0 := abs_le.mp (he 0)
  have h1 := abs_le.mp (he 1)
  have h2 := abs_le.mp (he 2)
  have h3 := abs_le.mp (he 3)
  constructor <;> linarith

/-- A quadratic likelihood error survives division by a positive
normalized comparison law, with no first-order error. -/
theorem likelihood_identity {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (hpos : ∀ i ∈ s, 0 < q i) :
    (∑ i ∈ s, p i ^ 2 / q i) = 1 + ∑ i ∈ s, (p i - q i)^2 / q i := by
  calc
    _ = ∑ i ∈ s, ((2 * p i - q i) + (p i - q i)^2 / q i) := by
      apply sum_congr rfl
      intro i hi
      apply mul_right_cancel₀ (hpos i hi).ne'
      rw [div_mul_cancel₀ _ (hpos i hi).ne', add_mul, div_mul_cancel₀ _ (hpos i hi).ne']
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hq]; ring

/-- The finite data-processing estimate for a nonnegative kernel.
The source p may have mass strictly less than one. -/
theorem kernel_second_moment {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p q : ι → ℝ) (K : ι → κ → ℝ)
    (hpos : ∀ i ∈ s, 0 < q i)
    (hk : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j)
    (hn : ∀ i ∈ s, ∑ j ∈ t, K i j = 1) :
    (∑ j ∈ t, (∑ i ∈ s, p i * K i j)^2 / (∑ i ∈ s, q i * K i j))
      ≤ ∑ i ∈ s, p i ^ 2 / q i := by
  calc
    _ ≤ ∑ j ∈ t, ∑ i ∈ s, (p i ^ 2 / q i) * K i j := by
      apply sum_le_sum
      intro j hj
      have hu : ∀ i ∈ s, 0 ≤ p i ^ 2 / q i * K i j := fun i hi =>
        mul_nonneg (div_nonneg (sq_nonneg _) (hpos i hi).le) (hk i hi j hj)
      have hv : ∀ i ∈ s, 0 ≤ q i * K i j :=
        fun i hi => mul_nonneg (hpos i hi).le (hk i hi j hj)
      apply div_le_of_le_mul₀ (sum_nonneg hv) (sum_nonneg hu)
      apply sum_sq_le_sum_mul_sum_of_sq_eq_mul s hu hv
      intro i hi
      rw [mul_pow]
      calc
        _ = (p i ^ 2 / q i * q i) * K i j ^ 2 := by rw [div_mul_cancel₀ _ (hpos i hi).ne']
        _ = _ := by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum, hn i hi, mul_one]

/-- Product comparison of independent proposals conditioned on a
possibly dependent list of regular boundary values. -/
theorem product_budget {ι : Type*} (s : Finset ι) (a e : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (he : ∀ i ∈ s, a i ≤ 1 + e i) :
    (∏ i ∈ s, a i) ≤ Real.exp (∑ i ∈ s, e i) := by
  rw [Real.exp_sum]
  apply prod_le_prod ha
  intro i hi
  exact (he i hi).trans (by linarith [Real.add_one_le_exp (e i)])

/-- Rare mass controls the second moment using the whole law's
third moment. Here p and f denote likelihoods against weights w. -/
theorem exceptional_likelihood {ι : Type*} (s : Finset ι) (w p f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ f i) :
    (∑ i ∈ s, w i * p i ^ 2)^2 ≤
      (∑ i ∈ s, w i * p i) * ∑ i ∈ s, w i * f i ^ 3 := by
  have hu : ∀ i ∈ s, 0 ≤ w i * p i := fun i hi => mul_nonneg (hw i hi) (hp i hi).1
  have hv : ∀ i ∈ s, 0 ≤ w i * p i ^ 3 :=
    fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hp i hi).1 _)
  calc
    _ ≤ (∑ i ∈ s, w i * p i) * ∑ i ∈ s, w i * p i ^ 3 :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul s hu hv fun i _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg hu)
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hp i hi).1 (hp i hi).2 3) (hw i hi)

end UnifiedTheory.Audit.WilsonPolynomialBoxes
