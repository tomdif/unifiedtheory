/-
Selected implications of WILSON_LOCAL_PRESSURE.md. These finite statements
do not formalize the thermodynamic limit or assume a Wilson decay rate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonLocalPressure

/-- The filter applied to both sides of the spectral pairing. -/
theorem stencil (z : ℝ) :
    ((1 - 4 * z + 6 * z ^ 2 - 4 * z ^ 3 + z ^ 4) / 16) ^ 2 = ((1 - z) / 2) ^ 8 := by
  ring

theorem reflected_band {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (a : Finset ι) (hsub : a ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hk : ∀ i ∈ s, 0 ≤ k i) {c : ℝ} (h : ∀ i ∈ a, c ≤ k i) :
    c * ∑ i ∈ a, w i ≤ ∑ i ∈ s, k i * w i := by
  rw [mul_sum]
  apply le_trans (b := ∑ i ∈ a, k i * w i)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hw i (hsub hi))
  · exact sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (hk i hi) (hw i hi)

/-- Four-dimensional averaging leaves a summable exponent on the spatial layer. -/
theorem spatial_exponent : (3 : ℝ) < 4 * (31 / 32 : ℝ)^4 := by norm_num

theorem shell_count (j : ℕ) (hj : 0 < j) :
    (2 * j + 1) ^ 3 = (2 * j - 1) ^ 3 + (24 * j ^ 2 + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [Nat.succ_eq_add_one, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  ring

/-- Sum of connected weights of sizes two through n+1 after extracting volume. -/
theorem connected_tail {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ range n, x ^ (i + 2) ≤ 2 * x ^ 2 := by
  induction n with
  | zero => simpa using (show (0 : ℝ) ≤ 2 * x ^ 2 by positivity)
  | succ n ih =>
    rw [sum_range_succ', show (0:ℕ) + 2 = 2 from rfl]
    simp_rw [show ∀ i : ℕ, i+1+2 = (i+2)+1 from fun i => rfl, pow_succ x (_+2)]
    rw [← sum_mul]
    have h1 := mul_le_mul_of_nonneg_right ih hx
    have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg x)
    nlinarith

/-- Choosing the entropy tilt after the error terms have vanished. -/
theorem variational_tilt {x C T a H : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (ha : 0 < a) (hat : a ≤ T) (hac : C * a ≤ 1 / 2)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ T → t * x ≤ H + C * t ^ 2) :
    a * x ^ 2 ≤ 2 * H := by
  have h1 := h (a * x) (mul_nonneg ha.le hx)
    ((mul_le_of_le_one_right ha.le hx1).trans hat)
  have h2 := mul_le_mul_of_nonneg_right hac (mul_nonneg ha.le (sq_nonneg x))
  nlinarith

/-- The thermal clock in the two-strip bound and one observation per eight cells. -/
theorem pressure_scale (A q p : ℝ) :
    (8 * (A * q) ^ 3) * (2 * (2 * q * p)) = 32 * A ^ 3 * q ^ 4 * p := by ring

theorem dyadic_integral (q p : ℝ) :
    ((2 * q) ^ 4 - q ^ 4) / 4 * p = (15 / 4) * q ^ 4 * p := by ring

theorem square_sum {ι : Type*} (s : Finset ι) (b q p cost : ι → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i ∈ s, b i ^ 2 ≤ C * q i ^ 4 * p i)
    (h : ∀ i ∈ s, (15 / 4) * q i ^ 4 * p i ≤ cost i) :
    ∑ i ∈ s, b i ^ 2 ≤ 4 * C / 15 * ∑ i ∈ s, cost i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h' := mul_le_mul_of_nonneg_left (h i hi) hc
  linarith [hb i hi]

/-- The spatial-column version needs just three independent offsets. -/
theorem column_exponent : (3 : ℝ) < 4 * (31 / 32 : ℝ) ^ 3 := by norm_num

/-- Under time reflection at l, advancing the second mark retreats its image. -/
theorem reflected_clock (l q a : ℤ) :
    (2 * l - (q + a)) - (-a) = 2 * l - q := by ring

theorem joint_clock (q a : ℤ) :
    q + a - (-a) = q + 2 * a := by ring

/-- Algebraic step of the shifted product rule for finite differences. -/
theorem split_difference (f g f' g' : ℝ) :
    f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring

/-- The discrepancy from truncating the spatial hierarchy remains additive. -/
theorem tilted_remainder {x C T a H b : ℝ}
    (hb : 0 ≤ b) (hx : b ≤ x) (hx1 : x ≤ 1)
    (ha : 0 < a) (hat : a ≤ T) (hac : C * a ≤ 1 / 2)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ T → t * x ≤ H + C * t ^ 2 + t * b) :
    a * (x - b) ^ 2 ≤ 2 * H := by
  apply variational_tilt (sub_nonneg.mpr hx) (by linarith : x - b ≤ 1) ha hat hac
  intro t ht ht'
  linarith [h t ht ht']

end UnifiedTheory.Audit.WilsonLocalPressure
