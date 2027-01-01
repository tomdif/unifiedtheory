/-
Finite steps of WILSON_MOMENTUM_UPPER.md. No Wilson rate or continuum
existence assumption is a theorem of this module.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonMomentumUpper

/-- Both diagonal displacements are integral after at most one time tick. -/
theorem tick_cover (t x : ℤ) :
    ∃ a b e : ℤ, (e = 0 ∨ e = 1) ∧ t = a + b + e ∧ x = a - b := by
  refine ⟨(t + x) / 2, (t + x) / 2 - x, (t + x) % 2, ?_⟩
  omega

/-- Frequency domination in the two-strip Fourier argument. -/
theorem strip_margin {u v a b R d : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b + d ≤ R) :
    a * u + b * v - R * max u v ≤ -d * max u v := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left u v) ha
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right u v) hb
  have h₃ := mul_le_mul_of_nonneg_right h (hu.trans (le_max_left u v))
  linarith

/-- The maximizer in the positive-rate formula has the displayed cosine. -/
theorem maximizing_cosine {c r : ℝ} (h : c ^ 2 = r ^ 2 * (2 - c ^ 2)) :
    c ^ 2 * (1 + r ^ 2) = 2 * r ^ 2 := by
  linarith

/-- Exact difference between the spectral multiplier and its positive lower term. -/
theorem multiplier_remainder (u b z : ℝ) :
    (1 - b * u) - z * (u - b) - (1 - b) * (1 - z) =
      (1 - u) * (b + z) := by ring

theorem multiplier_bound {u b z : ℝ} (hu : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    (1 - b) * (1 - z) ≤ (1 - b * u) - z * (u - b) := by
  rw [← sub_nonneg, multiplier_remainder]
  exact mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hb hz)

/-- Two directions of the imaginary spatial displacement control both tails. -/
theorem frequency_tail {ι : Type*} (s a : Finset ι) (ha : a ⊆ s)
    (m p : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) {h k : ℝ} (hh : 0 ≤ h)
    (high : ∀ i ∈ a, k ≤ p i ∨ k ≤ -p i)
    (budget : ∑ i ∈ s, m i * (Real.exp (h * p i) + Real.exp (h * -p i)) ≤ 4) :
    (∑ i ∈ a, m i) * Real.exp (h * k) ≤ 4 := by
  rw [sum_mul]
  apply le_trans _ budget
  apply le_trans (b := ∑ i ∈ a, m i * (Real.exp (h * p i) + Real.exp (h * -p i)))
  · apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hm i (ha hi))
    rcases high i hi with hp | hp
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hh)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hh)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact sum_le_sum_of_subset_of_nonneg ha fun i hi _ =>
      mul_nonneg (hm i hi) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Remove the real-clock weighting on an energy band. -/
theorem undo_clock {ι : Type*} (s : Finset ι) (m E : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) {T v cost : ℝ} (ht : 0 ≤ T)
    (hE : ∀ i ∈ s, E i ≤ v)
    (budget : ∑ i ∈ s, m i * Real.exp (-(T * E i)) ≤ cost) :
    ∑ i ∈ s, m i ≤ cost * Real.exp (T * v) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right budget (Real.exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc, ← Real.exp_add]
  apply le_mul_of_one_le_right (hm i hi)
  apply Real.one_le_exp_iff.mpr
  linarith [mul_le_mul_of_nonneg_left (hE i hi) ht]

theorem cube_shell (r : ℝ) : 3 * 2 ^ 3 * r ^ 2 = 24 * r ^ 2 := by ring

theorem radial_sum (r : ℝ) :
    24 * (r ^ 2 / 2) = 12 * r ^ 2 := by ring

/-- Combine the small central cube and the complement at a chosen radius. -/
theorem small_momentum_set {r x C : ℝ} (hr : 0 < r)
    (h : x ≤ C * (12 * r ^ 2 + r ^ 3 / r)) :
    x ≤ 13 * C * r ^ 2 := by
  have he : r ^ 3 / r = r ^ 2 := by
    rw [div_eq_iff hr.ne']
    ring
  rw [he] at h
  linarith

theorem dyadic_cube (u a : ℝ) :
    (2 * (a * u)) ^ 3 = 8 * a ^ 3 * u ^ 3 := by ring

end UnifiedTheory.Audit.WilsonMomentumUpper
