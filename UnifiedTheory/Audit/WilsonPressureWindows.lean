/-
Finite summation and the sign of the large-clock slope in WILSON_PRESSURE_WINDOWS.md.
The analytic extraction, comparison of ordered levels, and limiting differential
inequality are hypotheses of the relevant steps.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonPressureWindows

/-- An upper bound on all upward steps controls total variation backwards
from a running maximum. -/
theorem record_variation (W a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j, 0 ≤ a j) (hu : ∀ j, W (j + 1) - W j ≤ a j)
    (he : W 0 ≤ W n) :
    ∑ j ∈ range n, |W (j + 1) - W j| ≤ 2 * ∑ j ∈ range n, a j := by
  have h : ∑ j ∈ range n, |W (j + 1) - W j| ≤
      ∑ j ∈ range n, (2 * a j - (W (j + 1) - W j)) := by
    apply sum_le_sum
    intro j _
    exact abs_le.mpr ⟨by linarith [ha j], by linarith [hu j]⟩
  rw [sum_sub_distrib, ← mul_sum, sum_range_sub] at h
  linarith

/-- The end terms vanish for a weight supported inside a window. -/
theorem weighted_shift (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), w i * (f (i + 1) - f i)) =
      w n * f (n + 1) - w 0 * f 0 +
      ∑ i ∈ range n, (w i - w (i + 1)) * f (i + 1) := by
  induction n with
  | zero => simp [mul_sub]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

theorem shifted_error {ι : Type*} (s : Finset ι) (u w : ι → ℝ) (d : ℝ)
    (hd : ∀ i ∈ s, |w i| ≤ d) :
    |∑ i ∈ s, w i * u i| ≤ d * ∑ i ∈ s, |u i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd i hi) (abs_nonneg _)

/-- Aggregate the log-trace secant without a pointwise upper bound on b. -/
theorem window_secant {ι : Type*} (s : Finset ι) (f w b : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hf : ∀ i ∈ s, f i ≤ b i - a) :
    (∑ i ∈ s, w i * f i) ≤ (∑ i ∈ s, b i) - a * ∑ i ∈ s, w i := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  linarith [mul_le_mul_of_nonneg_left (hf i hi) (hw i hi).1,
    mul_le_mul_of_nonneg_right (hw i hi).2 (hb i hi)]

theorem window_margin {d q : ℝ} (h : q < (15 / 16) * (1 - d)) :
    (16 / 15) * q < 1 - d := by
  linarith

/-- The signed transport inequality makes the log-coordinate ratio convex. -/
theorem ratio_curvature {h dx ddx x : ℝ}
    (hx : 0 < x) (hb : |h - x * dx| ≤ x ^ 2 * ddx) :
    0 ≤ (h - x * dx + x ^ 2 * ddx) / x :=
  div_nonneg (by linarith [neg_le_abs (h - x * dx)]) hx.le

/-- A convex function bounded above on a right half-line is nonincreasing. -/
theorem ratio_antitone {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (C : ℝ)
    (hb : ∀ z : ℝ, 0 ≤ z → f z ≤ C) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  by_contra! hbad
  let k := (f y - f x) / (y - x)
  have hk : 0 < k := div_pos (sub_pos.mpr hbad) (sub_pos.mpr h)
  obtain ⟨z, hz⟩ := exists_gt (max (max 0 y) (y + (C - f y) / k))
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_left _ _) hz)
  have hyz : y < z := lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_left _ _) hz)
  have h₁ : k ≤ (f z - f y) / (z - y) :=
    hf.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ z) h hyz
  have h₂ : (C - f y) / k < z - y := by linarith [lt_of_le_of_lt (le_max_right _ _) hz]
  linarith [(div_lt_iff₀ hk).mp h₂, (le_div_iff₀ (sub_pos.mpr hyz)).mp h₁, hb z hz0.le]

theorem curvature_antitone {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hdd : ∀ s, 0 ≤ deriv (deriv f) s)
    (C : ℝ) (hb : ∀ z : ℝ, 0 ≤ z → f z ≤ C) : Antitone f :=
  ratio_antitone (convexOn_univ_of_deriv2_nonneg hf hd hdd) C hb

/-- Apply ratio monotonicity to the three spatial directions in turn. -/
theorem slope_sign {a b c d : ℝ}
    (h₁ : b ≤ 2 * a) (h₂ : c ≤ 2 * b) (h₃ : d ≤ 2 * c)
    (hs : 2 * d = a) : 0 ≤ a := by
  linarith

end UnifiedTheory.Audit.WilsonPressureWindows
