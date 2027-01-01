/-
  Conditional obstruction for the two-loop gauge equations actually used in
  `unification_running_test.py`: SM gauge coefficients, with only the top
  Yukawa retained in the two-loop gauge term. Time is log(mu/M_Z), increasing
  toward the ultraviolet. The Yukawa square q is an externally supplied curve.

  On the explicit region alpha1 <= 1/20, alpha2 <= 1/25, alpha3 <= 1/8,
  0 <= q <= 4, the one-loop invariant drifts at speed at most 16. Starting in
  BroadEWBox, it remains <= -155 for 0 <= t <= 40, so the three couplings
  cannot become equal. This is a theorem about supplied differentiable flows.
  It does not construct a flow, prove invariance of the region, bound omitted
  corrections, or exclude unification beyond the stated time interval.
-/
import UnifiedTheory.LayerA.GaugeUnificationObstruction
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.TwoLoopGaugeUnificationObstruction

open UnifiedTheory.LayerA.GaugeUnificationObstruction

noncomputable def rhs₁ (α₁ α₂ α₃ q : ℝ) : ℝ :=
  -(41 / 10) / (2 * Real.pi) -
    ((199 / 50) * α₁ + (27 / 10) * α₂ + (44 / 5) * α₃) / (8 * Real.pi ^ 2) +
    (17 / 10) * q / (32 * Real.pi ^ 3)

noncomputable def rhs₂ (α₁ α₂ α₃ q : ℝ) : ℝ :=
  (19 / 6) / (2 * Real.pi) -
    ((9 / 10) * α₁ + (35 / 6) * α₂ + 12 * α₃) / (8 * Real.pi ^ 2) +
    (3 / 2) * q / (32 * Real.pi ^ 3)

noncomputable def rhs₃ (α₁ α₂ α₃ q : ℝ) : ℝ :=
  7 / (2 * Real.pi) -
    ((11 / 10) * α₁ + (9 / 2) * α₂ - 26 * α₃) / (8 * Real.pi ^ 2) +
    2 * q / (32 * Real.pi ^ 3)

noncomputable def rate (α₁ α₂ α₃ q : ℝ) : ℝ :=
  (-(1989 / 5) * α₁ + 651 * α₂ + 8652 * α₃) / (8 * Real.pi ^ 2) +
    132 * q / (32 * Real.pi ^ 3)

/-- The one-loop terms cancel; these are the exact two-loop coefficients of the invariant. -/
theorem rhs_invariant (α₁ α₂ α₃ q : ℝ) :
    invariant (rhs₁ α₁ α₂ α₃ q) (rhs₂ α₁ α₂ α₃ q) (rhs₃ α₁ α₂ α₃ q) =
      rate α₁ α₂ α₃ q := by
  unfold invariant rhs₁ rhs₂ rhs₃ rate
  ring

def CouplingBounds (α₁ α₂ α₃ q : ℝ) : Prop :=
  0 ≤ α₁ ∧ α₁ ≤ 1 / 20 ∧ 0 ≤ α₂ ∧ α₂ ≤ 1 / 25 ∧
    0 ≤ α₃ ∧ α₃ ≤ 1 / 8 ∧ 0 ≤ q ∧ q ≤ 4

/-- A conservative exact rate bound, using only pi > 3 and the displayed region. -/
theorem abs_rate_le {α₁ α₂ α₃ q : ℝ} (h : CouplingBounds α₁ α₂ α₃ q) :
    |rate α₁ α₂ α₃ q| ≤ 16 := by
  rcases h with ⟨h₁l, h₁u, h₂l, h₂u, h₃l, h₃u, hql, hqu⟩
  have hp : 0 < Real.pi := Real.pi_pos
  have hp3 : 3 < Real.pi := Real.pi_gt_three
  have hc : 9 * Real.pi ≤ Real.pi ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi ^ 2 - 9 by nlinarith) hp.le]
  have hnlo : -(1989 / 100 : ℝ) ≤ -(1989 / 5) * α₁ + 651 * α₂ + 8652 * α₃ := by
    linarith
  have hnhi : -(1989 / 5) * α₁ + 651 * α₂ + 8652 * α₃ ≤ (55377 / 50 : ℝ) := by
    linarith
  have hmlo := mul_le_mul_of_nonneg_left hnlo hp.le
  have hmhi := mul_le_mul_of_nonneg_left hnhi hp.le
  have heq : rate α₁ α₂ α₃ q =
      (4 * Real.pi * (-(1989 / 5) * α₁ + 651 * α₂ + 8652 * α₃) + 132 * q) /
        (32 * Real.pi ^ 3) := by
    unfold rate
    field_simp
    ring
  have hd : 0 < 32 * Real.pi ^ 3 := by positivity
  rw [heq, abs_le]
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith
  · rw [div_le_iff₀ hd]
    nlinarith

/-- The exact truncated two-loop equations and an explicitly assumed bound on
the whole trajectory. The reciprocal arguments identify alpha_i with 1/a_i. -/
structure Flow (a₁ a₂ a₃ q : ℝ → ℝ) (T : ℝ) : Prop where
  deriv₁ : ∀ t ∈ Set.Icc 0 T,
    HasDerivAt a₁ (rhs₁ (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)) t
  deriv₂ : ∀ t ∈ Set.Icc 0 T,
    HasDerivAt a₂ (rhs₂ (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)) t
  deriv₃ : ∀ t ∈ Set.Icc 0 T,
    HasDerivAt a₃ (rhs₃ (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)) t
  positive : ∀ t ∈ Set.Icc 0 T, 0 < a₁ t ∧ 0 < a₂ t ∧ 0 < a₃ t
  bounds : ∀ t ∈ Set.Icc 0 T, CouplingBounds (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)

theorem Flow.hasDerivAt_invariant {a₁ a₂ a₃ q : ℝ → ℝ} {T t : ℝ}
    (F : Flow a₁ a₂ a₃ q T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s => invariant (a₁ s) (a₂ s) (a₃ s))
      (rate (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)) t := by
  rw [← rhs_invariant]
  exact (((F.deriv₁ t ht).const_mul 115).sub
    ((F.deriv₂ t ht).const_mul 333)).add ((F.deriv₃ t ht).const_mul 218)

/-- Uniform control in logarithmic scale, rather than a numerical scan. -/
theorem Flow.invariant_drift {a₁ a₂ a₃ q : ℝ → ℝ} {T : ℝ}
    (F : Flow a₁ a₂ a₃ q T) (hT : 0 ≤ T) :
    |invariant (a₁ T) (a₂ T) (a₃ T) - invariant (a₁ 0) (a₂ 0) (a₃ 0)| ≤ 16 * T := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (F.hasDerivAt_invariant ht).hasDerivWithinAt)
    (fun t ht => show ‖rate (1 / a₁ t) (1 / a₂ t) (1 / a₃ t) (q t)‖ ≤ 16 from
      by simpa only [Real.norm_eq_abs] using abs_rate_le (F.bounds t ht))
    (convex_Icc (0 : ℝ) T) (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩)
    (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] using h

/-- The mismatch remains separated from zero throughout the stated logarithmic range. -/
theorem Flow.invariant_endpoint_le {a₁ a₂ a₃ q : ℝ → ℝ} {T : ℝ}
    (F : Flow a₁ a₂ a₃ q T) (hT : 0 ≤ T) (hT40 : T ≤ 40)
    (hinitial : BroadEWBox (a₁ 0) (a₂ 0) (a₃ 0)) :
    invariant (a₁ T) (a₂ T) (a₃ T) ≤ -155 := by
  have hrate := (abs_le.mp (F.invariant_drift hT)).2
  have hinitialBound := (invariant_bounds hinitial).2
  linarith

/-- Equal gauge couplings cannot occur for these bounded two-loop trajectories
at any supplied endpoint with log(mu/M_Z) <= 40. -/
theorem Flow.no_unification {a₁ a₂ a₃ q : ℝ → ℝ} {T : ℝ}
    (F : Flow a₁ a₂ a₃ q T) (hT : 0 ≤ T) (hT40 : T ≤ 40)
    (hinitial : BroadEWBox (a₁ 0) (a₂ 0) (a₃ 0)) :
    ¬ (a₁ T = a₂ T ∧ a₂ T = a₃ T) := by
  rintro ⟨h₁₂, h₂₃⟩
  have hb := F.invariant_endpoint_le hT hT40 hinitial
  rw [h₁₂, h₂₃] at hb
  have hz : invariant (a₃ T) (a₃ T) (a₃ T) = 0 := by unfold invariant; ring
  rw [hz] at hb
  norm_num at hb

end UnifiedTheory.LayerA.TwoLoopGaugeUnificationObstruction
