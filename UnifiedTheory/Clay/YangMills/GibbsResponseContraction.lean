/- Strict loss of variance when an observable supported in the integrated
block is replaced by its actual normalized conditional response. The constant
comes from within-fiber action oscillation, and pays that oscillation once.
The exterior can be arbitrarily correlated. No spatial iteration is assumed. -/
import UnifiedTheory.Clay.YangMills.GibbsMarginalTower
import UnifiedTheory.Clay.YangMills.CompactWeightedCenter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.GibbsResponseContraction
noncomputable section
open MeasureTheory ProbabilityTheory GibbsMarginalTower

variable {B X : Type*}
  [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  (μB : Measure B) (μX : Measure X) [IsProbabilityMeasure μB] [IsProbabilityMeasure μX]

/-- The exact variance removed by this conditional integration. -/
def removedSquare (A F : B × X → ℝ) : ℝ :=
  ∫ p, (F p - response μX A F p.1) ^ 2
    ∂CompactGibbsContinuity.law (μB.prod μX) A

/-- Total variance under the full law and its actual marginal. -/
theorem total_variance (A F : B × X → ℝ) (hA : Continuous A) (hF : Continuous F) :
    variance F (CompactGibbsContinuity.law (μB.prod μX) A) =
      removedSquare μB μX A F + variance (response μX A F) (marginal μB μX A) := by
  letI := CompactGibbsContinuity.law_probability (μB.prod μX) A hA
  letI := marginal_probability μB μX A hA
  have hR := response_continuous μX A F hA hF
  rw [variance_eq_integral hF.measurable.aemeasurable,
    variance_eq_integral hR.measurable.aemeasurable,
    response_expectation μB μX A F hA hF]
  exact centered_square_identity μB μX A F hA hF _

omit [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
  [BorelSpace B] [SecondCountableTopology X] in
/-- A common reference center is available because f uses only the block
being integrated. A general observable depending on the exterior does not
satisfy this conclusion. -/
theorem fiber_center_comparison (A : B × X → ℝ) (hA : Continuous A)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ)
    (hosc : ∀ b x y, |A (b, x) - A (b, y)| ≤ C) (b : B) :
    response μX A (fun p => (f p.2 - ∫ x, f x ∂μX) ^ 2) b ≤
      Real.exp C * response μX A
        (fun p => (f p.2 - response μX A (fun q => f q.2) p.1) ^ 2) b := by
  have hw : Continuous (fun x => Real.exp (-A (b, x))) :=
    Real.continuous_exp.comp (hA.comp (continuous_const.prodMk continuous_id)).neg
  have hc := CompactWeightedCenter.center_comparison μX
    (fun x => Real.exp (-A (b, x))) f hw hf (fun x => (Real.exp_pos _).le)
    (Real.exp C) (Real.exp_pos C).le (fun x y => by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := (abs_le.mp (hosc b x y)).1
      linarith)
    (response μX A (fun q => f q.2) b)
  have h := div_le_div_of_nonneg_right hc (fiberMass_positive μX A hA b).le
  simpa only [response, mul_div_assoc] using h

/-- Within-fiber oscillation gives a genuine variance loss, with no factor
depending on the number of exterior coordinates or previous eliminations. -/
theorem variance_le_removed (A : B × X → ℝ) (hA : Continuous A)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ)
    (hosc : ∀ b x y, |A (b, x) - A (b, y)| ≤ C) :
    variance (fun p : B × X => f p.2) (CompactGibbsContinuity.law (μB.prod μX) A) ≤
      Real.exp C * removedSquare μB μX A (fun p => f p.2) := by
  letI := CompactGibbsContinuity.law_probability (μB.prod μX) A hA
  letI := marginal_probability μB μX A hA
  have hF : Continuous (fun p : B × X => f p.2) := hf.comp continuous_snd
  have hR := response_continuous μX A _ hA hF
  have hQ : Continuous (fun p : B × X =>
      (f p.2 - response μX A (fun q => f q.2) p.1) ^ 2) :=
    (hF.sub (hR.comp continuous_fst)).pow 2
  have hL : Continuous (fun p : B × X => (f p.2 - ∫ x, f x ∂μX) ^ 2) :=
    (hF.sub continuous_const).pow 2
  have hI := (response_continuous μX A _ hA hL).integrable_of_hasCompactSupport
      (μ := marginal μB μX A) (HasCompactSupport.of_compactSpace _)
  have hJ := (response_continuous μX A _ hA hQ).integrable_of_hasCompactSupport
    (μ := marginal μB μX A) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hI (hJ.const_mul (Real.exp C))
    (fiber_center_comparison μX A hA f hf C hosc)
  rw [integral_const_mul, response_expectation μB μX A _ hA hL,
    response_expectation μB μX A _ hA hQ] at h
  exact (CompactCrossVariance.variance_le_square _ _ hF (∫ x, f x ∂μX)).trans h

/-- The retained response contracts variance by 1-exp(-C), for the actual
normalized conditional law. This is a one-block statement, not a gap. -/
theorem retained_variance_contraction (A : B × X → ℝ) (hA : Continuous A)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ)
    (hosc : ∀ b x y, |A (b, x) - A (b, y)| ≤ C) :
    variance (response μX A (fun p => f p.2)) (marginal μB μX A) ≤
      (1 - Real.exp (-C)) *
        variance (fun p : B × X => f p.2) (CompactGibbsContinuity.law (μB.prod μX) A) := by
  have hv := variance_le_removed μB μX A hA f hf C hosc
  have he := total_variance μB μX A (fun p => f p.2) hA (hf.comp continuous_snd)
  have hl := mul_le_mul_of_nonneg_left hv (Real.exp_pos (-C)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hl
  nlinarith

theorem contraction_factor_range (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ 1 - Real.exp (-C) ∧ 1 - Real.exp (-C) < 1 := by
  constructor
  · have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hC)
    linarith
  · linarith [Real.exp_pos (-C)]

end
end UnifiedTheory.Clay.YangMills.GibbsResponseContraction
