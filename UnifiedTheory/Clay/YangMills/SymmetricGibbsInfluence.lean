/-
Sharper bounded-test influence for compact Gibbs laws whose actions are
antisymmetric about a constant under a measure-preserving involution.

If `A(σx) = c - A x`, `B(σx) = c - B x`, and both actions lie in `[0,R]`,
then every interpolating Gibbs law has density, symmetrized under `σ`, within
the factor `cosh(R/2)` of the base measure on the even function `(A-B)^2`.
Hence the change of a bounded test expectation is controlled by the base
`L²` norm of the action difference rather than by its full oscillation.
No mixing, gap, or continuum estimate is assumed or concluded.
-/
import UnifiedTheory.Clay.YangMills.CompactGibbsOscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.SymmetricGibbsInfluence
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem integrable_of_continuous (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Covariance with a test of oscillation `d` is at most `d/2` times the L2 norm of the source. -/
theorem covariance_le_half_osc_sqrt (ν : Measure X) [IsProbabilityMeasure ν]
    (F G : X → ℝ) (hF : Continuous F) (hG : Continuous G)
    (g d : ℝ) (hd : 0 ≤ d) (hGb : ∀ x, G x ∈ Set.Icc g (g + d)) :
    |(∫ x, G x * F x ∂ν) - (∫ x, G x ∂ν) * (∫ x, F x ∂ν)| ≤
      d / 2 * Real.sqrt (∫ x, F x ^ 2 ∂ν) := by
  obtain ⟨a, b, hab, hFb⟩ : ∃ a b : ℝ, a ≤ b ∧ ∀ x, F x ∈ Set.Icc a b := by
    let F' : C(X, ℝ) := ⟨F, hF⟩
    refine ⟨-‖F'‖, ‖F'‖, by linarith [norm_nonneg F'], fun x => ?_⟩
    have h : |F x| ≤ ‖F'‖ := by
      have h' := F'.norm_coe_le_norm x
      rwa [Real.norm_eq_abs] at h'
    exact ⟨by linarith [neg_abs_le (F x)], by linarith [le_abs_self (F x)]⟩
  let FC : C(X, ℝ) := ⟨fun x => F x - ∫ y, F y ∂ν, hF.sub continuous_const⟩
  let GC : C(X, ℝ) := ⟨fun x => G x - ∫ y, G y ∂ν, hG.sub continuous_const⟩
  let u := ContinuousMap.toLp 2 ν ℝ GC
  let v := ContinuousMap.toLp 2 ν ℝ FC
  have hinner : ⟪u, v⟫ = ProbabilityTheory.covariance G F ν := by
    rw [ContinuousMap.inner_toLp]
    unfold ProbabilityTheory.covariance
    apply integral_congr_ae
    filter_upwards with x
    simp only [FC, GC, ContinuousMap.coe_mk, starRingEnd_apply, star_trivial]
    ring
  have hGu : ‖u‖ ^ 2 = ProbabilityTheory.variance G ν := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp,
      ProbabilityTheory.variance_eq_integral hG.measurable.aemeasurable]
    apply integral_congr_ae
    filter_upwards with x
    simp only [GC, ContinuousMap.coe_mk, starRingEnd_apply, star_trivial]
    ring
  have hFv : ‖v‖ ^ 2 = ProbabilityTheory.variance F ν := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp,
      ProbabilityTheory.variance_eq_integral hF.measurable.aemeasurable]
    apply integral_congr_ae
    filter_upwards with x
    simp only [FC, ContinuousMap.coe_mk, starRingEnd_apply, star_trivial]
    ring
  have hu : ‖u‖ ≤ d / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [hGu]
    have h := ProbabilityTheory.variance_le_sq_of_bounded (μ := ν)
      (Filter.Eventually.of_forall hGb) hG.measurable.aemeasurable
    calc _ ≤ ((g + d - g) / 2) ^ 2 := h
      _ = _ := by ring
  have hmemF : MemLp F 2 ν := memLp_of_bounded (Filter.Eventually.of_forall hFb)
    hF.aestronglyMeasurable 2
  have hmemG : MemLp G 2 ν := memLp_of_bounded (Filter.Eventually.of_forall hGb)
    hG.aestronglyMeasurable 2
  have hv : ‖v‖ ≤ Real.sqrt (∫ x, F x ^ 2 ∂ν) := by
    rw [← Real.sqrt_sq (norm_nonneg v), hFv]
    apply Real.sqrt_le_sqrt
    have h := ProbabilityTheory.variance_le_expectation_sq (X := F) (μ := ν)
      hF.aestronglyMeasurable
    simpa [Pi.pow_apply] using h
  have hc := ProbabilityTheory.covariance_eq_sub hmemG hmemF
  simp only [Pi.mul_apply] at hc
  rw [← hc, ← hinner]
  calc
    |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ d / 2 * Real.sqrt (∫ x, F x ^ 2 ∂ν) :=
      mul_le_mul hu hv (norm_nonneg _) (by linarith)

/-- The symmetrized Boltzmann factor of an antisymmetric action lies within `cosh(R/2)`. -/
theorem symmetrized_weight_bounds (c R w : ℝ) (hw : w ∈ Set.Icc 0 R)
    (hw' : c - w ∈ Set.Icc 0 R) :
    Real.exp (-(c / 2)) ≤ (Real.exp (-w) + Real.exp (-(c - w))) / 2 ∧
      (Real.exp (-w) + Real.exp (-(c - w))) / 2 ≤
        Real.cosh (R / 2) * Real.exp (-(c / 2)) := by
  have hsplit : (Real.exp (-w) + Real.exp (-(c - w))) / 2 =
      Real.cosh (w - c / 2) * Real.exp (-(c / 2)) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-w) = Real.exp (-(w - c / 2)) * Real.exp (-(c / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(c - w)) = Real.exp (w - c / 2) * Real.exp (-(c / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, h2]
    ring
  rw [hsplit]
  have hpos := Real.exp_pos (-(c / 2))
  constructor
  · calc Real.exp (-(c / 2)) = 1 * Real.exp (-(c / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_cosh _) hpos.le
  · apply mul_le_mul_of_nonneg_right _ hpos.le
    rw [Real.cosh_le_cosh]
    obtain ⟨h0, h1⟩ := hw
    obtain ⟨h2, h3⟩ := hw'
    rw [abs_le, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R / 2)]
    constructor <;> linarith

variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Second moment of an odd source under any interpolating antisymmetric Gibbs law. -/
theorem source_second_moment_le (A F : X → ℝ) (hA : Continuous A) (hF : Continuous F)
    (σ : X → X) (hσ : ∀ f : X → ℝ, ∫ x, f (σ x) ∂μ = ∫ x, f x ∂μ)
    (c R t : ℝ)
    (hW : ∀ x, CompactGibbsSource.action A F t x ∈ Set.Icc 0 R)
    (hWσ : ∀ x, CompactGibbsSource.action A F t (σ x) = c - CompactGibbsSource.action A F t x)
    (hFσ : ∀ x, F (σ x) ^ 2 = F x ^ 2) :
    CompactGibbsSource.expectation μ A F (fun x => F x ^ 2) t ≤
      Real.cosh (R / 2) * ∫ x, F x ^ 2 ∂μ := by
  set W := CompactGibbsSource.action A F t
  have hWc : Continuous W := CompactGibbsSource.action_continuous A F hA hF t
  rw [CompactGibbsSource.expectation_eq_quotient μ A F _ hA hF t]
  unfold CompactGibbsSource.moment CompactGibbsSource.partition CompactGibbsSource.weight
  change (∫ x, Real.exp (-W x) * F x ^ 2 ∂μ) / (∫ x, Real.exp (-W x) ∂μ) ≤ _
  have hb (x : X) := symmetrized_weight_bounds c R (W x) (hW x) (by rw [← hWσ]; exact hW (σ x))
  have hiE : Integrable (fun x => Real.exp (-W x)) μ :=
    integrable_of_continuous μ (Real.continuous_exp.comp hWc.neg)
  have hiEσ : Integrable (fun x => Real.exp (-(c - W x))) μ :=
    integrable_of_continuous μ (Real.continuous_exp.comp (continuous_const.sub hWc).neg)
  have hiF : Integrable (fun x => F x ^ 2) μ := integrable_of_continuous μ (hF.pow 2)
  have hiEF : Integrable (fun x => Real.exp (-W x) * F x ^ 2) μ :=
    integrable_of_continuous μ ((Real.continuous_exp.comp hWc.neg).mul (hF.pow 2))
  have hiEσF : Integrable (fun x => Real.exp (-(c - W x)) * F x ^ 2) μ :=
    integrable_of_continuous μ
      ((Real.continuous_exp.comp (continuous_const.sub hWc).neg).mul (hF.pow 2))
  -- symmetrize the numerator and denominator
  have hnum : (∫ x, Real.exp (-W x) * F x ^ 2 ∂μ) =
      ∫ x, (Real.exp (-W x) + Real.exp (-(c - W x))) / 2 * F x ^ 2 ∂μ := by
    have hs := hσ (fun x => Real.exp (-W x) * F x ^ 2)
    simp only [hWσ, hFσ] at hs
    have : (∫ x, (Real.exp (-W x) + Real.exp (-(c - W x))) / 2 * F x ^ 2 ∂μ) =
        ((∫ x, Real.exp (-W x) * F x ^ 2 ∂μ) +
          ∫ x, Real.exp (-(c - W x)) * F x ^ 2 ∂μ) / 2 := by
      rw [← integral_add hiEF hiEσF, ← integral_div]
      congr 1; funext x; ring
    rw [this, hs]; ring
  have hden : (∫ x, Real.exp (-W x) ∂μ) =
      ∫ x, (Real.exp (-W x) + Real.exp (-(c - W x))) / 2 ∂μ := by
    have hs := hσ (fun x => Real.exp (-W x))
    simp only [hWσ] at hs
    rw [integral_div, integral_add hiE hiEσ, hs]; ring
  have hden_low : Real.exp (-(c / 2)) ≤ ∫ x, Real.exp (-W x) ∂μ := by
    rw [hden]
    calc Real.exp (-(c / 2)) = ∫ _x, Real.exp (-(c / 2)) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hiE.add hiEσ |>.div_const 2)
          (fun x => (hb x).1)
  have hnum_up : (∫ x, Real.exp (-W x) * F x ^ 2 ∂μ) ≤
      Real.cosh (R / 2) * Real.exp (-(c / 2)) * ∫ x, F x ^ 2 ∂μ := by
    rw [hnum, ← integral_const_mul]
    apply integral_mono (integrable_of_continuous μ
      ((((Real.continuous_exp.comp hWc.neg).add
        (Real.continuous_exp.comp (continuous_const.sub hWc).neg)).div_const 2).mul
          (hF.pow 2))) (hiF.const_mul _)
    intro x
    exact mul_le_mul_of_nonneg_right (hb x).2 (sq_nonneg _)
  have hpos : 0 < Real.exp (-(c / 2)) := Real.exp_pos _
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hden_low)]
  have hF2 : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  calc _ ≤ Real.cosh (R / 2) * Real.exp (-(c / 2)) * ∫ x, F x ^ 2 ∂μ := hnum_up
    _ ≤ Real.cosh (R / 2) * (∫ x, F x ^ 2 ∂μ) * ∫ x, Real.exp (-W x) ∂μ := by
      have := mul_le_mul_of_nonneg_left hden_low
        (mul_nonneg (Real.cosh_pos (R / 2)).le hF2)
      nlinarith [this]

/-- **Sharp symmetric influence.** Antisymmetric actions change bounded expectations by at
most `d/2` times `sqrt(cosh(R/2))` times the base `L²` norm of their difference. -/
theorem symmetric_action_difference (A B G : X → ℝ)
    (hA : Continuous A) (hB : Continuous B) (hG : Continuous G)
    (σ : X → X) (hσ : ∀ f : X → ℝ, ∫ x, f (σ x) ∂μ = ∫ x, f x ∂μ)
    (c R : ℝ) (hR : 0 ≤ R)
    (hAσ : ∀ x, A (σ x) = c - A x) (hBσ : ∀ x, B (σ x) = c - B x)
    (hAr : ∀ x, A x ∈ Set.Icc 0 R) (hBr : ∀ x, B x ∈ Set.Icc 0 R)
    (g d : ℝ) (hd : 0 ≤ d) (hGb : ∀ x, G x ∈ Set.Icc g (g + d)) :
    |(∫ x, G x ∂CompactGibbsContinuity.law μ B) -
      (∫ x, G x ∂CompactGibbsContinuity.law μ A)| ≤
        d / 2 * Real.sqrt (Real.cosh (R / 2) * ∫ x, (A x - B x) ^ 2 ∂μ) := by
  set F : X → ℝ := fun x => A x - B x
  have hF : Continuous F := hA.sub hB
  have hFσ : ∀ x, F (σ x) ^ 2 = F x ^ 2 := by
    intro x; simp only [F, hAσ, hBσ]; ring
  have hderiv (t : ℝ) := CompactGibbsSource.expectation_hasDerivAt μ A F G hA hF hG t
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖CompactGibbsSource.covariance μ A F G F t‖ ≤
        d / 2 * Real.sqrt (Real.cosh (R / 2) * ∫ x, (A x - B x) ^ 2 ∂μ) := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    let ν := CompactGibbsContinuity.law μ (CompactGibbsSource.action A F t)
    letI : IsProbabilityMeasure ν := CompactGibbsContinuity.law_probability μ _
      (CompactGibbsSource.action_continuous A F hA hF t)
    have hcov := covariance_le_half_osc_sqrt ν F G hF hG g d hd hGb
    have hW : ∀ x, CompactGibbsSource.action A F t x ∈ Set.Icc 0 R := by
      intro x
      have hx : CompactGibbsSource.action A F t x = (1 - t) * A x + t * B x := by
        simp only [CompactGibbsSource.action, F]; ring
      rw [hx]
      obtain ⟨a0, a1⟩ := hAr x
      obtain ⟨b0, b1⟩ := hBr x
      constructor <;> nlinarith
    have hWσ : ∀ x, CompactGibbsSource.action A F t (σ x) =
        c - CompactGibbsSource.action A F t x := by
      intro x; simp only [CompactGibbsSource.action, F, hAσ, hBσ]; ring
    have hmom := source_second_moment_le μ A F hA hF σ hσ c R t hW hWσ hFσ
    rw [Real.norm_eq_abs]
    unfold CompactGibbsSource.covariance CompactGibbsSource.expectation
    refine hcov.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith))
    simpa [CompactGibbsSource.expectation, F] using hmom
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound
  have h1 : CompactGibbsSource.action A F 1 = B := by
    funext x; simp [CompactGibbsSource.action, F]
  have h0 : CompactGibbsSource.action A F 0 = A := by
    funext x; simp [CompactGibbsSource.action]
  simpa only [CompactGibbsSource.expectation, h1, h0, Real.norm_eq_abs] using h

end
end UnifiedTheory.Clay.YangMills.SymmetricGibbsInfluence
