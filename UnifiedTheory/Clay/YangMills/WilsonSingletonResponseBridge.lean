/- Exact coordinate bridge combining the polynomial first plaquette loss
with the proved nonlinear second-block contraction. Both responses and both
retained laws come from the same original interacting Wilson probability. -/
import UnifiedTheory.Clay.YangMills.WilsonSecondResponseContraction
import UnifiedTheory.Clay.YangMills.SU2PlaquetteResponseContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSingletonResponseBridge
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonBlockMarginal
open WilsonSingleLinkStaples WilsonSecondResponseContraction
open WilsonUniformVariance

section Coordinates
variable {I G : Type*} [DecidableEq I] [MeasurableSpace G]

omit [DecidableEq I] in
theorem singleton_integral (μ : Measure G) [IsProbabilityMeasure μ]
    (e : I) (F : Inside (G := G) {e} → ℝ) :
    (∫ x, F x ∂insideMeasure {e} μ) = ∫ q, F (fun _ => q) ∂μ := by
  have hp := (measurePreserving_piUnique (fun _ : ({e} : Finset I) => μ)).symm
    (MeasurableEquiv.piUnique (fun _ : ({e} : Finset I) => G))
  exact (hp.integral_comp' F).symm

theorem singleton_assemble (e : I) (U : I → G) (q : G) :
    assemble {e} ((fun j => U j.val), fun _ => q) = Function.update U e q := by
  funext j
  by_cases h : j = e
  · subst j
    simp only [assemble_inside _ _ e (Finset.mem_singleton_self e), Function.update_self]
  · rw [assemble_outside _ _ j (by simpa only [Finset.mem_singleton] using h),
      Function.update_of_ne h]

end Coordinates

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _
local instance : DecidableEq (WilsonIndependentBlocks.Link n) := Classical.decEq _

/-- Equality of normalized responses, not just their unnormalized integrals. -/
theorem first_singleton_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (U : Configuration (Vertex n) Q) :
    first n β {selectedLink n x μ} p (fun j => U j.val) =
      SU2WilsonConditionalSource.conditionalSource n x μ β (WilsonBlockNoiseKernel.basis n p)
        (SU2WilsonMarginalTransport.exteriorProjection n x μ U) := by
  have he (q : Q) : SingleCoordinateProduct.assemble (selectedLink n x μ)
      (SU2WilsonMarginalTransport.exteriorProjection n x μ U, q) =
      Function.update U (selectedLink n x μ) q := by
    funext j
    by_cases h : j = selectedLink n x μ
    · subst j
      simp only [SingleCoordinateProduct.assemble_self, Function.update_self]
    · rw [SingleCoordinateProduct.assemble_other _ _ h, Function.update_of_ne h]
      rfl
  unfold first WilsonCrossCovariance.retainedSource
    SU2WilsonConditionalSource.conditionalSource GibbsMarginalTower.response
    GibbsMarginalTower.fiberMass
  rw [singleton_integral, singleton_integral]
  unfold WilsonBlockMarginal.splitAction WilsonSeparatedSources.splitSource
    SU2WilsonConditionalSource.splitAction SU2WilsonConditionalSource.splitSource
  simp_rw [singleton_assemble, he]
  rfl

/-- Identifies the variances under the two existing retained-coordinate APIs. -/
theorem first_singleton_variance (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n) :
    variance (first n β {selectedLink n x μ} p)
      (WilsonCrossCovariance.retainedLaw n Q character β 2 {selectedLink n x μ}) =
      variance (SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n p))
        (SU2WilsonSourceApproximation.retainedLaw n x μ β) := by
  have hproj (S : Finset (Edge (Vertex n))) (U : Configuration (Vertex n) Q) :
      ((assemble S).symm U).1 = (fun j => U j.val) := by
    funext j
    have h := congrArg (fun V => V j.val) ((assemble S).apply_symm_apply U)
    simpa only [assemble_outside S _ j.val j.property] using h
  rw [WilsonRetainedLawComparison.retainedLaw_eq_map
    n Q character character_continuous β 2 {selectedLink n x μ},
    SU2WilsonMarginalTransport.retainedLaw_eq_map n x μ β]
  rw [variance_map (μ := wilsonLaw n Q character β 2)
    (Y := fun U => ((assemble {selectedLink n x μ}).symm U).1)
    (first_continuous n β {selectedLink n x μ} p).measurable.aemeasurable
    (measurable_fst.comp (assemble {selectedLink n x μ}).symm.measurable).aemeasurable,
    variance_map (μ := wilsonLaw n Q character β 2)
      (Y := SU2WilsonMarginalTransport.exteriorProjection n x μ)
      (SU2WilsonConditionalSource.conditionalSource_continuous n x μ β
      (WilsonBlockNoiseKernel.basis n p)).measurable.aemeasurable
      (SU2WilsonMarginalTransport.exteriorProjection_continuous n x μ).measurable.aemeasurable]
  congr 1
  funext U
  simp only [Function.comp_apply, hproj, first_singleton_eq]

section Covariance
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem covariance_self_eq_variance (F : X → ℝ) (hF : Continuous F) :
    GibbsCrossCovariance.covariance ν F F = variance F ν := by
  rw [GibbsCrossCovariance.covariance_eq_centered ν F F hF hF,
    variance_eq_integral hF.measurable.aemeasurable]
  simp only [pow_two]

end Covariance

variable [Fact (1 < n)]

theorem first_singleton_contraction (β : ℝ) (hβ : 0 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ SingleLinkWilsonOscillation.affected n x μ) :
    variance (first n β {selectedLink n x μ} p)
      (WilsonCrossCovariance.retainedLaw n Q character β 2 {selectedLink n x μ}) ≤
      (1 - Real.exp (-100) / (4 * (1 + 12 * β) ^ 2)) *
        variance (WilsonBlockNoiseKernel.source n (WilsonBlockNoiseKernel.basis n p))
          (wilsonLaw n Q character β 2) := by
  letI := wilsonLaw_probability n Q character character_continuous β 2
  letI := SU2WilsonSourceApproximation.retainedLaw_probability n x μ β
  have h := SU2PlaquetteResponseContraction.retained_plaquette_contraction n x μ p hp β hβ
  rw [covariance_self_eq_variance _ _
      (SU2WilsonConditionalSource.conditionalSource_continuous n x μ β _),
    covariance_self_eq_variance _ _ (SU2RetainedCovariance.source_continuous n _)] at h
  rw [first_singleton_variance]
  exact h

/-- Two actual integrations compound their losses. The first loss is
polynomial in beta; the second uses the entire eighteen-link response support. -/
theorem two_step_compounded_contraction (β : ℝ) (hβ : 0 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ SingleLinkWilsonOscillation.affected n x μ) :
    variance (second n β {selectedLink n x μ} p)
      (secondLaw n β {selectedLink n x μ} p) ≤
      ((1 - Real.exp (-(432 * β))) *
        (1 - Real.exp (-100) / (4 * (1 + 12 * β) ^ 2))) *
        variance (WilsonBlockNoiseKernel.source n (WilsonBlockNoiseKernel.basis n p))
          (wilsonLaw n Q character β 2) := by
  have hS : WilsonIndependentBlocks.Independent n
      (({selectedLink n x μ} : Finset (Edge (Vertex n))).image
        (WilsonIndependentBlocks.edgeCoord n)) := by
    intro a ha b hb hab
    simp only [Finset.image_singleton, Finset.mem_singleton] at ha hb
    exact False.elim (hab (ha.trans hb.symm))
  have h := second_variance_eighteen n β {selectedLink n x μ} hS p
  rw [abs_of_nonneg hβ] at h
  have hr := (GibbsResponseContraction.contraction_factor_range (432 * β) (by positivity)).1
  exact h.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (first_singleton_contraction n β hβ x μ p hp) hr)

end
end UnifiedTheory.Clay.YangMills.WilsonSingletonResponseBridge
