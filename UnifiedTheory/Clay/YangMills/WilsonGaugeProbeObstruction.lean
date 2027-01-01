/- A gauge-invariant observable has zero mixed covariance with every bare
single-link linear probe under the actual periodic SU(2) Wilson law.
This excludes one proposed way to obtain a response gradient from variance;
it does not exclude gauge-invariant boundary probes or a mass gap. -/
import UnifiedTheory.Clay.YangMills.SU2PlaquetteResponseContraction
import UnifiedTheory.Clay.YangMills.WilsonSingletonResponseBridge
import UnifiedTheory.Clay.YangMills.FiniteBlockFlattening
import UnifiedTheory.Clay.YangMills.WilsonStarContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonGaugeProbeObstruction
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open ProbabilityTheory (variance)
open WilsonSingleLinkStaples GibbsCrossCovariance WilsonMomentBounds
open WilsonBlockMarginal GibbsMarginalTower
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def GaugeInvariant (F : Configuration (Vertex n) Q → ℝ) : Prop :=
  ∀ g U, F (gauge (Vertex n) Q g U) = F U

def probe (e : Edge (Vertex n)) (D : ℍ) (U : Configuration (Vertex n) Q) : ℝ :=
  ⟪(U e : ℍ),D⟫

omit [NeZero n] in
theorem probe_continuous (e : Edge (Vertex n)) (D : ℍ) : Continuous (probe n e D) := by
  unfold probe
  fun_prop

def centerFlip (x : Vertex n) : GaugeTransformation (Vertex n) Q :=
  fun y => if y = x then -1 else 1

omit [NeZero n] in
theorem probe_centerFlip (e : Edge (Vertex n)) (he : e.2.1 ≠ e.1)
    (D : ℍ) (U : Configuration (Vertex n) Q) :
    probe n e D (gauge (Vertex n) Q (centerFlip n e.1) U) = -probe n e D U := by
  simp [probe, RegulatedGauge.gauge, centerFlip, he, Unitary.coe_neg]

/-- The symmetry is a genuine symmetry of the normalized interacting law. -/
theorem mixed_moment_zero (β : ℝ) (e : Edge (Vertex n)) (he : e.2.1 ≠ e.1)
    (D : ℍ) (F : Configuration (Vertex n) Q → ℝ)
    (hinv : GaugeInvariant n F) :
    (∫ U, F U * probe n e D U ∂wilsonLaw n Q character β 2) = 0 := by
  have h := (gauge_preserves_wilsonLaw n Q character character_continuous
    character_classFunction β 2 (centerFlip n e.1)).integral_comp
      ((continuous_gauge (Vertex n) Q _).measurableEmbedding
        (gaugeEquiv (Vertex n) Q _).injective) (fun U => F U * probe n e D U)
  simp only [hinv (centerFlip n e.1), probe_centerFlip n e he, mul_neg, integral_neg] at h
  linarith

theorem probe_mean_zero (β : ℝ) (e : Edge (Vertex n)) (he : e.2.1 ≠ e.1) (D : ℍ) :
    (∫ U, probe n e D U ∂wilsonLaw n Q character β 2) = 0 := by
  simpa only [one_mul] using mixed_moment_zero n β e he D (fun _ => 1)
    (fun _ _ => rfl)

/-- First-order bare-link source response cannot detect physical fluctuations. -/
theorem covariance_zero (β : ℝ) (e : Edge (Vertex n)) (he : e.2.1 ≠ e.1)
    (D : ℍ) (F : Configuration (Vertex n) Q → ℝ)
    (hinv : GaugeInvariant n F) :
    covariance (wilsonLaw n Q character β 2) F (probe n e D) = 0 := by
  simp only [GibbsCrossCovariance.covariance, mixed_moment_zero n β e he D F hinv,
    probe_mean_zero n β e he D, mul_zero, sub_zero]

theorem source_gaugeInvariant (f : PlaquetteIndex n → ℝ) :
    GaugeInvariant n (WilsonBlockNoiseKernel.source n f) := by
  intro g U
  unfold WilsonBlockNoiseKernel.source WilsonBlockIntegration.source
  apply Finset.sum_congr rfl
  intro p _
  unfold WilsonIndependentBlocks.plaquetteTerm loopObservable wilson
  rw [oriented_holonomy_gauge, character_classFunction]

theorem no_bare_probe_coercivity (β : ℝ) (e : Edge (Vertex n)) (he : e.2.1 ≠ e.1)
    (D : ℍ) (F : Configuration (Vertex n) Q → ℝ)
    (hinv : GaugeInvariant n F) (hvar : 0 < variance F (wilsonLaw n Q character β 2))
    (c : ℝ) (hc : 0 < c) :
    ¬ c * variance F (wilsonLaw n Q character β 2) ≤
      |covariance (wilsonLaw n Q character β 2) F (probe n e D)| := by
  rw [covariance_zero n β e he D F hinv, abs_zero]
  exact not_le_of_gt (mul_pos hc hvar)

/-- Exact pairing with every continuous retained test, for arbitrary blocks.
No independence or form of the effective action is assumed. -/
theorem retained_test_pairing (β : ℝ) (S : Finset (Edge (Vertex n)))
    (f : PlaquetteIndex n → ℝ) (G : Outside (G := Q) S → ℝ) (hG : Continuous G) :
    (∫ r, WilsonCrossCovariance.retainedSource n Q character β 2 S f r * G r
      ∂WilsonCrossCovariance.retainedLaw n Q character β 2 S) =
    ∫ U, WilsonBlockNoiseKernel.source n f U * G ((assemble S).symm U).1
      ∂wilsonLaw n Q character β 2 := by
  rw [wilson_integral_split n Q character character_continuous β 2 S]
  simp only [MeasurableEquiv.symm_apply_apply]
  let A := splitAction n Q character β 2 S
  let F := WilsonSeparatedSources.splitSource n Q character 2 S f
  have hA := splitAction_continuous n Q character character_continuous β 2 S
  have hF := WilsonCrossCovariance.splitSource_continuous n Q character character_continuous 2 S f
  have hp (r : Outside (G := Q) S) :
      response (insideMeasure S (compactHaar Q)) A (fun z => F z * G z.1) r =
        response (insideMeasure S (compactHaar Q)) A F r * G r := by
    rw [response_eq_expectation _ A _ hA r, response_eq_expectation _ A F hA r]
    exact integral_mul_const (G r) (fun v => F (r,v))
  have h := response_expectation (outsideMeasure S (compactHaar Q))
    (insideMeasure S (compactHaar Q)) A (fun z => F z * G z.1) hA (hF.mul (hG.comp continuous_fst))
  simp only [hp] at h
  exact h

def retainedProbe (S : Finset (Edge (Vertex n))) (e : {e // e ∉ S}) (D : ℍ)
    (r : Outside (G := Q) S) : ℝ := ⟪(r e : ℍ),D⟫

omit [NeZero n] in
theorem retainedProbe_continuous (S : Finset (Edge (Vertex n))) (e : {e // e ∉ S}) (D : ℍ) :
    Continuous (retainedProbe n S e D) := by
  unfold retainedProbe
  fun_prop

theorem retained_probe_mean_zero (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e // e ∉ S}) (he : e.val.2.1 ≠ e.val.1) (D : ℍ) :
    (∫ r, retainedProbe n S e D r ∂WilsonCrossCovariance.retainedLaw n Q character β 2 S) = 0 := by
  rw [WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2 S,
    integral_map (φ := fun U => ((assemble S).symm U).1)
      (measurable_fst.comp (assemble S).symm.measurable).aemeasurable
      (retainedProbe_continuous n S e D).measurable.aestronglyMeasurable]
  simpa only [retainedProbe, FiniteBlockFlattening.outside_projection, probe] using
    probe_mean_zero n β e.val he D

/-- The zero mixed covariance survives every exact Wilson elimination.
In particular, the six-link retained plaquette cannot be detected by an
averaged covariance with any single bare retained-link linear probe. -/
theorem retained_covariance_zero (β : ℝ) (S : Finset (Edge (Vertex n)))
    (f : PlaquetteIndex n → ℝ) (e : {e // e ∉ S}) (he : e.val.2.1 ≠ e.val.1) (D : ℍ) :
    covariance (WilsonCrossCovariance.retainedLaw n Q character β 2 S)
      (WilsonCrossCovariance.retainedSource n Q character β 2 S f) (retainedProbe n S e D) = 0 := by
  rw [GibbsCrossCovariance.covariance, retained_probe_mean_zero n β S e he D, mul_zero, sub_zero,
    retained_test_pairing n β S f _ (retainedProbe_continuous n S e D)]
  simpa only [retainedProbe, FiniteBlockFlattening.outside_projection, probe] using
    mixed_moment_zero n β e.val he D (WilsonBlockNoiseKernel.source n f) (source_gaugeInvariant n f)

variable [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
open WilsonStarConditionalBridge WilsonSecondResponseContraction SingleLinkWilsonOscillation

/-- This obstruction applies to a retained response with proved positive variance,
not merely to a response already averaged to a constant. -/
theorem star_variance_pos (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    0 < variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
      (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) := by
  have h := WilsonStarContraction.additive_contraction n β hβ x μ p hp
  have hv := WilsonStarVariance.varianceFloor_pos β (by linarith : 0 < β)
  have hn := ProbabilityTheory.variance_nonneg (WilsonStarContraction.next n β x μ p)
    (WilsonStarContraction.nextLaw n β x μ p)
  linarith

/-- Even the complete family of fixed bare-link directions is blind to this
nonconstant evolved plaquette under its actual retained Wilson law. -/
theorem star_no_bare_probe_frame (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ)
    (D : {e : Edge (Vertex n) // e ∉ outgoingLinks n x} → ℍ) (c : ℝ) (hc : 0 < c) :
    ¬ c * variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
      (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) ≤
      ∑ e : {e : Edge (Vertex n) // e ∉ outgoingLinks n x},
        |covariance (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x))
          (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
          (retainedProbe n (outgoingLinks n x) e (D e))|^2 := by
  have hz (e : {e : Edge (Vertex n) // e ∉ outgoingLinks n x}) :
      covariance (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x))
        (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
        (retainedProbe n (outgoingLinks n x) e (D e)) = 0 := by
    apply retained_covariance_zero
    rw [← e.val.2.2.property]
    exact PeriodicPlaquetteNontriviality.step_ne n e.val.1 e.val.2.2.val
  simp only [hz, abs_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  exact not_le_of_gt (mul_pos hc (star_variance_pos n β hβ x μ p hp))

end
end UnifiedTheory.Clay.YangMills.WilsonGaugeProbeObstruction
