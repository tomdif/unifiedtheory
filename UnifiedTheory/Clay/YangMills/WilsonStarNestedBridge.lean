/- The earlier singleton-then-three-spoke response equals the four-outgoing-
link response. Both coordinate APIs and variances use the original Wilson law.
This permits the three proved finite contractions to be compounded. -/
import UnifiedTheory.Clay.YangMills.FiniteBlockFlattening
import UnifiedTheory.Clay.YangMills.WilsonPolynomialResponseContraction
import UnifiedTheory.Clay.YangMills.WilsonStarContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarNestedBridge
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonSingleLinkStaples WilsonIndependentBlocks SingleLinkWilsonOscillation
open WilsonWitnessMarginalCost WilsonBlockMarginal WilsonStarConditionalBridge
open WilsonRetainedBlockContraction WilsonSecondResponseContraction FiniteBlockFlattening

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

omit [NeZero n] in
theorem spokeSet_forward (x : Vertex n) (μ : Fin 4) :
    spokeSet n true x μ = (outgoingLinks n x).erase (selectedLink n x μ) := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      exact WilsonStapleSpokes.transverse_ne μ a ha
        (congrArg (fun e => (edgeCoord n e).2) he).symm
    · exact (mem_outgoingLinks n x _).mpr rfl
  · rw [Finset.card_erase_of_mem ((mem_outgoingLinks n x _).mpr rfl),
      outgoingLinks_card, spokeSet_card]

omit [NeZero n] in
theorem central_subset (x : Vertex n) (μ : Fin 4) :
    ({selectedLink n x μ} : Finset (Edge (Vertex n))) ⊆ outgoingLinks n x :=
  Finset.singleton_subset_iff.mpr ((mem_outgoingLinks n x _).mpr rfl)

omit [NeZero n] in
theorem block_eq_remaining (x : Vertex n) (μ : Fin 4) :
    WilsonSpokeFiber.block n {selectedLink n x μ} true x μ =
      remaining {selectedLink n x μ} (outgoingLinks n x) := by
  ext e
  have he : e.val ≠ selectedLink n x μ := by simpa only [Finset.mem_singleton] using e.property
  simp only [WilsonSpokeFiber.block, remaining, Finset.mem_subtype, spokeSet_forward,
    Finset.mem_erase]
  exact ⟨And.right, fun h => ⟨he,h⟩⟩

/-- A general Wilson application of the exact finite-block tower identity. -/
theorem block_response_flatten (β : ℝ) (S V : Finset (Edge (Vertex n))) (hSV : S ⊆ V)
    (p : PlaquetteIndex n) (U : Configuration (Vertex n) Q) :
    GibbsMarginalTower.response (insideMeasure (remaining S V) (compactHaar Q))
      (blockAction n Q character β 2 S (remaining S V))
      (fun z => first n β S p (assemble (remaining S V) z)) (fun e => U e.val.val) =
      first n β V p (fun e => U e.val) := by
  exact response_flatten (compactHaar Q) S V hSV
    (WilsonBlockIntegration.action n Q character β 2)
    (WilsonBlockIntegration.source n Q character 2 (WilsonBlockNoiseKernel.basis n p))
    (continuous_orientedWilsonAction _ Q character character_continuous (base n) (loops n) β 2)
    (WilsonBlockIntegration.source_continuous n Q character character_continuous 2 _) U

/-- Equality of normalized observables, with every denominator included. -/
theorem nested_response_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (U : Configuration (Vertex n) Q) :
    WilsonPolynomialResponseContraction.next n β true x μ p (fun e => U e.val.val) =
      first n β (outgoingLinks n x) (backward n x (transverse μ p),p) (fun e => U e.val) := by
  unfold WilsonPolynomialResponseContraction.next WilsonPolynomialResponseContraction.action
    WilsonPolynomialResponseContraction.input
  rw [block_eq_remaining n x μ]
  exact block_response_flatten n β {selectedLink n x μ} (outgoingLinks n x)
    (central_subset n x μ) _ U

/-- The two responses also have exactly the same variance under their true laws. -/
theorem nested_variance_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    variance (WilsonPolynomialResponseContraction.next n β true x μ p)
      (WilsonPolynomialResponseContraction.nextLaw n β true x μ) =
      variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) := by
  have hnext : Continuous (WilsonPolynomialResponseContraction.next n β true x μ p) :=
    GibbsMarginalTower.response_continuous _ _ _
      (WilsonPolynomialResponseContraction.action_continuous n β true x μ)
      (WilsonPolynomialResponseContraction.input_continuous n β true x μ p)
  rw [WilsonPolynomialResponseContraction.nextLaw_eq_map n β true x μ,
    WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2]
  rw [variance_map (μ := wilsonLaw n Q character β 2)
    (Y := fun U => ((assemble (WilsonSpokeFiber.block n {selectedLink n x μ} true x μ)).symm
      ((assemble {selectedLink n x μ}).symm U).1).1) hnext.measurable.aemeasurable
    ((measurable_fst.comp (assemble
      (WilsonSpokeFiber.block n {selectedLink n x μ} true x μ)).symm.measurable).comp
        (measurable_fst.comp (assemble {selectedLink n x μ}).symm.measurable)).aemeasurable,
    variance_map (μ := wilsonLaw n Q character β 2)
      (Y := fun U => ((assemble (outgoingLinks n x)).symm U).1)
      (first_continuous n β (outgoingLinks n x) _).measurable.aemeasurable
      (measurable_fst.comp (assemble (outgoingLinks n x)).symm.measurable).aemeasurable]
  congr 1
  funext U
  simp only [Function.comp_apply, outside_projection, nested_response_eq]

variable [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩

/-- The earlier two-step polynomial estimate now applies to the four-link source. -/
theorem star_two_step (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
      (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) ≤
      ((1-WilsonSpokeVariance.varianceFloor β/4)*
        (1-Real.exp (-100)/(4*(1+12*β)^2)))*
        variance (WilsonBlockNoiseKernel.source n
          (WilsonBlockNoiseKernel.basis n (backward n x (transverse μ p),p)))
          (wilsonLaw n Q character β 2) := by
  rw [← nested_variance_eq]
  exact WilsonPolynomialResponseContraction.two_step_polynomial n β hβ true x μ p hp

/-- Three genuine conditional integrations with all three proved losses. -/
theorem three_step_polynomial (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (WilsonStarContraction.next n β x μ p) (WilsonStarContraction.nextLaw n β x μ p) ≤
      ((1-WilsonStarVariance.varianceFloor β/4)*
        (1-WilsonSpokeVariance.varianceFloor β/4)*
        (1-Real.exp (-100)/(4*(1+12*β)^2)))*
        variance (WilsonBlockNoiseKernel.source n
          (WilsonBlockNoiseKernel.basis n (backward n x (transverse μ p),p)))
          (wilsonLaw n Q character β 2) := by
  have h1 := star_two_step n β hβ x μ p hp
  have h2 := WilsonStarContraction.fractional_contraction n β hβ x μ p hp
  have hn := (WilsonStarContraction.factor_range n β hβ x μ p hp).1
  have hm := mul_le_mul_of_nonneg_left h1 hn
  exact h2.trans (by simpa only [mul_assoc] using hm)

end
end UnifiedTheory.Clay.YangMills.WilsonStarNestedBridge
