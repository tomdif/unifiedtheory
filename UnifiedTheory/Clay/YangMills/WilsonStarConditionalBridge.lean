/- Haar-preserving coordinates identify the four-link integral with the
repository's actual retained Wilson source. No replacement marginal law is
introduced: the retained source and its measure use the original Wilson action. -/
import UnifiedTheory.Clay.YangMills.WilsonStarResponse
import UnifiedTheory.Clay.YangMills.WilsonSingletonResponseBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarConditionalBridge
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonIndependentBlocks WilsonSingleLinkStaples WilsonOutgoingStarModel
open WilsonBlockMarginal WilsonStarResponse

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def outgoingLinks (x : Vertex n) : Finset (Edge (Vertex n)) :=
  Finset.univ.image (selectedLink n x)

omit [NeZero n] in
theorem mem_outgoingLinks (x : Vertex n) (e : Edge (Vertex n)) :
    e ∈ outgoingLinks n x ↔ (edgeCoord n e).1 = x := by
  constructor
  · intro h
    obtain ⟨κ, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨(edgeCoord n e).2, Finset.mem_univ _, ?_⟩
    rw [← h]
    exact selected_edgeCoord n e

omit [NeZero n] in
theorem outgoingLinks_card (x : Vertex n) : (outgoingLinks n x).card = 4 := by
  have hi : Function.Injective (selectedLink n x) := by
    intro μ ν h
    exact congrArg (fun e => (edgeCoord n e).2) h
  simp [outgoingLinks, Finset.card_image_of_injective _ hi]

def directionEquiv (x : Vertex n) : Fin 4 ≃ {e : Edge (Vertex n) // e ∈ outgoingLinks n x} where
  toFun κ := ⟨selectedLink n x κ, (mem_outgoingLinks n x _).mpr rfl⟩
  invFun e := (edgeCoord n e.val).2
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    have h := (mem_outgoingLinks n x e.val).mp e.property
    change selectedLink n x (edgeCoord n e.val).2 = e.val
    exact (congrArg (fun y => selectedLink n y (edgeCoord n e.val).2) h.symm).trans
      (selected_edgeCoord n e.val)

def insideEquiv (x : Vertex n) : (Fin 4 → Q) ≃ᵐ Inside (G := Q) (outgoingLinks n x) :=
  MeasurableEquiv.piCongrLeft (fun _ : {e : Edge (Vertex n) // e ∈ outgoingLinks n x} => Q)
    (directionEquiv n x)

def jointEquiv (x : Vertex n) (μ : Fin 4) :
    Neighbors μ × Q ≃ᵐ Inside (G := Q) (outgoingLinks n x) :=
  (SingleCoordinateProduct.assemble μ).trans (insideEquiv n x)

omit [NeZero n] in
theorem insideEquiv_apply (x : Vertex n) (v : Fin 4 → Q)
    (e : {e : Edge (Vertex n) // e ∈ outgoingLinks n x}) :
    insideEquiv n x v e = v (edgeCoord n e.val).2 := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {e : Edge (Vertex n) // e ∈ outgoingLinks n x} => Q) (directionEquiv n x) v
    ((directionEquiv n x).symm e)
  simpa only [Equiv.apply_symm_apply] using h

omit [NeZero n] in
theorem jointEquiv_preserving (x : Vertex n) (μ : Fin 4) :
    MeasurePreserving (jointEquiv n x μ) ((neighborMeasure μ).prod SU2HaarTilt.haar)
      (insideMeasure (outgoingLinks n x) SU2HaarTilt.haar) := by
  exact (measurePreserving_piCongrLeft
    (fun _ : {e : Edge (Vertex n) // e ∈ outgoingLinks n x} => SU2HaarTilt.haar)
    (directionEquiv n x)).comp (SingleCoordinateProduct.assemble_preserving μ SU2HaarTilt.haar)

omit [NeZero n] in
theorem assemble_joint (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (z : Neighbors μ × Q) :
    assemble (outgoingLinks n x) ((fun e => U e.val), jointEquiv n x μ z) = full n U x μ z := by
  funext e
  by_cases he : e ∈ outgoingLinks n x
  · rw [assemble_inside _ _ e he]
    change insideEquiv n x (SingleCoordinateProduct.assemble μ z) ⟨e, he⟩ = _
    rw [insideEquiv_apply]
    exact (if_pos ((mem_outgoingLinks n x e).mp he)).symm
  · rw [assemble_outside _ _ e he]
    exact (if_neg (fun h => he ((mem_outgoingLinks n x e).mpr h))).symm

variable [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩

omit [Fact (2 < n)] in
/-- Equality with the standard retained-source API, including the actual
normalizing partition and the product Haar change of coordinates. -/
theorem retainedSource_eq (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) :
    WilsonCrossCovariance.retainedSource n Q character β 2 (outgoingLinks n x)
      (WilsonBlockNoiseKernel.basis n
        (backward n x (SingleLinkWilsonOscillation.transverse μ p), p))
      (fun e => U e.val) = response n β U x μ p := by
  let r : Outside (G := Q) (outgoingLinks n x) := fun e => U e.val
  let A : Inside (G := Q) (outgoingLinks n x) → ℝ :=
    fun v => splitAction n Q character β 2 (outgoingLinks n x) (r, v)
  let F : Inside (G := Q) (outgoingLinks n x) → ℝ := fun v =>
    plaquetteTerm n Q character 2 (assemble (outgoingLinks n x) (r, v))
      (backward n x (SingleLinkWilsonOscillation.transverse μ p), p)
  have hA : Continuous A := (splitAction_continuous n Q character character_continuous β 2
    (outgoingLinks n x)).comp (continuous_const.prodMk continuous_id)
  have hi := GibbsCoordinateTransport.weighted_integral_transport
    ((neighborMeasure μ).prod SU2HaarTilt.haar)
    (insideMeasure (outgoingLinks n x) SU2HaarTilt.haar)
    (jointEquiv n x μ) (jointEquiv_preserving n x μ)
    (fun v => Real.exp (-A v)) (Real.continuous_exp.comp hA.neg).measurable
    (fun v => (Real.exp_pos _).le)
    (CompactGibbsContinuity.partition_positive _ A hA) F
  have heA : (fun v => Real.exp (-A v)) ∘ jointEquiv n x μ =
      (fun z => Real.exp (-jointAction n β U x μ z)) := by
    funext z
    dsimp [A, r, splitAction, Function.comp_def, jointAction]
    rw [assemble_joint]
  have heF : (fun z => F (jointEquiv n x μ z)) = jointTarget n U x μ p := by
    funext z
    dsimp [F, r, jointTarget]
    rw [assemble_joint]
  rw [heA] at hi
  change (∫ z, F (jointEquiv n x μ z)
    ∂CompactGibbsContinuity.law ((neighborMeasure μ).prod SU2HaarTilt.haar)
      (jointAction n β U x μ)) = _ at hi
  rw [heF] at hi
  unfold response
  rw [hi]
  unfold WilsonCrossCovariance.retainedSource
  rw [GibbsMarginalTower.response_eq_expectation _ _ _
    (splitAction_continuous n Q character character_continuous β 2 (outgoingLinks n x))]
  congr 1
  funext v
  simp [WilsonSeparatedSources.splitSource, WilsonBlockIntegration.source,
    WilsonBlockNoiseKernel.basis, F, r]

end
end UnifiedTheory.Clay.YangMills.WilsonStarConditionalBridge
