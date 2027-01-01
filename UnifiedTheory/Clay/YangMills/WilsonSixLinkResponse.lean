/- The three-step result as one six-link retained Wilson source. This also
records the exact limit of the current fixed-center witness mechanism:
both non-target backward middle links have already been integrated. -/
import UnifiedTheory.Clay.YangMills.WilsonStarNestedBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonSixLinkResponse
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonSingleLinkStaples WilsonIndependentBlocks SingleLinkWilsonOscillation
open WilsonBlockMarginal WilsonStarConditionalBridge WilsonStarFiber
open WilsonRetainedBlockContraction WilsonSecondResponseContraction FiniteBlockFlattening
open WilsonStarNestedBridge

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def completedBlock (x : Vertex n) (μ : Fin 4) (p : Plane) : Finset (Edge (Vertex n)) :=
  outgoingLinks n x ∪ controllerSet n x μ p

omit [NeZero n] in
theorem outgoing_subset (x : Vertex n) (μ : Fin 4) (p : Plane) :
    outgoingLinks n x ⊆ completedBlock n x μ p := Finset.subset_union_left

omit [NeZero n] in
theorem block_eq_remaining (x : Vertex n) (μ : Fin 4) (p : Plane) :
    block n (outgoingLinks n x) x μ p =
      remaining (outgoingLinks n x) (completedBlock n x μ p) := by
  ext e
  simp only [block, remaining, Finset.mem_subtype, completedBlock, Finset.mem_union]
  exact ⟨Or.inr, fun h => h.resolve_left e.property⟩

/-- The third response is literally the conditional source after six-link elimination. -/
theorem next_response_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (U : Configuration (Vertex n) Q) :
    WilsonStarContraction.next n β x μ p (fun e => U e.val.val) =
      first n β (completedBlock n x μ p) (backward n x (transverse μ p),p)
        (fun e => U e.val) := by
  unfold WilsonStarContraction.next WilsonStarContraction.action WilsonStarContraction.input
  rw [block_eq_remaining n x μ p]
  exact block_response_flatten n β (outgoingLinks n x) (completedBlock n x μ p)
    (outgoing_subset n x μ p) _ U

theorem next_variance_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    variance (WilsonStarContraction.next n β x μ p) (WilsonStarContraction.nextLaw n β x μ p) =
      variance (first n β (completedBlock n x μ p) (backward n x (transverse μ p),p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 (completedBlock n x μ p)) := by
  have hnext : Continuous (WilsonStarContraction.next n β x μ p) :=
    GibbsMarginalTower.response_continuous _ _ _
      (WilsonStarContraction.action_continuous n β x μ p)
      (WilsonStarContraction.input_continuous n β x μ p)
  rw [WilsonStarContraction.nextLaw_eq_map n β x μ p,
    WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2]
  rw [variance_map (μ := wilsonLaw n Q character β 2)
    (Y := fun U => ((assemble (block n (outgoingLinks n x) x μ p)).symm
      ((assemble (outgoingLinks n x)).symm U).1).1) hnext.measurable.aemeasurable
    ((measurable_fst.comp (assemble (block n (outgoingLinks n x) x μ p)).symm.measurable).comp
      (measurable_fst.comp (assemble (outgoingLinks n x)).symm.measurable)).aemeasurable,
    variance_map (μ := wilsonLaw n Q character β 2)
      (Y := fun U => ((assemble (completedBlock n x μ p)).symm U).1)
      (first_continuous n β (completedBlock n x μ p) _).measurable.aemeasurable
      (measurable_fst.comp (assemble (completedBlock n x μ p)).symm.measurable).aemeasurable]
  congr 1
  funext U
  simp only [Function.comp_apply, outside_projection, next_response_eq]

omit [NeZero n] in
/-- Every non-target backward middle link is now integrated. -/
theorem backward_controller_integrated (x : Vertex n) (μ : Fin 4) (p a : Plane)
    (ha : a ∈ planes μ) (hpa : p ≠ a) :
    selectedLink n (backward n x (transverse μ a)) μ ∈ completedBlock n x μ p :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hpa.symm,ha⟩,rfl⟩)

omit [NeZero n] in
/-- Consequently the same-center external two-staple witness has no remaining input link. -/
theorem no_retained_backward_controller (x : Vertex n) (μ : Fin 4) (p : Plane) :
    ¬∃ a ∈ planes μ, p ≠ a ∧
      selectedLink n (backward n x (transverse μ a)) μ ∉ completedBlock n x μ p := by
  rintro ⟨a,ha,hpa,hout⟩
  exact hout (backward_controller_integrated n x μ p a ha hpa)

omit [NeZero n] in
/-- Every forward staple also contains an already integrated outgoing link. -/
theorem forward_leg_integrated (x : Vertex n) (μ : Fin 4) (p a : Plane) :
    selectedLink n x (transverse μ a) ∈ completedBlock n x μ p :=
  outgoing_subset n x μ p ((mem_outgoingLinks n x _).mpr rfl)

variable [Fact (2 < n)]

omit [NeZero n] in
theorem completedBlock_card (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    (completedBlock n x μ p).card = 6 := by
  rw [completedBlock, Finset.card_union_of_disjoint (controllers_retained n x μ p).symm,
    outgoingLinks_card, controllerSet_card n x μ p hp]

/-- The combined bound is expressed in the standard retained-source API at six links. -/
theorem three_step_polynomial (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (first n β (completedBlock n x μ p) (backward n x (transverse μ p),p))
      (WilsonCrossCovariance.retainedLaw n Q character β 2 (completedBlock n x μ p)) ≤
      ((1-WilsonStarVariance.varianceFloor β/4)*
        (1-WilsonSpokeVariance.varianceFloor β/4)*
        (1-Real.exp (-100)/(4*(1+12*β)^2)))*
        variance (WilsonBlockNoiseKernel.source n
          (WilsonBlockNoiseKernel.basis n (backward n x (transverse μ p),p)))
          (wilsonLaw n Q character β 2) := by
  rw [← next_variance_eq]
  exact WilsonStarNestedBridge.three_step_polynomial n β hβ x μ p hp

end
end UnifiedTheory.Clay.YangMills.WilsonSixLinkResponse
