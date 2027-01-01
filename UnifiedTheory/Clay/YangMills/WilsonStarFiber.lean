/- The actual two-link conditional fiber of a retained Wilson law.
Its action is the existing blockAction, including every generated interaction.
The response integrates the four outgoing links. The witness applies when
these are precisely the previously eliminated coordinates. -/
import UnifiedTheory.Clay.YangMills.WilsonStarResponseContinuity
import UnifiedTheory.Clay.YangMills.WilsonRetainedBlockContraction
import UnifiedTheory.Clay.YangMills.SU2ProductPatch

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarFiber
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance WilsonIndependentBlocks
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonStapleSpokes
open WilsonWitnessMarginalCost WilsonStarResponseContinuity
open WilsonStarConditionalBridge WilsonStarWitnessCost
open WilsonBlockMarginal WilsonRetainedLawComparison SU2TwoResponseWitness
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- The two non-target backward middle links. -/
def controllerSet (x : Vertex n) (μ : Fin 4) (p : Plane) : Finset (Edge (Vertex n)) :=
  ((planes μ).erase p).image (fun a => selectedLink n (backward n x (transverse μ a)) μ)

omit [NeZero n] in
theorem controllerSet_card (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    (controllerSet n x μ p).card = 2 := by
  rw [controllerSet, Finset.card_image_iff.mpr]
  · rw [Finset.card_erase_of_mem hp, planes_card]
  · intro a ha b hb he
    exact transverse_injective μ a b (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2
      (WilsonMiddleBoundary.backward_injective n x (congrArg (fun e => (edgeCoord n e).1) he))

omit [NeZero n] in
theorem controllers_retained (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Disjoint (controllerSet n x μ p) (outgoingLinks n x) := by
  apply Finset.disjoint_left.mpr
  intro e he hs
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
  exact middle_survives n x μ _ hs

def block (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Finset {e : Edge (Vertex n) // e ∉ S} :=
  (controllerSet n x μ p).subtype (fun e => e ∉ S)

omit [NeZero n] in
theorem block_card (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (hp : p ∈ planes μ) (hS : Disjoint (controllerSet n x μ p) S) : (block n S x μ p).card = 2 := by
  rw [block, Finset.card_subtype]
  have he : (controllerSet n x μ p).filter (fun e => e ∉ S) = controllerSet n x μ p := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact fun hs => Finset.disjoint_left.mp hS he hs
  rw [he, controllerSet_card n x μ p hp]

/-- Fill eliminated coordinates with the fixed identity representative. -/
def fullConfig (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n S x μ p)) (z : Inside (G := Q) (block n S x μ p)) :
    Configuration (Vertex n) Q := assemble S (assemble (block n S x μ p) (r,z),fun _ => 1)

def fiberAction (β : ℝ) (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n S x μ p)) (z : Inside (G := Q) (block n S x μ p)) : ℝ :=
  WilsonRetainedBlockContraction.blockAction n Q character β 2 S (block n S x μ p) (r,z)

def fiberResponse (β : ℝ) (S : Finset (Edge (Vertex n))) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (r : Outside (G := Q) (block n S x μ p))
    (z : Inside (G := Q) (block n S x μ p)) : ℝ :=
  WilsonStarResponse.response n β (fullConfig n S x μ p r z) x μ p

omit [NeZero n] [Fact (2 < n)] in
theorem retained_full (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n S x μ p)) (z : Inside (G := Q) (block n S x μ p)) :
    retainedOf n S (fullConfig n S x μ p r z) = assemble (block n S x μ p) (r,z) := by
  funext e
  exact assemble_outside S _ e.val e.property

omit [Fact (2 < n)] in
theorem fiberAction_eq (β : ℝ) (S : Finset (Edge (Vertex n))) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (r : Outside (G := Q) (block n S x μ p))
    (z : Inside (G := Q) (block n S x μ p)) :
    fiberAction n β S x μ p r z =
      evolvedAction n Q character β 2 S (retainedOf n S (fullConfig n S x μ p r z)) := by
  rw [retained_full]
  rfl

omit [NeZero n] [Fact (2 < n)] in
theorem fullConfig_inside (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n S x μ p)) (z : Inside (G := Q) (block n S x μ p))
    (i : {e // e ∈ block n S x μ p}) : fullConfig n S x μ p r z i.val.val = z i := by
  simp only [fullConfig, assemble_outside S _ i.val.val i.val.property,
    assemble_inside (block n S x μ p) _ i.val i.property]

omit [NeZero n] [Fact (2 < n)] in
theorem fullConfig_coordinate (S : Finset (Edge (Vertex n))) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n S x μ p)) (z w : Inside (G := Q) (block n S x μ p))
    (i : {e // e ∈ block n S x μ p}) (hzw : ∀ j, j ≠ i → z j = w j)
    (e : Edge (Vertex n)) (he : e ≠ i.val.val) :
    fullConfig n S x μ p r z e = fullConfig n S x μ p r w e := by
  by_cases heS : e ∈ S
  · simp only [fullConfig, assemble_inside S _ e heS]
  · simp only [fullConfig, assemble_outside S _ e heS]
    by_cases heT : (⟨e,heS⟩ : {e // e ∉ S}) ∈ block n S x μ p
    · simp only [assemble_inside (block n S x μ p) _ _ heT]
      exact hzw ⟨⟨e,heS⟩,heT⟩ (fun h => he (congrArg (fun j => j.val.val) h))
    · simp only [assemble_outside (block n S x μ p) _ _ heT]

omit [Fact (2 < n)] in
theorem fiberAction_continuous (β : ℝ) (S : Finset (Edge (Vertex n)))
    (x : Vertex n) (μ : Fin 4) (p : Plane) (r : Outside (G := Q) (block n S x μ p)) :
    Continuous (fiberAction n β S x μ p r) :=
  (WilsonRetainedBlockContraction.blockAction_continuous n Q character character_continuous β 2 S
    (block n S x μ p)).comp (continuous_const.prodMk continuous_id)

theorem fiberAction_coordinate (β : ℝ) (S : Finset (Edge (Vertex n)))
    (x : Vertex n) (μ : Fin 4) (p : Plane) (r : Outside (G := Q) (block n S x μ p)) :
    SU2ProductPatch.CoordinateBound (fiberAction n β S x μ p r) (12*|β|) := by
  intro i z w hzw
  have h := WilsonRetainedSmallRotation.evolvedAction_chord n β S i.val
    (assemble (block n S x μ p) (r,z)) (assemble (block n S x μ p) (r,w)) (by
      intro j hj
      by_cases hjT : j ∈ block n S x μ p
      · simp only [assemble_inside (block n S x μ p) _ j hjT]
        exact hzw ⟨j,hjT⟩ (fun he => hj (congrArg Subtype.val he))
      · simp only [assemble_outside (block n S x μ p) _ j hjT])
  simpa only [assemble_inside (block n S x μ p) _ i.val i.property] using h

theorem fiberResponse_coordinate (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Edge (Vertex n)))
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n S x μ p)) :
    SU2ProductPatch.CoordinateBound (fiberResponse n β S x μ p r) (4*β) := by
  intro i z w hzw
  have hi : i.val.val ∈ controllerSet n x μ p := Finset.mem_subtype.mp i.property
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
  have h := WilsonStarResponseContinuity.response_coordinate_chord n β hβ
    (fullConfig n S x μ p r w) (fullConfig n S x μ p r z) x μ p a hp
    (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm (by
      intro e he'
      exact fullConfig_coordinate n S x μ p r z w i hzw e (by simpa only [← he] using he'))
  rw [he, fullConfig_inside, fullConfig_inside] at h
  exact h

theorem fiberResponse_continuous (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Edge (Vertex n)))
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n S x μ p)) :
    Continuous (fiberResponse n β S x μ p r) :=
  SU2ProductPatch.continuous_of_coordinate _ (4*β) (by positivity)
    (fiberResponse_coordinate n β hβ S x μ p hp r)

omit [NeZero n] [Fact (2 < n)] in
/-- Every configuration in the same two-link fiber is reconstructed exactly. -/
theorem fullConfig_reconstruct (S : Finset (Edge (Vertex n))) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hS : Disjoint (controllerSet n x μ p) S)
    (r : Outside (G := Q) (block n S x μ p)) (z : Inside (G := Q) (block n S x μ p))
    (W : Configuration (Vertex n) Q)
    (hW : ∀ e, e ∉ controllerSet n x μ p → W e = fullConfig n S x μ p r z e) :
    fullConfig n S x μ p r (fun i => W i.val.val) = W := by
  funext e
  by_cases heS : e ∈ S
  · have heT : e ∉ controllerSet n x μ p := fun h => Finset.disjoint_left.mp hS h heS
    rw [hW e heT]
    simp only [fullConfig, assemble_inside S _ e heS]
  · by_cases heT : e ∈ controllerSet n x μ p
    · have hmem : (⟨e,heS⟩ : {e // e ∉ S}) ∈ block n S x μ p := Finset.mem_subtype.mpr heT
      simp only [fullConfig, assemble_outside S _ e heS,
        assemble_inside (block n S x μ p) _ _ hmem]
    · have hmem : (⟨e,heS⟩ : {e // e ∉ S}) ∉ block n S x μ p :=
        fun h => heT (Finset.mem_subtype.mp h)
      rw [hW e heT]
      simp only [fullConfig, assemble_outside S _ e heS,
        assemble_outside (block n S x μ p) _ _ hmem]

/-- The actual four-link response witness stays in the two-link conditional fiber. -/
theorem fiber_witness (β : ℝ) (hβ : 1 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p))
    (z : Inside (G := Q) (block n (outgoingLinks n x) x μ p)) :
    ∃ w, amplitude β ≤
      |fiberResponse n β (outgoingLinks n x) x μ p r w -
        fiberResponse n β (outgoingLinks n x) x μ p r z| ∧
      |fiberAction n β (outgoingLinks n x) x μ p r w -
        fiberAction n β (outgoingLinks n x) x μ p r z| ≤ 96 := by
  obtain ⟨a,b,ha,hb,hpa,hpb,_,W,hW,hf,hA⟩ := retained_witness n β hβ
    (fullConfig n (outgoingLinks n x) x μ p r z) x μ p hp
  have he := fullConfig_reconstruct n (outgoingLinks n x) x μ p
    (controllers_retained n x μ p) r z W (by
      intro e he
      apply hW e
      · intro heq
        exact he (Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hpa.symm,ha⟩,heq.symm⟩)
      · intro heq
        exact he (Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hpb.symm,hb⟩,heq.symm⟩))
  refine ⟨fun i => W i.val.val,?_,?_⟩
  · simpa only [fiberResponse, he] using hf
  · simpa only [fiberAction_eq, he] using hA

omit [Fact (2 < n)] in
/-- The fiber observable equals the repository's standard retained Wilson source. -/
theorem retained_response_eq (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p))
    (z : Inside (G := Q) (block n (outgoingLinks n x) x μ p)) :
    fiberResponse n β (outgoingLinks n x) x μ p r z =
      WilsonSecondResponseContraction.first n β (outgoingLinks n x)
        (backward n x (transverse μ p),p)
        (assemble (block n (outgoingLinks n x) x μ p) (r,z)) := by
  have h := retainedSource_eq n β (fullConfig n (outgoingLinks n x) x μ p r z) x μ p
  change WilsonSecondResponseContraction.first n β (outgoingLinks n x) _
    (retainedOf n (outgoingLinks n x) (fullConfig n (outgoingLinks n x) x μ p r z)) = _ at h
  rw [retained_full] at h
  exact h.symm

end
end UnifiedTheory.Clay.YangMills.WilsonStarFiber
