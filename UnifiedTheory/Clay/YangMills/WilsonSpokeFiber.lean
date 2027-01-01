/- The actual three-spoke conditional fiber of a retained Wilson law.
Its action is the existing blockAction, including every generated interaction.
The response is the original one-link plaquette response evaluated on this
fiber; later elimination is not asserted to preserve that response. -/
import UnifiedTheory.Clay.YangMills.WilsonSpokeContinuity
import UnifiedTheory.Clay.YangMills.WilsonRetainedBlockContraction
import UnifiedTheory.Clay.YangMills.SU2ProductPatch

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonSpokeFiber
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance WilsonIndependentBlocks
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonStapleSpokes
open WilsonLatticeResponseWitness WilsonWitnessMarginalCost WilsonSpokeContinuity
open WilsonBlockMarginal WilsonRetainedLawComparison SU2PairedResponseWitness
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def block (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4) :
    Finset {e : Edge (Vertex n) // e ∉ S} :=
  (spokeSet n s x μ).subtype (fun e => e ∉ S)

omit [NeZero n] [Fact (1 < n)] in
theorem block_card (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (hS : Disjoint (spokeSet n s x μ) S) : (block n S s x μ).card = 3 := by
  rw [block, Finset.card_subtype]
  have he : (spokeSet n s x μ).filter (fun e => e ∉ S) = spokeSet n s x μ := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact fun hs => Finset.disjoint_left.mp hS he hs
  rw [he, spokeSet_card]

/-- Fill eliminated coordinates with the fixed identity representative. -/
def fullConfig (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) (z : Inside (G := Q) (block n S s x μ)) :
    Configuration (Vertex n) Q := assemble S (assemble (block n S s x μ) (r,z),fun _ => 1)

def fiberAction (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) (z : Inside (G := Q) (block n S s x μ)) : ℝ :=
  WilsonRetainedBlockContraction.blockAction n Q character β 2 S (block n S s x μ) (r,z)

def fiberResponse (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (r : Outside (G := Q) (block n S s x μ))
    (z : Inside (G := Q) (block n S s x μ)) : ℝ :=
  latticeResponse n β s x μ p (fullConfig n S s x μ r z)

omit [NeZero n] [Fact (1 < n)] in
theorem retained_full (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) (z : Inside (G := Q) (block n S s x μ)) :
    retainedOf n S (fullConfig n S s x μ r z) = assemble (block n S s x μ) (r,z) := by
  funext e
  exact assemble_outside S _ e.val e.property

omit [Fact (1 < n)] in
theorem fiberAction_eq (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (r : Outside (G := Q) (block n S s x μ))
    (z : Inside (G := Q) (block n S s x μ)) :
    fiberAction n β S s x μ r z =
      evolvedAction n Q character β 2 S (retainedOf n S (fullConfig n S s x μ r z)) := by
  rw [retained_full]
  rfl

omit [NeZero n] [Fact (1 < n)] in
theorem fullConfig_inside (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) (z : Inside (G := Q) (block n S s x μ))
    (i : {e // e ∈ block n S s x μ}) : fullConfig n S s x μ r z i.val.val = z i := by
  simp only [fullConfig, assemble_outside S _ i.val.val i.val.property,
    assemble_inside (block n S s x μ) _ i.val i.property]

omit [NeZero n] [Fact (1 < n)] in
theorem fullConfig_coordinate (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) (z w : Inside (G := Q) (block n S s x μ))
    (i : {e // e ∈ block n S s x μ}) (hzw : ∀ j, j ≠ i → z j = w j)
    (e : Edge (Vertex n)) (he : e ≠ i.val.val) :
    fullConfig n S s x μ r z e = fullConfig n S s x μ r w e := by
  by_cases heS : e ∈ S
  · simp only [fullConfig, assemble_inside S _ e heS]
  · simp only [fullConfig, assemble_outside S _ e heS]
    by_cases heT : (⟨e,heS⟩ : {e // e ∉ S}) ∈ block n S s x μ
    · simp only [assemble_inside (block n S s x μ) _ _ heT]
      exact hzw ⟨⟨e,heS⟩,heT⟩ (fun h => he (congrArg (fun j => j.val.val) h))
    · simp only [assemble_outside (block n S s x μ) _ _ heT]

omit [Fact (1 < n)] in
theorem fiberAction_continuous (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool)
    (x : Vertex n) (μ : Fin 4) (r : Outside (G := Q) (block n S s x μ)) :
    Continuous (fiberAction n β S s x μ r) :=
  (WilsonRetainedBlockContraction.blockAction_continuous n Q character character_continuous β 2 S
    (block n S s x μ)).comp (continuous_const.prodMk continuous_id)

theorem fiberAction_coordinate (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool)
    (x : Vertex n) (μ : Fin 4) (r : Outside (G := Q) (block n S s x μ)) :
    SU2ProductPatch.CoordinateBound (fiberAction n β S s x μ r) (12*|β|) := by
  intro i z w hzw
  have h := WilsonRetainedSmallRotation.evolvedAction_chord n β S i.val
    (assemble (block n S s x μ) (r,z)) (assemble (block n S s x μ) (r,w)) (by
      intro j hj
      by_cases hjT : j ∈ block n S s x μ
      · simp only [assemble_inside (block n S s x μ) _ j hjT]
        exact hzw ⟨j,hjT⟩ (fun he => hj (congrArg Subtype.val he))
      · simp only [assemble_outside (block n S s x μ) _ j hjT])
  simpa only [assemble_inside (block n S s x μ) _ i.val i.property] using h

omit [NeZero n] in
theorem fiberResponse_coordinate (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Edge (Vertex n)))
    (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n S s x μ)) :
    SU2ProductPatch.CoordinateBound (fiberResponse n β S s x μ p r) (4*β) := by
  intro i z w hzw
  have hi : i.val.val ∈ spokeSet n s x μ := Finset.mem_subtype.mp i.property
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
  have h := response_coordinate_chord n β hβ s
    (fullConfig n S s x μ r w) (fullConfig n S s x μ r z) x μ p a hp ha (by
      intro e he'
      exact fullConfig_coordinate n S s x μ r z w i hzw e (by simpa only [← he] using he'))
  rw [he, fullConfig_inside, fullConfig_inside] at h
  exact h

theorem fiberResponse_continuous (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Edge (Vertex n)))
    (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n S s x μ)) :
    Continuous (fiberResponse n β S s x μ p r) :=
  SU2ProductPatch.continuous_of_coordinate _ (4*β) (by positivity)
    (fiberResponse_coordinate n β hβ S s x μ p hp r)

omit [NeZero n] [Fact (1 < n)] in
/-- Every configuration in the same three-link fiber is reconstructed exactly. -/
theorem fullConfig_reconstruct (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (hS : Disjoint (spokeSet n s x μ) S)
    (r : Outside (G := Q) (block n S s x μ)) (z : Inside (G := Q) (block n S s x μ))
    (W : Configuration (Vertex n) Q)
    (hW : ∀ e, e ∉ spokeSet n s x μ → W e = fullConfig n S s x μ r z e) :
    fullConfig n S s x μ r (fun i => W i.val.val) = W := by
  funext e
  by_cases heS : e ∈ S
  · have heT : e ∉ spokeSet n s x μ := fun h => Finset.disjoint_left.mp hS h heS
    rw [hW e heT]
    simp only [fullConfig, assemble_inside S _ e heS]
  · by_cases heT : e ∈ spokeSet n s x μ
    · have hmem : (⟨e,heS⟩ : {e // e ∉ S}) ∈ block n S s x μ := Finset.mem_subtype.mpr heT
      simp only [fullConfig, assemble_outside S _ e heS,
        assemble_inside (block n S s x μ) _ _ hmem]
    · have hmem : (⟨e,heS⟩ : {e // e ∉ S}) ∉ block n S s x μ :=
        fun h => heT (Finset.mem_subtype.mp h)
      rw [hW e heT]
      simp only [fullConfig, assemble_outside S _ e heS,
        assemble_outside (block n S s x μ) _ _ hmem]

/-- The earlier all-configuration witness lies in this actual conditional fiber. -/
theorem fiber_witness (β : ℝ) (hβ : 1 ≤ β) (S : Finset (Edge (Vertex n)))
    (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (hS : Disjoint (spokeSet n s x μ) S) (r : Outside (G := Q) (block n S s x μ))
    (z : Inside (G := Q) (block n S s x μ)) :
    ∃ w, amplitude β ≤ |fiberResponse n β S s x μ p r w-fiberResponse n β S s x μ p r z| ∧
      |fiberAction n β S s x μ r w-fiberAction n β S s x μ r z| ≤ 48 := by
  obtain ⟨W,hpath,hf,hA⟩ := evolved_witness n β hβ s x μ p hp S hS
    (fullConfig n S s x μ r z)
  have he := fullConfig_reconstruct n S s x μ hS r z W
    (short_path_outside_spokeSet n s x μ (scale β) _ W hpath)
  refine ⟨fun i => W i.val.val,?_,?_⟩
  · simpa only [fiberResponse, he] using hf
  · simpa only [fiberAction_eq, he] using hA

end
end UnifiedTheory.Clay.YangMills.WilsonSpokeFiber
