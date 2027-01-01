/- Exact interacting four-outgoing-link Wilson model, split into three
neighbor coordinates and one central quaternion. The forward staple field
depends on the neighbors and the backward field is fixed by the exterior. -/
import UnifiedTheory.Clay.YangMills.SU2CoupledResponseWitness
import UnifiedTheory.Clay.YangMills.WilsonStapleSpokes

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonOutgoingStarModel
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 PeriodicTimeReflection
open WilsonUniformVariance WilsonIndependentBlocks SingleLinkWilsonOscillation
open WilsonSingleLinkStaples WilsonStapleSpokes SU2WilsonAlignedRealization
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

abbrev Neighbors (μ : Fin 4) := SingleCoordinateProduct.Outside (G := Q) μ

def outgoing (U : Configuration (Vertex n) Q) (x : Vertex n) (v : Fin 4 → Q) :
    Configuration (Vertex n) Q :=
  fun e => if (edgeCoord n e).1 = x then v (edgeCoord n e).2 else U e

def full (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (z : Neighbors μ × Q) : Configuration (Vertex n) Q :=
  outgoing n U x (SingleCoordinateProduct.assemble μ z)

def neighbors (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) : Configuration (Vertex n) Q := full n U x μ (y, 1)

omit [NeZero n] [Fact (1 < n)] in
theorem outgoing_selected (U : Configuration (Vertex n) Q) (x : Vertex n) (v : Fin 4 → Q)
    (κ : Fin 4) : linkValue n Q (outgoing n U x v) x κ = v κ := by
  change outgoing n U x v (selectedLink n x κ) = v κ
  change (if x = x then v κ else U (selectedLink n x κ)) = v κ
  rw [if_pos rfl]

omit [NeZero n] [Fact (1 < n)] in
theorem outgoing_other (U : Configuration (Vertex n) Q) (x : Vertex n) (v : Fin 4 → Q)
    (y : Vertex n) (κ : Fin 4) (h : y ≠ x) :
    linkValue n Q (outgoing n U x v) y κ = linkValue n Q U y κ := by
  change outgoing n U x v (selectedLink n y κ) = U (selectedLink n y κ)
  change (if y = x then v κ else U (selectedLink n y κ)) = U (selectedLink n y κ)
  rw [if_neg h]

omit [NeZero n] [Fact (1 < n)] in
theorem full_central (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (z : Neighbors μ × Q) : linkValue n Q (full n U x μ z) x μ = z.2 := by
  rw [full, outgoing_selected, SingleCoordinateProduct.assemble_self]

omit [NeZero n] [Fact (1 < n)] in
theorem full_neighbor (U : Configuration (Vertex n) Q) (x : Vertex n) (μ κ : Fin 4)
    (hκ : κ ≠ μ) (z : Neighbors μ × Q) :
    linkValue n Q (full n U x μ z) x κ = z.1 ⟨κ, hκ⟩ := by
  rw [full, outgoing_selected, SingleCoordinateProduct.assemble_other μ κ hκ]

omit [NeZero n] [Fact (1 < n)] in
theorem full_continuous (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) :
    Continuous (full n U x μ) := by
  apply continuous_pi
  intro e
  unfold full outgoing
  by_cases h : (edgeCoord n e).1 = x
  · simpa only [if_pos h] using
      (continuous_apply (edgeCoord n e).2).comp (SingleCoordinateProduct.assemble_continuous μ)
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : Neighbors μ × Q => U e))

omit [NeZero n] [Fact (1 < n)] in
theorem neighbors_continuous (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) :
    Continuous (neighbors n U x μ) :=
  (full_continuous n U x μ).comp (continuous_id.prodMk continuous_const)

omit [NeZero n] [Fact (1 < n)] in
theorem full_eq_replace (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) (q : Q) :
    full n U x μ (y, q) = replaceLink n Q (neighbors n U x μ y) x μ q := by
  funext e
  have he := selected_edgeCoord n e
  rw [← he]
  change linkValue n Q (full n U x μ (y, q)) (edgeCoord n e).1 (edgeCoord n e).2 =
    linkValue n Q (replaceLink n Q (neighbors n U x μ y) x μ q)
      (edgeCoord n e).1 (edgeCoord n e).2
  by_cases hx : (edgeCoord n e).1 = x
  · rw [hx]
    by_cases hμ : (edgeCoord n e).2 = μ
    · rw [hμ, full_central]
      exact (link_replace_self n Q _ x μ q).symm
    · rw [full_neighbor n U x μ _ hμ,
        link_replace_other n Q (neighbors n U x μ y) x x μ _ q (fun h => hμ (congrArg Prod.snd h))]
      exact (full_neighbor n U x μ _ hμ (y, 1)).symm
  · rw [full, outgoing_other n U x _ _ _ hx]
    exact ((link_replace_other n Q (neighbors n U x μ y) x (edgeCoord n e).1
      μ (edgeCoord n e).2 q (fun h => hx (congrArg Prod.fst h))).trans
        (outgoing_other n U x _ _ _ hx)).symm

omit [NeZero n] in
theorem backward_full (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4)
    (hμν : μ ≠ ν) (z : Neighbors μ × Q) :
    backwardStaple n Q (full n U x μ z) x μ ν = backwardStaple n Q U x μ ν := by
  unfold backwardStaple full
  rw [outgoing_other n U x _ _ _ (backward_ne n x ν),
    outgoing_other n U x _ _ _ (backward_ne n x ν),
    outgoing_other n U x _ _ _ (step_backward_ne n x μ ν hμν)]

def field (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) : ℍ :=
  ∑ p ∈ planes μ, (backwardStaple n Q U x μ (transverse μ p) : ℍ)

def neighborField (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) : ℍ :=
  ∑ p ∈ planes μ, (forwardStaple n Q (neighbors n U x μ y) x μ (transverse μ p) : ℍ)

def outerAction (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) : ℝ :=
  β * sourceConstant n (neighbors n U x μ y) x μ (fun _ => 1)

omit [NeZero n] in
theorem stapleSum_split (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) :
    stapleSum n (neighbors n U x μ y) x μ = neighborField n U x μ y + field n U x μ := by
  rw [stapleSum_eq_planes_sum, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [neighbors, backward_full n U x μ _ (transverse_ne μ p hp)]

/-- The actual Wilson action has exactly the coupled-model form. -/
theorem action_eq (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (z : Neighbors μ × Q) :
    WilsonBlockIntegration.action n Q character β 2 (full n U x μ z) =
      SU2TiltMixtureVariance.action β (outerAction n β U x μ)
        (fun y => neighborField n U x μ y + field n U x μ) z := by
  rw [full_eq_replace]
  change orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 _ = _
  rw [action_replace, stapleSum_split]
  rfl

omit [NeZero n] in
theorem field_bound (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (y : Neighbors μ) : ‖neighborField n U x μ y + field n U x μ‖ ≤ 6 := by
  rw [← stapleSum_split]
  exact stapleSum_norm_le_six n _ x μ

omit [NeZero n] [Fact (1 < n)] in
theorem neighborField_continuous (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) :
    Continuous (neighborField n U x μ) := by
  unfold neighborField
  apply continuous_finset_sum
  intro p _
  have hc := neighbors_continuous n U x μ
  unfold forwardStaple linkValue RegulatedGauge.link
  fun_prop

theorem outerAction_eq (β : ℝ) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (y : Neighbors μ) : outerAction n β U x μ y =
      WilsonBlockIntegration.action n Q character β 2 (full n U x μ (y, 1)) +
      2 * β * ⟪(1 : ℍ), neighborField n U x μ y + field n U x μ⟫ := by
  have h := action_eq n β U x μ (y, 1)
  change _ = outerAction n β U x μ y -
    2 * β * ⟪(1 : ℍ), neighborField n U x μ y + field n U x μ⟫ at h
  linarith

theorem outerAction_continuous (β : ℝ) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) : Continuous (outerAction n β U x μ) := by
  rw [show outerAction n β U x μ = _ from funext (outerAction_eq n β U x μ)]
  apply Continuous.add
  · exact (continuous_orientedWilsonAction (Vertex n) Q character character_continuous
      (base n) (loops n) β 2).comp (neighbors_continuous n U x μ)
  · exact continuous_const.mul
      (continuous_const.inner ((neighborField_continuous n U x μ).add continuous_const))

omit [NeZero n] in
/-- A backward target plaquette retains a fixed unit probe throughout the
four-link integration. Its other three links are all outside this star. -/
theorem target_eq (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) (z : Neighbors μ × Q) :
    plaquetteTerm n Q character 2 (full n U x μ z) (backward n x (transverse μ p), p) =
      2 - 2 * ⟪(z.2 : ℍ), (backwardStaple n Q U x μ (transverse μ p) : ℍ)⟫ := by
  rw [full_eq_replace, plaquetteTerm_replace n _ x μ z.2 _
    ((mem_affected_iff n x μ _).mpr ⟨hp, Or.inr rfl⟩)]
  rw [staple, if_neg (backward_ne n x _), neighbors,
    backward_full n U x μ _ (transverse_ne μ p hp)]

end
end UnifiedTheory.Clay.YangMills.WilsonOutgoingStarModel
