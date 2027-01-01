/- Actual boundary-link transport of the coupled outgoing-star model.
The neighbor field is unchanged, the external field changes by exactly one
unit staple, and the entire outer action changes by a scalar constant. -/
import UnifiedTheory.Clay.YangMills.WilsonMiddleBoundary
import UnifiedTheory.Clay.YangMills.WilsonOutgoingStarModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarBoundaryTransport
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection WilsonUniformVariance
open WilsonIndependentBlocks SingleLinkWilsonOscillation WilsonSingleLinkStaples
open WilsonOutgoingStarModel WilsonMiddleBoundary
open WilsonStapleSpokes (transverse_ne transverse_injective)
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

omit [NeZero n] in
theorem replacement_outgoing (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (v : Fin 4 → Q) (q : Q) :
    replacement n (outgoing n U x v) x μ ν q = replacement n U x μ ν q := by
  unfold replacement
  rw [outgoing_other n U x v _ _ (backward_ne n x ν),
    outgoing_other n U x v _ _ (SU2WilsonAlignedRealization.step_backward_ne n x μ ν hμν)]

omit [NeZero n] in
theorem outgoing_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (v : Fin 4 → Q) (q : Q) :
    outgoing n (change n U x μ ν q) x v = change n (outgoing n U x v) x μ ν q := by
  unfold change
  rw [replacement_outgoing n U x μ ν hμν v q]
  funext e
  by_cases he : e = selectedLink n (backward n x ν) μ
  · subst e
    change (if backward n x ν = x then _ else _) = _
    rw [if_neg (backward_ne n x ν)]
    simp only [replaceLink, Function.update_self]
  · simp only [outgoing, replaceLink, Function.update_of_ne he]

omit [NeZero n] in
theorem neighbors_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (y : Neighbors μ) (q : Q) :
    neighbors n (change n U x μ ν q) x μ y = change n (neighbors n U x μ y) x μ ν q :=
  outgoing_change n U x μ ν hμν _ q

omit [NeZero n] in
theorem neighborField_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    neighborField n (change n U x μ ν q) x μ = neighborField n U x μ := by
  funext y
  unfold neighborField
  rw [neighbors_change n U x μ ν hμν y q]
  apply Finset.sum_congr rfl
  intro p hp
  rw [forward_change n _ x μ ν _ (transverse_ne μ p hp) q]

omit [NeZero n] in
theorem field_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (q : Q) :
    field n (change n U x μ (transverse μ p) q) x μ = field n U x μ +
      ((q : ℍ) - (backwardStaple n Q U x μ (transverse μ p) : ℍ)) := by
  let y : Neighbors μ := fun _ => 1
  have hs := stapleSum_split n (change n U x μ (transverse μ p) q) x μ y
  rw [neighbors_change n U x μ _ (transverse_ne μ p hp) y q,
    stapleSum_change n (neighbors n U x μ y) x μ p hp q,
    stapleSum_split, neighborField_change n U x μ _ (transverse_ne μ p hp) q,
    neighbors, backward_full n U x μ _ (transverse_ne μ p hp)] at hs
  exact add_left_cancel (hs.symm.trans (by module))

theorem neighbors_same_on_middle_star (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (y z : Neighbors μ) (e : Edge (Vertex n))
    (he : e ∈ WilsonInducedSupport.star n (selectedLink n (backward n x ν) μ)) :
    neighbors n U x μ y e = neighbors n U x μ z e := by
  by_cases hx : (edgeCoord n e).1 = x
  · have hκ : (edgeCoord n e).2 = μ := by
      by_contra h
      have hh := middle_star_excludes n x μ ν (edgeCoord n e).2 hμν h
      have hid : selectedLink n x (edgeCoord n e).2 = e := by
        rw [← hx]
        exact selected_edgeCoord n e
      exact hh (hid.symm ▸ he)
    simp only [neighbors, full, outgoing, if_pos hx, hκ, SingleCoordinateProduct.assemble_self]
  · simp only [neighbors, full, outgoing, if_neg hx]

theorem action_increment_neighbors (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (y z : Neighbors μ) (q : Q) :
    WilsonBlockIntegration.action n Q character β 2 (neighbors n (change n U x μ ν q) x μ y) -
      WilsonBlockIntegration.action n Q character β 2 (neighbors n U x μ y) =
    WilsonBlockIntegration.action n Q character β 2 (neighbors n (change n U x μ ν q) x μ z) -
      WilsonBlockIntegration.action n Q character β 2 (neighbors n U x μ z) := by
  rw [neighbors_change n U x μ ν hμν y q, neighbors_change n U x μ ν hμν z q]
  unfold change
  rw [show replacement n (neighbors n U x μ y) x μ ν q = replacement n U x μ ν q from
      replacement_outgoing n U x μ ν hμν _ q,
    show replacement n (neighbors n U x μ z) x μ ν q = replacement n U x μ ν q from
      replacement_outgoing n U x μ ν hμν _ q]
  apply WilsonInducedSupport.action_increment_dependsOn
  intro e he
  exact neighbors_same_on_middle_star n U x μ ν hμν y z e he

def actionShift (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) : ℝ :=
  outerAction n β (change n U x μ ν q) x μ (fun _ => 1) -
    outerAction n β U x μ (fun _ => 1)

/-- All interaction changes outside the central field collapse to one
scalar, independent of every integrated neighbor coordinate. -/
theorem outerAction_change (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (q : Q) (y : Neighbors μ) :
    outerAction n β (change n U x μ (transverse μ p) q) x μ y =
      actionShift n β U x μ (transverse μ p) q + outerAction n β U x μ y := by
  have h := action_increment_neighbors n β U x μ _ (transverse_ne μ p hp) y (fun _ => 1) q
  have hf := field_change n U x μ p hp q
  have hs := neighborField_change n U x μ _ (transverse_ne μ p hp) q
  unfold actionShift
  rw [outerAction_eq, outerAction_eq, outerAction_eq, outerAction_eq, hf, hs]
  simp only [inner_add_right, inner_sub_right]
  change _ = _ at h
  dsimp only [neighbors] at h
  linarith

end
end UnifiedTheory.Clay.YangMills.WilsonStarBoundaryTransport
