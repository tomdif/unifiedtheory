/- Exact normalized Wilson plaquette response after integrating the four
outgoing links at a vertex. Its boundary-link changes are identified with
external-field changes in the proved coupled quaternion model. -/
import UnifiedTheory.Clay.YangMills.WilsonStarBoundaryTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarResponse
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonIndependentBlocks SingleLinkWilsonOscillation WilsonSingleLinkStaples
open WilsonOutgoingStarModel WilsonMiddleBoundary WilsonStarBoundaryTransport
open WilsonStapleSpokes (transverse_ne transverse_injective)
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def neighborMeasure (μ : Fin 4) : Measure (Neighbors μ) :=
  Measure.pi (fun _ => SU2HaarTilt.haar)

instance neighborMeasure_probability (μ : Fin 4) :
    IsProbabilityMeasure (neighborMeasure μ) := by unfold neighborMeasure; infer_instance

def jointAction (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (z : Neighbors μ × Q) : ℝ :=
  WilsonBlockIntegration.action n Q character β 2 (full n U x μ z)

def jointTarget (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (z : Neighbors μ × Q) : ℝ :=
  plaquetteTerm n Q character 2 (full n U x μ z) (backward n x (transverse μ p), p)

/-- A literal four-link Wilson conditional integral, in three-plus-one
product Haar coordinates. No assumed action or source dictionary occurs here. -/
def response (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (p : Plane) : ℝ :=
  ∫ z, jointTarget n U x μ p z
    ∂CompactGibbsContinuity.law ((neighborMeasure μ).prod SU2HaarTilt.haar)
      (jointAction n β U x μ)

def modelResponse (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (H : ℍ) : ℝ :=
  SU2CoupledResponseWitness.response (neighborMeasure μ) β (outerAction n β U x μ)
    (neighborField n U x μ) (backwardStaple n Q U x μ (transverse μ p)) H

omit [Fact (2 < n)] in
theorem jointAction_continuous (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) : Continuous (jointAction n β U x μ) :=
  (continuous_orientedWilsonAction (Vertex n) Q character character_continuous
    (base n) (loops n) β 2).comp (full_continuous n U x μ)

theorem response_eq_model (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    response n β U x μ p = modelResponse n β U x μ p (field n U x μ) := by
  let ν := SU2CoupledMeanTaylor.law (neighborMeasure μ) β (outerAction n β U x μ)
    (neighborField n U x μ) (field n U x μ)
  let B : ℍ := backwardStaple n Q U x μ (transverse μ p)
  letI : IsProbabilityMeasure ν := SU2CoupledMeanTaylor.law_probability (neighborMeasure μ) β
    (outerAction n β U x μ) (neighborField n U x μ)
    (outerAction_continuous n β U x μ) (neighborField_continuous n U x μ) _
  have hAct : jointAction n β U x μ = SU2TiltMixtureVariance.action β (outerAction n β U x μ)
      (fun y => neighborField n U x μ y + field n U x μ) := funext (action_eq n β U x μ)
  have hTar : jointTarget n U x μ p =
      (fun z => 2 - 2 * SU2TiltMixtureVariance.probe B z) := funext (target_eq n U x μ p hp)
  unfold response
  rw [hAct, hTar]
  change (∫ z, (2 : ℝ) - 2 * SU2TiltMixtureVariance.probe B z ∂ν) =
    2 - 2 * (∫ z, SU2TiltMixtureVariance.probe B z ∂ν)
  have hi : Integrable (SU2TiltMixtureVariance.probe B) ν :=
    (SU2TiltMixtureVariance.probe_continuous B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const 2) (hi.const_mul 2), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The source of the scalar shift is arbitrary; normalization cancels it
exactly for every external central field, not just the physical starting one. -/
theorem model_law_change (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (a : Plane) (ha : a ∈ planes μ) (q : Q) (H : ℍ) :
    SU2CoupledMeanTaylor.law (neighborMeasure μ) β
      (outerAction n β (change n U x μ (transverse μ a) q) x μ)
      (neighborField n (change n U x μ (transverse μ a) q) x μ) H =
    SU2CoupledMeanTaylor.law (neighborMeasure μ) β (outerAction n β U x μ)
      (neighborField n U x μ) H := by
  unfold SU2CoupledMeanTaylor.law
  have he : SU2TiltMixtureVariance.action β
      (outerAction n β (change n U x μ (transverse μ a) q) x μ)
      (fun y => neighborField n (change n U x μ (transverse μ a) q) x μ y + H) =
      (fun z => actionShift n β U x μ (transverse μ a) q +
        SU2TiltMixtureVariance.action β (outerAction n β U x μ)
          (fun y => neighborField n U x μ y + H) z) := by
    funext z
    unfold SU2TiltMixtureVariance.action
    rw [outerAction_change n β U x μ a ha q,
      neighborField_change n U x μ _ (transverse_ne μ a ha) q]
    ring
  rw [he]
  exact GibbsConstantShift.law_const_add _ _
    (SU2TiltMixtureVariance.action_continuous β _ _ (outerAction_continuous n β U x μ)
      ((neighborField_continuous n U x μ).add continuous_const)) _

theorem modelResponse_change (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p a : Plane) (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hpa : p ≠ a)
    (q : Q) (H : ℍ) :
    modelResponse n β (change n U x μ (transverse μ a) q) x μ p H =
      modelResponse n β U x μ p H := by
  have ht : transverse μ p ≠ transverse μ a :=
    fun h => hpa (transverse_injective μ p a hp ha h)
  unfold modelResponse SU2CoupledResponseWitness.response SU2CoupledMeanTaylor.mean
  rw [backward_change n U x μ _ _ (transverse_ne μ p hp) q, if_neg ht,
    model_law_change n β U x μ a ha q H]

theorem response_change (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p a : Plane) (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hpa : p ≠ a)
    (q : Q) :
    response n β (change n U x μ (transverse μ a) q) x μ p =
      modelResponse n β U x μ p (field n U x μ +
        ((q : ℍ) - (backwardStaple n Q U x μ (transverse μ a) : ℍ))) := by
  rw [response_eq_model n β _ x μ p hp,
    modelResponse_change n β U x μ p a hp ha hpa q,
    field_change n U x μ a ha q]

theorem response_two_changes (β : ℝ) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p a b : Plane) (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hb : b ∈ planes μ)
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (q r : Q) :
    response n β (change n (change n U x μ (transverse μ a) q) x μ (transverse μ b) r) x μ p =
      modelResponse n β U x μ p (field n U x μ +
        (((q : ℍ) - (backwardStaple n Q U x μ (transverse μ a) : ℍ)) +
          ((r : ℍ) - (backwardStaple n Q U x μ (transverse μ b) : ℍ)))) := by
  have ht : transverse μ b ≠ transverse μ a :=
    fun h => hab (transverse_injective μ b a hb ha h).symm
  rw [response_change n β _ x μ p b hp hb hpb r,
    modelResponse_change n β U x μ p a hp ha hpa q,
    field_change n U x μ a ha q,
    backward_change n U x μ _ _ (transverse_ne μ b hb) q, if_neg ht, add_assoc]

/-- The polynomial response signal is now realized by two actual boundary
links, after the four outgoing links have been integrated jointly. -/
theorem two_link_witness (β : ℝ) (hβ : 1 ≤ β) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (p a b : Plane)
    (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hb : b ∈ planes μ)
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ∃ q r : Q,
      ‖(q : ℍ) - (backwardStaple n Q U x μ (transverse μ a) : ℍ)‖ ≤
        4 * SU2PairedResponseWitness.scale β ∧
      ‖(r : ℍ) - (backwardStaple n Q U x μ (transverse μ b) : ℍ)‖ ≤
        4 * SU2PairedResponseWitness.scale β ∧
      SU2TwoResponseWitness.amplitude β ≤
        |response n β (change n (change n U x μ (transverse μ a) q) x μ (transverse μ b) r)
          x μ p - response n β U x μ p| := by
  obtain ⟨q, r, hq, hr, hf⟩ := SU2CoupledResponseWitness.unit_response_witness
    (neighborMeasure μ) β (outerAction n β U x μ) (neighborField n U x μ)
    (outerAction_continuous n β U x μ) (neighborField_continuous n U x μ) hβ (field n U x μ)
    (backwardStaple n Q U x μ (transverse μ p))
    (backwardStaple n Q U x μ (transverse μ a))
    (backwardStaple n Q U x μ (transverse μ b)) (field_bound n U x μ)
  refine ⟨q, r, hq, hr, ?_⟩
  rw [response_two_changes n β U x μ p a b hp ha hb hpa hpb hab q r,
    response_eq_model n β U x μ p hp]
  exact hf

end
end UnifiedTheory.Clay.YangMills.WilsonStarResponse
