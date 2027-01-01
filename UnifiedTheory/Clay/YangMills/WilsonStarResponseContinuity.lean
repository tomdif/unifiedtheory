/- Local continuity of the actual four-link retained response in each of
its two non-target middle boundary links. These bounds preserve a pointwise
witness on Haar neighborhoods under the evolved conditional law. -/
import UnifiedTheory.Clay.YangMills.WilsonStarWitnessCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarResponseContinuity
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection WilsonUniformVariance
open WilsonSingleLinkStaples WilsonMiddleBoundary WilsonStarResponse
open WilsonOutgoingStarModel WilsonStarConditionalBridge SingleLinkWilsonOscillation
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def adjustedStaple (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) : Q :=
  (linkValue n Q U (backward n x ν) ν)⁻¹ * v *
    linkValue n Q U (step n (backward n x ν) μ) ν

omit [NeZero n] [Fact (2 < n)] in
theorem replacement_adjusted (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) : replacement n U x μ ν (adjustedStaple n U x μ ν v) = v := by
  unfold replacement adjustedStaple
  group

omit [NeZero n] [Fact (2 < n)] in
theorem adjusted_chord (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) :
    ‖(adjustedStaple n U x μ ν v : ℍ) - (backwardStaple n Q U x μ ν : ℍ)‖ =
      ‖(v : ℍ) - (linkValue n Q U (backward n x ν) μ : ℍ)‖ := by
  rw [← replacement_chord, replacement_adjusted]

theorem model_lipschitz (β : ℝ) (hβ : 0 ≤ β) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (H H' : ℍ) :
    |modelResponse n β U x μ p H' - modelResponse n β U x μ p H| ≤ 4 * β * ‖H' - H‖ := by
  have h := SU2CoupledMeanTaylor.mean_difference (neighborMeasure μ) β (outerAction n β U x μ)
    (neighborField n U x μ) (outerAction_continuous n β U x μ)
    (neighborField_continuous n U x μ) hβ H H'
    (backwardStaple n Q U x μ (transverse μ p))
  rw [CStarRing.norm_of_mem_unitary (backwardStaple n Q U x μ (transverse μ p)).property,
    mul_one] at h
  have he : modelResponse n β U x μ p H' - modelResponse n β U x μ p H =
      -2 * (SU2CoupledMeanTaylor.mean (neighborMeasure μ) β (outerAction n β U x μ)
        (neighborField n U x μ) H' (backwardStaple n Q U x μ (transverse μ p)) -
        SU2CoupledMeanTaylor.mean (neighborMeasure μ) β (outerAction n β U x μ)
          (neighborField n U x μ) H (backwardStaple n Q U x μ (transverse μ p))) := by
    unfold modelResponse SU2CoupledResponseWitness.response
    ring
  rw [he, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem response_replace_chord (β : ℝ) (hβ : 0 ≤ β) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (p a : Plane)
    (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hpa : p ≠ a) (v : Q) :
    |response n β (replaceLink n Q U (backward n x (transverse μ a)) μ v) x μ p -
      response n β U x μ p| ≤
      4 * β * ‖(v : ℍ) - (linkValue n Q U (backward n x (transverse μ a)) μ : ℍ)‖ := by
  have he : replaceLink n Q U (backward n x (transverse μ a)) μ v =
      change n U x μ (transverse μ a) (adjustedStaple n U x μ (transverse μ a) v) := by
    rw [change, replacement_adjusted]
  rw [he, response_change n β U x μ p a hp ha hpa, response_eq_model n β U x μ p hp]
  have h := model_lipschitz n β hβ U x μ p (field n U x μ)
    (field n U x μ + ((adjustedStaple n U x μ (transverse μ a) v : ℍ) -
      (backwardStaple n Q U x μ (transverse μ a) : ℍ)))
  rwa [add_sub_cancel_left, adjusted_chord] at h

theorem response_coordinate_chord (β : ℝ) (hβ : 0 ≤ β)
    (U W : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) (p a : Plane)
    (hp : p ∈ planes μ) (ha : a ∈ planes μ) (hpa : p ≠ a)
    (hUW : ∀ e, e ≠ selectedLink n (backward n x (transverse μ a)) μ → W e = U e) :
    |response n β W x μ p - response n β U x μ p| ≤
      4 * β * ‖(W (selectedLink n (backward n x (transverse μ a)) μ) : ℍ) -
        (U (selectedLink n (backward n x (transverse μ a)) μ) : ℍ)‖ := by
  have he : W = replaceLink n Q U (backward n x (transverse μ a)) μ
      (W (selectedLink n (backward n x (transverse μ a)) μ)) := by
    funext e
    by_cases h : e = selectedLink n (backward n x (transverse μ a)) μ
    · subst e
      simp [replaceLink]
    · simpa only [replaceLink, Function.update_of_ne h] using hUW e h
  nth_rw 1 [he]
  exact response_replace_chord n β hβ U x μ p a hp ha hpa _

omit [Fact (2 < n)] in
theorem response_continuous (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Continuous (fun U : Configuration (Vertex n) Q => response n β U x μ p) := by
  have he := funext (fun U => retainedSource_eq n β U x μ p)
  rw [← he]
  apply (WilsonCrossCovariance.retainedSource_continuous n Q character character_continuous β 2
    (outgoingLinks n x) _).comp
  exact continuous_pi (fun e => continuous_apply e.val)

end
end UnifiedTheory.Clay.YangMills.WilsonStarResponseContinuity
