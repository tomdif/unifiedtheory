/- Two-staple response detection survives integration over coupled compact
neighbors. The analytic bounds are proved for the joint Gibbs integral.
Applying this to a later Wilson elimination still requires an exact boundary
dictionary: the proposed two link changes must enter only the external field. -/
import UnifiedTheory.Clay.YangMills.SU2CoupledMeanTaylor
import UnifiedTheory.Clay.YangMills.SU2TwoResponseWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2CoupledResponseWitness
noncomputable section
open MeasureTheory SU2QuaternionEquivalence SU2CoupledMeanTaylor
open SU2PairedResponseWitness
  (gradientFloor scale constants_positive scale_conditions unit_realization)
open scoped Quaternion RealInnerProductSpace

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (β : ℝ) (C : Y → ℝ) (S : Y → ℍ)

def response (B H : ℍ) : ℝ := 2 - 2 * mean μ β C S H B

theorem response_taylor (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β)
    (H B : ℍ) (hB : ‖B‖ = 1) :
    QuaternionResponseWitness.TaylorAt (response μ β C S B) H
      ((-2 : ℝ) • gradient μ β C S H B) (24 * β^2) := by
  intro D
  have h := gradient_taylor μ β C S hC hS hβ H B D
  rw [hB, mul_one] at h
  have he : response μ β C S B (H + D) - response μ β C S B H -
      ⟪(-2 : ℝ) • gradient μ β C S H B, D⟫ =
      -2 * (mean μ β C S (H + D) B - mean μ β C S H B - ⟪gradient μ β C S H B, D⟫) := by
    rw [real_inner_smul_left]
    unfold response
    ring
  rw [he, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

variable [SecondCountableTopology Y]

theorem response_gradient_lower (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β)
    (H B : ℍ) (hSix : ∀ y, ‖S y + H‖ ≤ 6) (hB : ‖B‖ = 1) :
    gradientFloor β ≤ ‖(-2 : ℝ) • gradient μ β C S H B‖ := by
  have h := gradient_norm_lower μ β C S hC hS hβ H B hSix hB
  rw [norm_smul, Real.norm_eq_abs]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gradientFloor
  calc
    _ = 2 * (2 * β * SU2CovarianceEllipticity.floorConstant / (1 + 12 * β)^2) := by ring
    _ ≤ _ := by linarith

/-- The same explicit inverse-tenth-power signal holds with arbitrarily
coupled neighbors. Only the central conditional field is bounded by six. -/
theorem mean_response_witness (hC : Continuous C) (hS : Continuous S) (hβ : 1 ≤ β)
    (H B V U : ℍ) (hSix : ∀ y, ‖S y + H‖ ≤ 6)
    (hB : ‖B‖ = 1) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1) :
    ∃ Z W : ℍ, ‖Z‖ = 1 ∧ ‖W‖ = 1 ∧
      ‖Z - V‖ ≤ 4 * scale β ∧ ‖W - U‖ ≤ 4 * scale β ∧
      SU2TwoResponseWitness.amplitude β ≤
        |response μ β C S B (H + ((Z - V) + (W - U))) - response μ β C S B H| := by
  have hb : 0 < β := by linarith
  have hc := scale_conditions β hβ
  have h := QuaternionTwoResponseWitness.exists_witness (response μ β C S B) H
    ((-2 : ℝ) • gradient μ β C S H B) V U hV hU (24 * β^2) (gradientFloor β) (scale β)
    (response_taylor μ β C S hC hS hb.le H B hB) (by positivity)
    (constants_positive β hb).1 (response_gradient_lower μ β C S hC hS hb.le H B hSix hB)
    hc.1 hc.2.1 hc.2.2.le
  simpa only [SU2TwoResponseWitness.amplitude_identity β hb] using h

theorem unit_response_witness (hC : Continuous C) (hS : Continuous S) (hβ : 1 ≤ β)
    (H : ℍ) (B V U : UnitQuaternion) (hSix : ∀ y, ‖S y + H‖ ≤ 6) :
    ∃ q r : UnitQuaternion,
      ‖(q : ℍ) - (V : ℍ)‖ ≤ 4 * scale β ∧ ‖(r : ℍ) - (U : ℍ)‖ ≤ 4 * scale β ∧
      SU2TwoResponseWitness.amplitude β ≤
        |response μ β C S B (H + (((q : ℍ) - (V : ℍ)) + ((r : ℍ) - (U : ℍ)))) -
          response μ β C S B H| := by
  obtain ⟨Z, W, hZ, hW, hdZ, hdW, hf⟩ := mean_response_witness μ β C S hC hS hβ H B V U
    hSix (CStarRing.norm_of_mem_unitary B.property) (CStarRing.norm_of_mem_unitary V.property)
    (CStarRing.norm_of_mem_unitary U.property)
  obtain ⟨q, hq⟩ := unit_realization Z hZ
  obtain ⟨r, hr⟩ := unit_realization W hW
  exact ⟨q, r, by simpa only [hq] using hdZ, by simpa only [hr] using hdW,
    by simpa only [hq, hr] using hf⟩

end
end UnifiedTheory.Clay.YangMills.SU2CoupledResponseWitness
