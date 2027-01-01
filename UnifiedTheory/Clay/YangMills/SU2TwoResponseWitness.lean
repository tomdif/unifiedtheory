/- Two adjustable non-target staples suffice for a polynomial response
change in the normalized SU(2) one-link law. This also supplies the geometric
part of a proposed further block step, but does not assert that a later
nonlinear response has the required gradient or Taylor bounds. -/
import UnifiedTheory.Clay.YangMills.QuaternionTwoResponseWitness
import UnifiedTheory.Clay.YangMills.SU2PairedResponseWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2TwoResponseWitness
noncomputable section
open SU2QuaternionEquivalence SU2CovarianceEllipticity SU2PairedResponseWitness
open scoped Quaternion RealInnerProductSpace

def amplitude (β : ℝ) : ℝ := floorConstant^4 / (384^3 * β^2 * (1 + 12 * β)^8)

theorem amplitude_pos (β : ℝ) (hβ : 0 < β) : 0 < amplitude β := by
  have hf := floorConstant_pos
  unfold amplitude
  positivity

theorem amplitude_identity (β : ℝ) (hβ : 0 < β) :
    gradientFloor β * (scale β)^3 / 4 = amplitude β := by
  unfold gradientFloor scale amplitude
  field_simp

theorem amplitude_polynomial (β : ℝ) (hβ : 1 ≤ β) :
    floorConstant^4 / (384^3 * 13^8 * β^10) ≤ amplitude β := by
  have hb : 0 < β := by linarith
  have hp : (1 + 12 * β)^8 ≤ (13 * β)^8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  have hd : 384^3 * β^2 * (1 + 12 * β)^8 ≤ 384^3 * 13^8 * β^10 := by
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 384^3 * β^2 by positivity)
    nlinarith
  unfold amplitude
  exact div_le_div_of_nonneg_left (pow_nonneg floorConstant_pos.le 4) (by positivity) hd

/-- Any two selectable unit vectors may be moved, keeping the target fixed.
The initial field need only satisfy the genuine six-staple norm bound. -/
theorem mean_response_witness (β : ℝ) (hβ : 1 ≤ β) (A B V U : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1) :
    ∃ Z Y : ℍ, ‖Z‖ = 1 ∧ ‖Y‖ = 1 ∧
      ‖Z - V‖ ≤ 4 * scale β ∧ ‖Y - U‖ ≤ 4 * scale β ∧
      amplitude β ≤ |response β B (A + ((Z - V) + (Y - U))) - response β B A| := by
  have hb : 0 < β := by linarith
  have hc := scale_conditions β hβ
  have h := QuaternionTwoResponseWitness.exists_witness (response β B) A
    ((-2 : ℝ) • SU2MeanTaylor.gradient β A B) V U hV hU
    (24 * β^2) (gradientFloor β) (scale β) (response_taylor β hb.le A B hB)
    (by positivity) (constants_positive β hb).1 (response_gradient_lower β hb.le A B hA hB)
    hc.1 hc.2.1 hc.2.2.le
  simpa only [amplitude_identity β hb] using h

/-- Literal unit-quaternion replacements, with no adaptive invariance claim. -/
theorem unit_response_witness (β : ℝ) (hβ : 1 ≤ β) (A : ℍ)
    (B V U : UnitQuaternion) (hA : ‖A‖ ≤ 6) :
    ∃ q r : UnitQuaternion,
      ‖(q : ℍ) - (V : ℍ)‖ ≤ 4 * scale β ∧ ‖(r : ℍ) - (U : ℍ)‖ ≤ 4 * scale β ∧
      amplitude β ≤ |response β B
        (A + (((q : ℍ) - (V : ℍ)) + ((r : ℍ) - (U : ℍ)))) - response β B A| := by
  obtain ⟨Z, Y, hZ, hY, hdZ, hdY, hf⟩ := mean_response_witness β hβ A B V U hA
    (CStarRing.norm_of_mem_unitary B.property) (CStarRing.norm_of_mem_unitary V.property)
    (CStarRing.norm_of_mem_unitary U.property)
  obtain ⟨q, hq⟩ := unit_realization Z hZ
  obtain ⟨r, hr⟩ := unit_realization Y hY
  exact ⟨q, r, by simpa only [hq] using hdZ, by simpa only [hr] using hdY,
    by simpa only [hq, hr] using hf⟩

/-- Two of five non-target staples are enough in the actual six-staple formula. -/
theorem six_staple_witness (β : ℝ) (hβ : 1 ≤ β) (V : Fin 6 → UnitQuaternion) :
    ∃ q r : UnitQuaternion,
      ‖(q : ℍ) - (V 1 : ℍ)‖ ≤ 4 * scale β ∧ ‖(r : ℍ) - (V 2 : ℍ)‖ ≤ 4 * scale β ∧
      amplitude β ≤ |response β (V 0)
        ((∑ i : Fin 6, (V i : ℍ)) + (((q : ℍ) - (V 1 : ℍ)) + ((r : ℍ) - (V 2 : ℍ))))-
          response β (V 0) (∑ i : Fin 6, (V i : ℍ))| := by
  apply unit_response_witness β hβ
  calc
    ‖∑ i : Fin 6, (V i : ℍ)‖ ≤ ∑ i : Fin 6, ‖(V i : ℍ)‖ := norm_sum_le _ _
    _ = 6 := by simp

end
end UnifiedTheory.Clay.YangMills.SU2TwoResponseWitness
