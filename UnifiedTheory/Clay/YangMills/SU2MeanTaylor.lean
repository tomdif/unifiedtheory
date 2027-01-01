/- Global quadratic remainder for the actual normalized SU(2) Haar mean.
The derivative is its connected covariance, with a polynomial Lipschitz
bound obtained from bounded-test comparison. No asymptotic expansion or
lower bound on the partition function is assumed. -/
import UnifiedTheory.Clay.YangMills.SU2WilsonConditionalInfluence
import UnifiedTheory.Clay.YangMills.SU2CovarianceEllipticity

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2MeanTaylor
noncomputable section
open MeasureTheory SU2QuaternionEquivalence SU2HaarTilt SU2InducedAction
open SU2WilsonConditionalInfluence SU2CovarianceEllipticity
open scoped Quaternion RealInnerProductSpace

theorem probe_bound (q : UnitQuaternion) (B : ℍ) : |⟪(q : ℍ),B⟫| ≤ ‖B‖ := by
  simpa only [CStarRing.norm_of_mem_unitary q.property, one_mul] using
    abs_real_inner_le_norm (q : ℍ) B

theorem mean_bound (β : ℝ) (A B : ℍ) : |tiltMean β A B| ≤ ‖B‖ := by
  letI := tiltLaw_probability β A
  have h := norm_integral_le_of_norm_le_const (μ := tiltLaw β A)
    (f := fun q : UnitQuaternion => ⟪(q : ℍ),B⟫)
    (Filter.Eventually.of_forall (fun q => by
      simpa only [Real.norm_eq_abs] using probe_bound q B))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, tiltLaw_inner_mean] using h

theorem mean_difference (β : ℝ) (hβ : 0 ≤ β) (A A' B : ℍ) :
    |tiltMean β A' B - tiltMean β A B| ≤ 2*β*‖B‖*‖A'-A‖ := by
  have h := tilt_expectation_difference β A A' hβ (fun q => ⟪(q : ℍ),B⟫)
    (continuous_subtype_val.inner continuous_const) (-‖B‖) ‖B‖ (by linarith [norm_nonneg B])
    (fun q => abs_le.mp (probe_bound q B))
  rw [tiltLaw_inner_mean, tiltLaw_inner_mean] at h
  convert h using 1
  ring

/-- The whole covariance, including both normalized mean factors, is controlled. -/
theorem covariance_difference (β : ℝ) (hβ : 0 ≤ β) (A A' B D : ℍ) :
    |covariance β A' B D - covariance β A B D| ≤ 6*β*‖B‖*‖D‖*‖A'-A‖ := by
  have hp (q : UnitQuaternion) : |⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫| ≤ ‖B‖*‖D‖ := by
    rw [abs_mul]
    exact mul_le_mul (probe_bound q B) (probe_bound q D) (abs_nonneg _) (norm_nonneg _)
  have hm := tilt_expectation_difference β A A' hβ
    (fun q => ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫)
    ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))
    (-(‖B‖*‖D‖)) (‖B‖*‖D‖) (by nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg D)])
    (fun q => abs_le.mp (hp q))
  have hB := mean_difference β hβ A A' B
  have hD := mean_difference β hβ A A' D
  have he : tiltMean β A' B * tiltMean β A' D - tiltMean β A B * tiltMean β A D =
      (tiltMean β A' B-tiltMean β A B)*tiltMean β A' D +
        tiltMean β A B*(tiltMean β A' D-tiltMean β A D) := by ring
  have hprod : |tiltMean β A' B * tiltMean β A' D -
      tiltMean β A B * tiltMean β A D| ≤ 4*β*‖B‖*‖D‖*‖A'-A‖ := by
    rw [he]
    have h1 := mul_le_mul hB (mean_bound β A' D) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mean_bound β A B) hD (abs_nonneg _) (norm_nonneg B)
    have h := abs_add_le ((tiltMean β A' B-tiltMean β A B)*tiltMean β A' D)
      (tiltMean β A B*(tiltMean β A' D-tiltMean β A D))
    rw [abs_mul, abs_mul] at h
    nlinarith
  unfold covariance
  have he' : (∫ q : UnitQuaternion, ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫ ∂tiltLaw β A') -
      tiltMean β A' B * tiltMean β A' D -
      ((∫ q : UnitQuaternion, ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫ ∂tiltLaw β A) -
        tiltMean β A B * tiltMean β A D) =
      ((∫ q : UnitQuaternion, ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫ ∂tiltLaw β A') -
        (∫ q : UnitQuaternion, ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫ ∂tiltLaw β A)) -
      (tiltMean β A' B * tiltMean β A' D - tiltMean β A B * tiltMean β A D) := by ring
  rw [he']
  exact (abs_sub _ _).trans (by nlinarith)

/-- First-order Taylor formula with a global, polynomial quadratic error. -/
theorem mean_taylor (β : ℝ) (hβ : 0 ≤ β) (A B D : ℍ) :
    |tiltMean β (A+D) B - tiltMean β A B - 2*β*covariance β A B D| ≤
      12*β^2*‖B‖*‖D‖^2 := by
  let f := fun t : ℝ => tiltMean β (A+t • D) B - t*(2*β*covariance β A B D)
  have hd (t : ℝ) : HasDerivAt f
      (2*β*covariance β (A+t • D) B D - 2*β*covariance β A B D) t := by
    simpa only [one_mul] using (mean_direction_hasDerivAt β A D B t).sub
      ((hasDerivAt_id t).mul_const (2*β*covariance β A B D))
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖2*β*covariance β (A+t • D) B D - 2*β*covariance β A B D‖ ≤
        12*β^2*‖B‖*‖D‖^2 := by
    have hc := covariance_difference β hβ A (A+t • D) B D
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hc
    have hn : t*‖D‖ ≤ ‖D‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg D)
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*β by positivity)
    have hs := mul_le_mul_of_nonneg_left hn (show 0 ≤ 12*β^2*‖B‖*‖D‖ by positivity)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*β)]
    nlinarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simp only [f, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero,
    Real.norm_eq_abs] at h
  convert h using 1
  congr 1
  ring

/-- The actual mean's derivative represented as a quaternion vector. -/
def gradient (β : ℝ) (A B : ℍ) : ℍ :=
  (2*β) • (∫ q : UnitQuaternion, (⟪(q : ℍ),B⟫-tiltMean β A B) • (q : ℍ) ∂tiltLaw β A)

theorem gradient_inner (β : ℝ) (A B D : ℍ) :
    ⟪gradient β A B,D⟫ = 2*β*covariance β A B D := by
  letI := tiltLaw_probability β A
  have hi : Integrable (fun q : UnitQuaternion =>
      (⟪(q : ℍ),B⟫-tiltMean β A B) • (q : ℍ)) (tiltLaw β A) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (fun q : UnitQuaternion => ⟪(q : ℍ),D⟫) (tiltLaw β A) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hiBD : Integrable (fun q : UnitQuaternion => ⟪(q : ℍ),B⟫*⟪(q : ℍ),D⟫)
      (tiltLaw β A) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have he : ⟪∫ q : UnitQuaternion, (⟪(q : ℍ),B⟫-tiltMean β A B) • (q : ℍ)
      ∂tiltLaw β A,D⟫ =
      ∫ q : UnitQuaternion, ⟪(⟪(q : ℍ),B⟫-tiltMean β A B) • (q : ℍ),D⟫ ∂tiltLaw β A := by
    rw [real_inner_comm, ← integral_inner hi D]
    apply integral_congr_ae
    filter_upwards with q
    exact real_inner_comm _ _
  rw [gradient, real_inner_smul_left, he]
  simp only [real_inner_smul_left, sub_mul]
  rw [integral_sub hiBD (hiD.const_mul _), integral_const_mul, tiltLaw_inner_mean]
  rfl

theorem gradient_norm_lower (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) :
    2*β*floorConstant/(1+12*β)^2 ≤ ‖gradient β A B‖ := by
  have hc := covariance_six_lower β A B hβ hA
  rw [hB, one_pow, mul_one] at hc
  have hl : floorConstant/(1+12*β)^2 ≤ covariance β A B B :=
    (div_le_iff₀ (by positivity : 0 < (1+12*β)^2)).mpr (by nlinarith)
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*β by positivity)
  have hi := real_inner_le_norm (gradient β A B) B
  rw [gradient_inner, hB, mul_one] at hi
  calc
    _ = 2*β*(floorConstant/(1+12*β)^2) := by ring
    _ ≤ _ := h.trans hi

theorem gradient_taylor (β : ℝ) (hβ : 0 ≤ β) (A B D : ℍ) :
    |tiltMean β (A+D) B - tiltMean β A B - ⟪gradient β A B,D⟫| ≤
      12*β^2*‖B‖*‖D‖^2 := by
  rw [gradient_inner]
  exact mean_taylor β hβ A B D

end
end UnifiedTheory.Clay.YangMills.SU2MeanTaylor
