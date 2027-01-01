/- Polynomial response regularity for a central quaternion coupled to
arbitrary compact neighboring variables. The neighbor law is integrated
jointly and its action need not be small or a product of independent terms. -/
import UnifiedTheory.Clay.YangMills.SU2TiltMixtureVariance
import UnifiedTheory.Clay.YangMills.SU2MeanTaylor

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2CoupledMeanTaylor
noncomputable section
open MeasureTheory SU2QuaternionEquivalence SU2HaarTilt SU2TiltMixtureVariance
open scoped Quaternion RealInnerProductSpace

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (β : ℝ) (C : Y → ℝ) (S : Y → ℍ)

def law (H : ℍ) : Measure (Y × UnitQuaternion) :=
  CompactGibbsContinuity.law (μ.prod haar) (action β C (fun y => S y + H))

def mean (H B : ℍ) : ℝ := ∫ p, probe B p ∂law μ β C S H

def covariance (H B D : ℍ) : ℝ :=
  (∫ p, probe B p * probe D p ∂law μ β C S H) - mean μ β C S H B * mean μ β C S H D

theorem law_probability (hC : Continuous C) (hS : Continuous S) (H : ℍ) :
    IsProbabilityMeasure (law μ β C S H) :=
  CompactGibbsContinuity.law_probability (μ.prod haar) _
    (action_continuous β C _ hC (hS.add continuous_const))

theorem mean_bound (hC : Continuous C) (hS : Continuous S) (H B : ℍ) :
    |mean μ β C S H B| ≤ ‖B‖ := by
  letI := law_probability μ β C S hC hS H
  have h := norm_integral_le_of_norm_le_const (μ := law μ β C S H)
    (f := probe B) (Filter.Eventually.of_forall (fun p => by
      simpa only [probe, Real.norm_eq_abs] using SU2MeanTaylor.probe_bound p.2 B))
  simpa only [mean, Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem expectation_difference (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β)
    (H H' : ℍ) (G : Y × UnitQuaternion → ℝ) (hG : Continuous G)
    (c d : ℝ) (hcd : c ≤ d) (hGb : ∀ p, G p ∈ Set.Icc c d) :
    |(∫ p, G p ∂law μ β C S H') - (∫ p, G p ∂law μ β C S H)| ≤
      β * (d - c) * ‖H' - H‖ := by
  have hbound (p : Y × UnitQuaternion) :
      action β C (fun y => S y + H) p - action β C (fun y => S y + H') p ∈
        Set.Icc (-(2 * β * ‖H' - H‖)) (2 * β * ‖H' - H‖) := by
    have he : action β C (fun y => S y + H) p - action β C (fun y => S y + H') p =
        2 * β * probe (H' - H) p := by
      dsimp [action, SU2InducedAction.baseAction, probe]
      rw [inner_add_right, inner_add_right, inner_sub_right]
      ring
    rw [he]
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
    exact mul_le_mul_of_nonneg_left (SU2MeanTaylor.probe_bound p.2 (H' - H)) (by positivity)
  have h := CompactGibbsOscillation.action_expectation_difference (μ.prod haar)
    (action β C (fun y => S y + H)) (action β C (fun y => S y + H')) G
    (action_continuous β C _ hC (hS.add continuous_const))
    (action_continuous β C _ hC (hS.add continuous_const)) hG
    (-(2 * β * ‖H' - H‖)) (2 * β * ‖H' - H‖) c d
    (by nlinarith [mul_nonneg hβ (norm_nonneg (H' - H))]) hcd hbound hGb
  convert h using 1
  ring

theorem mean_difference (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β)
    (H H' B : ℍ) :
    |mean μ β C S H' B - mean μ β C S H B| ≤ 2 * β * ‖B‖ * ‖H' - H‖ := by
  have h := expectation_difference μ β C S hC hS hβ H H' (probe B) (probe_continuous B)
    (-‖B‖) ‖B‖ (by linarith [norm_nonneg B])
    (fun p => abs_le.mp (SU2MeanTaylor.probe_bound p.2 B))
  convert h using 1
  ring

theorem covariance_difference (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β)
    (H H' B D : ℍ) :
    |covariance μ β C S H' B D - covariance μ β C S H B D| ≤
      6 * β * ‖B‖ * ‖D‖ * ‖H' - H‖ := by
  have hp (p : Y × UnitQuaternion) : |probe B p * probe D p| ≤ ‖B‖ * ‖D‖ := by
    rw [abs_mul]
    exact mul_le_mul (SU2MeanTaylor.probe_bound p.2 B) (SU2MeanTaylor.probe_bound p.2 D)
      (abs_nonneg _) (norm_nonneg _)
  have hm := expectation_difference μ β C S hC hS hβ H H'
    (fun p => probe B p * probe D p) ((probe_continuous B).mul (probe_continuous D))
    (-(‖B‖ * ‖D‖)) (‖B‖ * ‖D‖)
    (by nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg D)]) (fun p => abs_le.mp (hp p))
  have hB := mean_difference μ β C S hC hS hβ H H' B
  have hD := mean_difference μ β C S hC hS hβ H H' D
  have he : mean μ β C S H' B * mean μ β C S H' D -
      mean μ β C S H B * mean μ β C S H D =
      (mean μ β C S H' B - mean μ β C S H B) * mean μ β C S H' D +
        mean μ β C S H B * (mean μ β C S H' D - mean μ β C S H D) := by ring
  have hprod : |mean μ β C S H' B * mean μ β C S H' D -
      mean μ β C S H B * mean μ β C S H D| ≤ 4 * β * ‖B‖ * ‖D‖ * ‖H' - H‖ := by
    rw [he]
    have h1 := mul_le_mul hB (mean_bound μ β C S hC hS H' D) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mean_bound μ β C S hC hS H B) hD (abs_nonneg _) (norm_nonneg B)
    have h := abs_add_le
      ((mean μ β C S H' B - mean μ β C S H B) * mean μ β C S H' D)
      (mean μ β C S H B * (mean μ β C S H' D - mean μ β C S H D))
    rw [abs_mul, abs_mul] at h
    nlinarith
  unfold covariance
  have h := abs_sub
    ((∫ p, probe B p * probe D p ∂law μ β C S H') -
      (∫ p, probe B p * probe D p ∂law μ β C S H))
    (mean μ β C S H' B * mean μ β C S H' D - mean μ β C S H B * mean μ β C S H D)
  have he' : (∫ p, probe B p * probe D p ∂law μ β C S H') -
      mean μ β C S H' B * mean μ β C S H' D -
      ((∫ p, probe B p * probe D p ∂law μ β C S H) -
        mean μ β C S H B * mean μ β C S H D) =
      ((∫ p, probe B p * probe D p ∂law μ β C S H') -
        (∫ p, probe B p * probe D p ∂law μ β C S H)) -
      (mean μ β C S H' B * mean μ β C S H' D - mean μ β C S H B * mean μ β C S H D) := by ring
  rw [he']
  exact h.trans (by nlinarith)

theorem mean_direction_hasDerivAt (hC : Continuous C) (hS : Continuous S)
    (H B D : ℍ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean μ β C S (H + s • D) B)
      (2 * β * covariance μ β C S (H + t • D) B D) t := by
  let A := action β C (fun y => S y + H)
  let F : Y × UnitQuaternion → ℝ := fun p => 2 * β * probe D p
  have hA : Continuous A := action_continuous β C _ hC (hS.add continuous_const)
  have hF : Continuous F := continuous_const.mul (probe_continuous D)
  have he (s : ℝ) : CompactGibbsSource.action A F s =
      action β C (fun y => S y + (H + s • D)) := by
    funext p
    dsimp [CompactGibbsSource.action, A, action, SU2InducedAction.baseAction, F, probe]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have hfun : CompactGibbsSource.expectation (μ.prod haar) A F (probe B) =
      (fun s : ℝ => mean μ β C S (H + s • D) B) := by
    funext s
    unfold CompactGibbsSource.expectation mean law
    rw [he]
  have hcov : CompactGibbsSource.covariance (μ.prod haar) A F (probe B) F t =
      2 * β * covariance μ β C S (H + t • D) B D := by
    unfold CompactGibbsSource.covariance CompactGibbsSource.expectation
    rw [he]
    have hp : (fun p => probe B p * F p) = (fun p => (2 * β) * (probe B p * probe D p)) := by
      funext p
      dsimp [F]
      ring
    rw [hp, integral_const_mul]
    dsimp [F]
    rw [integral_const_mul]
    unfold covariance mean law
    ring
  have h := CompactGibbsSource.expectation_hasDerivAt (μ.prod haar) A F (probe B)
    hA hF (probe_continuous B) t
  rwa [hfun, hcov] at h

theorem mean_taylor (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β) (H B D : ℍ) :
    |mean μ β C S (H + D) B - mean μ β C S H B - 2 * β * covariance μ β C S H B D| ≤
      12 * β^2 * ‖B‖ * ‖D‖^2 := by
  let f := fun t : ℝ => mean μ β C S (H + t • D) B - t * (2 * β * covariance μ β C S H B D)
  have hd (t : ℝ) : HasDerivAt f
      (2 * β * covariance μ β C S (H + t • D) B D - 2 * β * covariance μ β C S H B D) t := by
    simpa only [one_mul] using (mean_direction_hasDerivAt μ β C S hC hS H B D t).sub
      ((hasDerivAt_id t).mul_const (2 * β * covariance μ β C S H B D))
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖2 * β * covariance μ β C S (H + t • D) B D - 2 * β * covariance μ β C S H B D‖ ≤
        12 * β^2 * ‖B‖ * ‖D‖^2 := by
    have hc := covariance_difference μ β C S hC hS hβ H (H + t • D) B D
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hc
    have hn : t * ‖D‖ ≤ ‖D‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg D)
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * β by positivity)
    have hs := mul_le_mul_of_nonneg_left hn (show 0 ≤ 12 * β^2 * ‖B‖ * ‖D‖ by positivity)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
    nlinarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simp only [f, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero,
    Real.norm_eq_abs] at h
  convert h using 1
  congr 1
  ring

def gradient (H B : ℍ) : ℍ :=
  (2 * β) • (∫ p, (probe B p - mean μ β C S H B) • (p.2 : ℍ) ∂law μ β C S H)

theorem gradient_inner (hC : Continuous C) (hS : Continuous S) (H B D : ℍ) :
    ⟪gradient μ β C S H B, D⟫ = 2 * β * covariance μ β C S H B D := by
  letI := law_probability μ β C S hC hS H
  have hi : Integrable (fun p : Y × UnitQuaternion =>
      (probe B p - mean μ β C S H B) • (p.2 : ℍ)) (law μ β C S H) :=
    Continuous.integrable_of_hasCompactSupport (by unfold probe; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (probe (Y := Y) D) (law μ β C S H) :=
    (probe_continuous D).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiBD : Integrable (fun p : Y × UnitQuaternion => probe B p * probe D p)
      (law μ β C S H) :=
    ((probe_continuous B).mul (probe_continuous D)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ⟪∫ p, (probe B p - mean μ β C S H B) • (p.2 : ℍ) ∂law μ β C S H, D⟫ =
      ∫ p, ⟪(probe B p - mean μ β C S H B) • (p.2 : ℍ), D⟫ ∂law μ β C S H := by
    rw [real_inner_comm, ← integral_inner hi D]
    apply integral_congr_ae
    filter_upwards with p
    exact real_inner_comm _ _
  rw [gradient, real_inner_smul_left, he]
  simp only [real_inner_smul_left, sub_mul]
  change 2 * β * (∫ p, probe B p * probe D p - mean μ β C S H B * probe D p
    ∂law μ β C S H) = _
  rw [integral_sub hiBD (hiD.const_mul _), integral_const_mul]
  rfl

theorem gradient_taylor (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β) (H B D : ℍ) :
    |mean μ β C S (H + D) B - mean μ β C S H B - ⟪gradient μ β C S H B, D⟫| ≤
      12 * β^2 * ‖B‖ * ‖D‖^2 := by
  rw [gradient_inner μ β C S hC hS]
  exact mean_taylor μ β C S hC hS hβ H B D

theorem gradient_norm_lower [SecondCountableTopology Y]
    (hC : Continuous C) (hS : Continuous S) (hβ : 0 ≤ β) (H B : ℍ)
    (hSix : ∀ y, ‖S y + H‖ ≤ 6) (hB : ‖B‖ = 1) :
    2 * β * SU2CovarianceEllipticity.floorConstant / (1 + 12 * β)^2 ≤
      ‖gradient μ β C S H B‖ := by
  letI := law_probability μ β C S hC hS H
  have hc := variance_lower μ β hβ C (fun y => S y + H) hC (hS.add continuous_const) hSix B
  have he : ProbabilityTheory.variance (probe B) (law μ β C S H) =
      covariance μ β C S H B B := by
    rw [CompactLikelihoodVariance.variance_formula _ _ (probe_continuous B)]
    simp only [covariance, mean, pow_two]
  change SU2CovarianceEllipticity.floorConstant * ‖B‖^2 / (1 + 12 * β)^2 ≤
    ProbabilityTheory.variance (probe B) (law μ β C S H) at hc
  rw [he, hB, one_pow, mul_one] at hc
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * β by positivity)
  have hi := real_inner_le_norm (gradient μ β C S H B) B
  rw [gradient_inner μ β C S hC hS, hB, mul_one] at hi
  calc
    _ = 2 * β * (SU2CovarianceEllipticity.floorConstant / (1 + 12 * β)^2) := by ring
    _ ≤ _ := h.trans hi

end
end UnifiedTheory.Clay.YangMills.SU2CoupledMeanTaylor
