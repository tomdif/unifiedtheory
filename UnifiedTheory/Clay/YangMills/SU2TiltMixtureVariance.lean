/- A central quaternion keeps its covariance floor after averaging over
arbitrarily coupled compact neighboring variables. The outer action and
the resulting marginal weights are unrestricted continuous functions.
This is a statement about the central spin under the joint law, not a
variance lower bound for a retained nonlinear response. -/
import UnifiedTheory.Clay.YangMills.SU2CovarianceEllipticity
import UnifiedTheory.Clay.YangMills.GibbsConstantShift
import UnifiedTheory.Clay.YangMills.GibbsResponseContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2TiltMixtureVariance
noncomputable section
open MeasureTheory ProbabilityTheory SU2QuaternionEquivalence SU2HaarTilt SU2InducedAction
open SU2CovarianceEllipticity GibbsMarginalTower
open scoped Quaternion RealInnerProductSpace

variable {Y : Type*}

def action (β : ℝ) (C : Y → ℝ) (A : Y → ℍ) (p : Y × UnitQuaternion) : ℝ :=
  C p.1 + baseAction β (A p.1) p.2

def probe (B : ℍ) (p : Y × UnitQuaternion) : ℝ := ⟪(p.2 : ℍ), B⟫

theorem action_continuous [TopologicalSpace Y] (β : ℝ) (C : Y → ℝ) (A : Y → ℍ)
    (hC : Continuous C) (hA : Continuous A) : Continuous (action β C A) := by
  unfold action baseAction
  fun_prop

theorem probe_continuous [TopologicalSpace Y] (B : ℍ) :
    Continuous (probe (Y := Y) B) := by
  unfold probe
  fun_prop

/-- Conditioning the joint law at any neighbor configuration gives exactly
the Haar tilt, including normalization and cancellation of the outer action. -/
theorem fiber_law (β : ℝ) (C : Y → ℝ) (A : Y → ℍ) (y : Y) :
    CompactGibbsContinuity.law haar (fun q => action β C A (y, q)) =
      tiltLaw β (A y) := by
  change CompactGibbsContinuity.law haar (fun q => C y + baseAction β (A y) q) = _
  rw [GibbsConstantShift.law_const_add haar _ (baseAction_continuous β (A y))]
  unfold CompactGibbsContinuity.law tiltLaw baseAction tiltWeight
  simp only [neg_neg]

theorem tilt_variance_eq (β : ℝ) (A B : ℍ) :
    variance (fun q : UnitQuaternion => ⟪(q : ℍ), B⟫) (tiltLaw β A) =
      covariance β A B B := by
  letI := tiltLaw_probability β A
  rw [CompactLikelihoodVariance.variance_formula _ _
    (continuous_subtype_val.inner continuous_const), tiltLaw_inner_mean]
  simp only [SU2InducedAction.covariance, pow_two]

theorem tilt_centered_lower (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (m : ℝ) :
    floorConstant * ‖B‖^2 / (1 + 12 * β)^2 ≤
      ∫ q : UnitQuaternion, (⟪(q : ℍ), B⟫ - m)^2 ∂tiltLaw β A := by
  letI := tiltLaw_probability β A
  have h : floorConstant * ‖B‖^2 / (1 + 12 * β)^2 ≤
      SU2InducedAction.covariance β A B B :=
    (div_le_iff₀ (by positivity : 0 < (1 + 12 * β)^2)).mpr
      (by simpa only [mul_comm] using covariance_six_lower β A B hβ hA)
  rw [← tilt_variance_eq] at h
  exact h.trans (CompactCrossVariance.variance_le_square _ _
    (continuous_subtype_val.inner continuous_const) m)

variable [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

def mean (β : ℝ) (C : Y → ℝ) (A : Y → ℍ) (B : ℍ) : ℝ :=
  ∫ p, probe B p ∂CompactGibbsContinuity.law (μ.prod haar) (action β C A)

/-- The polynomial lower bound survives every normalized mixture produced
by a continuous outer action, without comparing that action with Haar. -/
theorem centered_lower (β : ℝ) (hβ : 0 ≤ β) (C : Y → ℝ) (A : Y → ℍ)
    (hC : Continuous C) (hA : Continuous A) (hSix : ∀ y, ‖A y‖ ≤ 6) (B : ℍ) (m : ℝ) :
    floorConstant * ‖B‖^2 / (1 + 12 * β)^2 ≤
      ∫ p, (probe B p - m)^2
        ∂CompactGibbsContinuity.law (μ.prod haar) (action β C A) := by
  have hAct := action_continuous β C A hC hA
  have hF : Continuous (fun p : Y × UnitQuaternion => (probe B p - m)^2) :=
    ((probe_continuous B).sub continuous_const).pow 2
  letI := marginal_probability μ haar (action β C A) hAct
  have hi := (response_continuous haar (action β C A) _ hAct hF).integrable_of_hasCompactSupport
      (μ := marginal μ haar (action β C A)) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (floorConstant * ‖B‖^2 / (1 + 12 * β)^2)) hi
    (fun y => by
      rw [response_eq_expectation haar (action β C A) _ hAct y, fiber_law]
      exact tilt_centered_lower β hβ (A y) B (hSix y) m)
  rw [response_expectation μ haar (action β C A) _ hAct hF] at h
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem variance_lower (β : ℝ) (hβ : 0 ≤ β) (C : Y → ℝ) (A : Y → ℍ)
    (hC : Continuous C) (hA : Continuous A) (hSix : ∀ y, ‖A y‖ ≤ 6) (B : ℍ) :
    floorConstant * ‖B‖^2 / (1 + 12 * β)^2 ≤
      variance (probe B) (CompactGibbsContinuity.law (μ.prod haar) (action β C A)) := by
  letI := CompactGibbsContinuity.law_probability (μ.prod haar) (action β C A)
    (action_continuous β C A hC hA)
  rw [variance_eq_integral (probe_continuous B).measurable.aemeasurable]
  exact centered_lower μ β hβ C A hC hA hSix B _

omit [SecondCountableTopology Y] in
/-- This is an ambient source-field variation. Identifying it with allowed
boundary-link changes is a separate geometric obligation. -/
theorem mean_direction_hasDerivAt (β : ℝ) (C : Y → ℝ) (A : Y → ℍ)
    (hC : Continuous C) (hA : Continuous A) (B : ℍ) :
    HasDerivAt (fun t : ℝ => mean μ β C (fun y => A y + t • B) B)
      (2 * β * variance (probe B)
        (CompactGibbsContinuity.law (μ.prod haar) (action β C A))) 0 := by
  let F : Y × UnitQuaternion → ℝ := fun p => 2 * β * probe B p
  have hF : Continuous F := continuous_const.mul (probe_continuous B)
  have he (t : ℝ) : CompactGibbsSource.action (action β C A) F t =
      action β C (fun y => A y + t • B) := by
    funext p
    dsimp [CompactGibbsSource.action, action, baseAction, F, probe]
    rw [inner_add_right, real_inner_smul_right]
    ring
  have hfun : CompactGibbsSource.expectation (μ.prod haar) (action β C A) F (probe B) =
      (fun t : ℝ => mean μ β C (fun y => A y + t • B) B) := by
    funext t
    unfold CompactGibbsSource.expectation mean
    rw [he]
  have h := CompactGibbsSource.expectation_hasDerivAt (μ.prod haar) (action β C A) F
    (probe B) (action_continuous β C A hC hA) hF (probe_continuous B) 0
  rw [hfun] at h
  have hcov : CompactGibbsSource.covariance (μ.prod haar) (action β C A) F (probe B) F 0 =
      2 * β * variance (probe B)
        (CompactGibbsContinuity.law (μ.prod haar) (action β C A)) := by
    letI := CompactGibbsContinuity.law_probability (μ.prod haar) (action β C A)
      (action_continuous β C A hC hA)
    rw [CompactLikelihoodVariance.variance_formula _ _ (probe_continuous B)]
    unfold CompactGibbsSource.covariance CompactGibbsSource.expectation
    have hz : CompactGibbsSource.action (action β C A) F 0 = action β C A := by
      funext p
      simp only [CompactGibbsSource.action, zero_mul, sub_zero]
    rw [hz]
    have hp : (fun p => probe B p * F p) = (fun p => (2 * β) * (probe B p)^2) := by
      funext p
      dsimp [F]
      ring
    rw [hp, integral_const_mul]
    dsimp [F]
    rw [integral_const_mul]
    ring
  rwa [hcov] at h

theorem mean_direction_lower (β : ℝ) (hβ : 0 ≤ β) (C : Y → ℝ) (A : Y → ℍ)
    (hC : Continuous C) (hA : Continuous A) (hSix : ∀ y, ‖A y‖ ≤ 6) (B : ℍ) :
    2 * β * (floorConstant * ‖B‖^2 / (1 + 12 * β)^2) ≤
      deriv (fun t : ℝ => mean μ β C (fun y => A y + t • B) B) 0 := by
  rw [(mean_direction_hasDerivAt μ β C A hC hA B).deriv]
  exact mul_le_mul_of_nonneg_left (variance_lower μ β hβ C A hC hA hSix B)
    (by positivity)

end
end UnifiedTheory.Clay.YangMills.SU2TiltMixtureVariance
