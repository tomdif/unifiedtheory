/- An exact obstruction to replacing a fixed central probe by an arbitrary
neighbor-dependent probe. An internal SU(2) bond has positive variance but
its normalized response is constant in every external field on one endpoint.
This model is not asserted to be a Wilson marginal or a gapless theory. -/
import UnifiedTheory.Clay.YangMills.SU2CoupledMeanTaylor

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2MovingProbeObstruction
noncomputable section
open MeasureTheory ProbabilityTheory SU2QuaternionEquivalence SU2HaarTilt GibbsMarginalTower
open scoped Quaternion RealInnerProductSpace

/-- Coordinates are `(q,y)`; the external field couples to q. -/
def action (β a : ℝ) (H : ℍ) (z : UnitQuaternion × UnitQuaternion) : ℝ :=
  -2*β*⟪(z.1 : ℍ), a • (z.2 : ℍ) + H⟫

def bond (z : UnitQuaternion × UnitQuaternion) : ℝ := ⟪(z.1 : ℍ), (z.2 : ℍ)⟫
def law (β a : ℝ) (H : ℍ) := CompactGibbsContinuity.law (haar.prod haar) (action β a H)
def mean (β a : ℝ) (H : ℍ) := ∫ z, bond z ∂law β a H

theorem action_continuous (β a : ℝ) (H : ℍ) : Continuous (action β a H) := by
  unfold action
  fun_prop

theorem bond_continuous : Continuous bond := by
  unfold bond
  fun_prop

/-- This is the previously studied coupled action, with the coordinates swapped
and with the target direction equal to the integrated neighbor y. -/
theorem coupled_action_eq (β a : ℝ) (H : ℍ) (q y : UnitQuaternion) :
    action β a H (q,y) =
      SU2TiltMixtureVariance.action β (fun _ : UnitQuaternion => 0)
        (fun y => a • (y : ℍ) + H) (y,q) := by
  simp only [action, SU2TiltMixtureVariance.action, SU2InducedAction.baseAction, zero_add]
  ring

theorem fiber_law (β a : ℝ) (H : ℍ) (q : UnitQuaternion) :
    CompactGibbsContinuity.law haar (fun y => action β a H (q,y)) =
      tiltLaw (β*a) (q : ℍ) := by
  have he : (fun y => action β a H (q,y)) =
      (fun y : UnitQuaternion => -2*β*⟪(q : ℍ),H⟫ +
        SU2InducedAction.baseAction (β*a) (q : ℍ) y) := by
    funext y
    unfold action SU2InducedAction.baseAction
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (y : ℍ) (q : ℍ)]
    ring
  rw [he, GibbsConstantShift.law_const_add haar _
    (SU2InducedAction.baseAction_continuous (β*a) (q : ℍ))]
  unfold CompactGibbsContinuity.law tiltLaw SU2InducedAction.baseAction tiltWeight
  simp only [neg_neg]

/-- Haar rotation makes the conditional bond mean independent of q and H. -/
theorem fiber_mean (β a : ℝ) (H : ℍ) (q : UnitQuaternion) :
    response haar (action β a H) bond q = axisMean (2*β*a) := by
  rw [response_eq_expectation haar (action β a H) bond (action_continuous β a H), fiber_law]
  have he : (fun y : UnitQuaternion => bond (q,y)) =
      (fun y : UnitQuaternion => ⟪(y : ℍ),(q : ℍ)⟫) := by
    funext y
    exact real_inner_comm _ _
  rw [he, tiltLaw_inner_mean, tiltMean_rotational, real_inner_self_eq_norm_sq,
    CStarRing.norm_of_mem_unitary q.property]
  simp only [one_pow, mul_one, div_one]
  rw [mul_assoc]

/-- The fully normalized response is independent of every external field H. -/
theorem mean_constant (β a : ℝ) (H : ℍ) : mean β a H = axisMean (2*β*a) := by
  letI := marginal_probability haar haar (action β a H) (action_continuous β a H)
  have h := response_expectation haar haar (action β a H) bond
    (action_continuous β a H) bond_continuous
  simp only [fiber_mean] at h
  simpa only [mean, law, integral_const, probReal_univ, smul_eq_mul, one_mul] using h.symm

theorem mean_direction_zero (β a : ℝ) (H D : ℍ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean β a (H+s • D)) 0 t := by
  simp only [mean_constant]
  exact hasDerivAt_const t _

/-- Constancy of the response is not caused by a constant original observable. -/
theorem bond_centered_lower (β : ℝ) (hβ : 0 ≤ β) (H : ℍ) (m : ℝ) :
    SU2CovarianceEllipticity.floorConstant/(1+12*β)^2 ≤
      ∫ z, (bond z-m)^2 ∂law β 1 H := by
  have hA := action_continuous β 1 H
  have hF : Continuous (fun z => (bond z-m)^2) :=
    (bond_continuous.sub continuous_const).pow 2
  letI := marginal_probability haar haar (action β 1 H) hA
  have hi := (response_continuous haar (action β 1 H) _ hA hF).integrable_of_hasCompactSupport
    (μ := marginal haar haar (action β 1 H)) (HasCompactSupport.of_compactSpace _)
  have hcond (q : UnitQuaternion) :
      SU2CovarianceEllipticity.floorConstant/(1+12*β)^2 ≤
        response haar (action β 1 H) (fun z => (bond z-m)^2) q := by
    rw [response_eq_expectation haar (action β 1 H) _ hA, fiber_law, mul_one]
    have h := SU2TiltMixtureVariance.tilt_centered_lower β hβ (q : ℍ) (q : ℍ)
      (by rw [CStarRing.norm_of_mem_unitary q.property]; norm_num) m
    rw [CStarRing.norm_of_mem_unitary q.property, one_pow, mul_one] at h
    simpa only [bond, real_inner_comm (q : ℍ)] using h
  have h := integral_mono
    (integrable_const (SU2CovarianceEllipticity.floorConstant/(1+12*β)^2)) hi hcond
  rw [response_expectation haar haar (action β 1 H) _ hA hF] at h
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem bond_variance_pos (β : ℝ) (hβ : 0 ≤ β) (H : ℍ) :
    0 < variance bond (law β 1 H) := by
  rw [variance_eq_integral bond_continuous.measurable.aemeasurable]
  apply lt_of_lt_of_le _ (bond_centered_lower β hβ H _)
  exact div_pos SU2CovarianceEllipticity.floorConstant_pos (by positivity)

/-- No positive coefficient times the original bond variance can force
sensitivity in an arbitrary new central field. -/
theorem no_variance_sensitivity (β : ℝ) (hβ : 0 ≤ β) (H D : ℍ)
    (c : ℝ) (hc : 0 < c) :
    ¬ c * variance bond (law β 1 H) ≤ |deriv (fun s : ℝ => mean β 1 (H+s • D)) 0| := by
  rw [(mean_direction_zero β 1 H D 0).deriv, abs_zero]
  exact not_le_of_gt (mul_pos hc (bond_variance_pos β hβ H))

/-- The response family is nevertheless nonconstant in its internal bond coupling.
Thus field blindness does not imply constancy with respect to all exterior parameters. -/
theorem coupling_separation (β : ℝ) (hβ : 1 ≤ β) (H : ℍ) :
    1/4 ≤ mean β 1 H - mean β 0 H := by
  rw [mean_constant, mean_constant, mul_one, mul_zero, axisMean_zero, sub_zero]
  have h := SU2HaarCovariance.axis_concentration (show 0 < 2*β by linarith)
  have hb : 3/(2*(2*β)) ≤ (3/4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(2*β))).mpr
    linarith
  linarith

end
end UnifiedTheory.Clay.YangMills.SU2MovingProbeObstruction
