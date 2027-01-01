/- A nonlinear six-staple response can have zero first variation at an
aligned exterior. Its finite rotation response is nevertheless bounded
below quadratically, uniformly for beta >= 1. This is an exact Haar-mean
estimate on this path, not a uniform frame bound for all Wilson exteriors. -/
import UnifiedTheory.Clay.YangMills.SU2ConditionalInfluence
import UnifiedTheory.Clay.YangMills.QuaternionRotationFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2NonlinearResponseRotation
noncomputable section
open SU2HaarTilt SU2InducedAction SU2ConditionalInfluence SU2HaarCovariance
open QuaternionRotationFrame
open scoped Quaternion RealInnerProductSpace

/-- Monotonicity follows from the actual tilted covariance. -/
theorem radial_mean_monotone (β : ℝ) (hβ : 0 ≤ β) :
    Monotone (fun r : ℝ => tiltMean β (r • (1 : ℍ)) 1) := by
  apply monotone_of_hasDerivAt_nonneg
    (fun r => by simpa only [zero_add] using mean_direction_hasDerivAt β 0 1 1 r)
  intro r
  exact mul_nonneg (by positivity) (covariance_self_nonneg β _ 1)

/-- Five fixed staples and one rationally parametrized unit staple. -/
def path (t : ℝ) : ℍ := (5 : ℝ) • (1 : ℍ) + (rotation t 0 : ℍ)

/-- Conditional expectation of the plaquette with the fixed unit staple. -/
def response (β t : ℝ) : ℝ := 2 - 2 * tiltMean β (path t) 1

theorem path_coordinates (t : ℝ) : path t = ⟨5 + cosine t, sine t, 0, 0⟩ := by
  ext <;> simp [path, rotation, axis_zero]

theorem path_norm_square (t : ℝ) : ‖path t‖^2 = (5 + cosine t)^2 + (sine t)^2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, path_coordinates]
  simp [Quaternion.normSq_def', pow_two]

theorem path_norm_bounds (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    5 + cosine t ≤ ‖path t‖ ∧ ‖path t‖ ≤ 6 := by
  have hc := cosine_bounds t ht h1
  have hn := norm_nonneg (path t)
  have hs := path_norm_square t
  have hcircle := circle t
  constructor <;> nlinarith [sq_nonneg (sine t)]

theorem path_inner (t : ℝ) : ⟪path t, (1 : ℍ)⟫ = 5 + cosine t := by
  rw [Quaternion.inner_def, star_one, mul_one, path_coordinates]

theorem sine_lower (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) : t ≤ sine t := by
  unfold sine
  apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  have h := mul_nonneg ht (show 0 ≤ 1-t^2 by nlinarith)
  nlinarith

/-- Rotation changes the direction of the sum even at a trace extremum. -/
theorem projection_deficit (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    t^2 / 72 ≤ 1 - (5 + cosine t) / ‖path t‖ := by
  have hc := cosine_bounds t ht h1
  have hn := path_norm_bounds t ht h1
  have hp : 0 < ‖path t‖ := by linarith
  have hs := path_norm_square t
  have hsin := sine_lower t ht h1
  have hfactor : t^2 ≤ (‖path t‖-(5+cosine t))*(‖path t‖+(5+cosine t)) := by
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left (show ‖path t‖+(5+cosine t) ≤ 12 by linarith)
    (sub_nonneg.mpr hn.1)
  have hscale := mul_le_mul_of_nonneg_left hn.2 (sq_nonneg t)
  rw [show 1-(5+cosine t)/‖path t‖ = (‖path t‖-(5+cosine t))/‖path t‖ by
    field_simp]
  apply (le_div_iff₀ hp).mpr
  nlinarith

theorem mean_six_lower (β : ℝ) (hβ : 1 ≤ β) : 3/4 ≤ axisMean (12*β) := by
  have h := axis_concentration (κ := 12*β) (by positivity)
  have hf : 3 / (2*(12*β)) ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(12*β))).mpr
    linarith
  linarith

theorem response_at_zero (β : ℝ) : response β 0 = 2 - 2*axisMean (12*β) := by
  have hp : path 0 = (6 : ℝ) • (1 : ℍ) := by
    ext <;> norm_num [path_coordinates, cosine, sine]
  rw [response, hp, radial_mean β 6 (by norm_num)]
  ring_nf

theorem response_even (β : ℝ) : Function.Even (response β) := by
  intro t
  have hn : ‖path (-t)‖ = ‖path t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [path_norm_square, path_norm_square, cosine_neg, sine_neg, neg_sq]
  simp only [response, tiltMean_rotational, path_inner, hn, cosine_neg]

/-- A gradient-only lower estimate fails even at the aligned exterior. -/
theorem response_deriv_zero (β : ℝ) : deriv (response β) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (response β) 0
  · have h0 : HasDerivAt (response β) (deriv (response β) 0) (-0) := by
      simpa only [neg_zero] using hd.hasDerivAt
    have h := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
    have he : (fun t => response β (-t)) = response β := funext (response_even β)
    change HasDerivAt (fun t => response β (-t)) (deriv (response β) 0 * -1) 0 at h
    rw [he] at h
    have hu := h.unique hd.hasDerivAt
    linarith
  · exact deriv_zero_of_not_differentiableAt hd

/-- The zero derivative is an actual derivative, not the default value of
`deriv` at a point where differentiability might fail. -/
theorem response_hasDerivAt_zero (β : ℝ) : HasDerivAt (response β) 0 0 := by
  have hc : DifferentiableAt ℝ cosine 0 := by
    unfold cosine
    fun_prop (disch := norm_num)
  have hs : DifferentiableAt ℝ sine 0 := by
    unfold sine
    fun_prop (disch := norm_num)
  have hpath : DifferentiableAt ℝ path 0 := by
    have he : path = fun t => (5+cosine t) • (1 : ℍ) + sine t • imaginaryUnit := by
      funext t
      rw [path_coordinates]
      ext <;> simp [imaginaryUnit]
    rw [he]
    exact ((hc.const_add 5).smul_const (1 : ℍ)).add (hs.smul_const imaginaryUnit)
  have hne : path 0 ≠ 0 := by
    intro h
    have hr := congrArg (fun q : ℍ => q.re) h
    norm_num [path_coordinates, cosine] at hr
  have hn := hpath.norm ℝ hne
  have hm : DifferentiableAt ℝ (fun r : ℝ => tiltMean β (r • (1 : ℍ)) 1) ‖path 0‖ := by
    simpa only [zero_add] using
      (mean_direction_hasDerivAt β 0 1 1 ‖path 0‖).differentiableAt
  have hi := hpath.inner ℝ (differentiableAt_const (1 : ℍ))
  have hdiv := ((hm.comp 0 hn).mul hi).div hn (norm_ne_zero_iff.mpr hne)
  have he : (fun t => tiltMean β (‖path t‖ • (1 : ℍ)) 1 * ⟪path t, (1 : ℍ)⟫ / ‖path t‖) =
      (fun t => tiltMean β (path t) 1) := by
    funext t
    rw [radial_mean β _ (norm_nonneg _), tiltMean_rotational]
  have hd : DifferentiableAt ℝ (fun t => tiltMean β (path t) 1) 0 := by
    change DifferentiableAt ℝ
      (fun t => tiltMean β (‖path t‖ • (1 : ℍ)) 1 * ⟪path t, (1 : ℍ)⟫ / ‖path t‖) 0 at hdiv
    rwa [he] at hdiv
  have hf : DifferentiableAt ℝ (response β) 0 :=
    (differentiableAt_const 2).sub (hd.const_mul 2)
  simpa only [response_deriv_zero] using hf.hasDerivAt

/-- A concrete quadratic lower response at the aligned exterior; no
asymptotic replacement of the normalized Haar integral is used. -/
theorem aligned_response_lower (β : ℝ) (hβ : 1 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    t^2 / 48 ≤ response β t - response β 0 := by
  have hc := cosine_bounds t ht h1
  have hn := path_norm_bounds t ht h1
  have hp : 0 < ‖path t‖ := by linarith
  have hratio0 : 0 ≤ (5+cosine t)/‖path t‖ := div_nonneg (by linarith) hp.le
  have hratio1 : (5+cosine t)/‖path t‖ ≤ 1 := (div_le_one hp).mpr hn.1
  have hm := radial_mean_monotone β (by linarith : 0 ≤ β) hn.2
  dsimp only at hm
  rw [radial_mean β _ (norm_nonneg _), radial_mean β 6 (by norm_num)] at hm
  have hmul := mul_le_mul_of_nonneg_right hm hratio0
  have hlo := mean_six_lower β hβ
  have hdef := projection_deficit t ht h1
  have hmul2 := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hratio1)
  rw [response_at_zero, response, tiltMean_rotational, path_inner]
  change t^2/48 ≤ (2-2*(axisMean (2*β*‖path t‖)*(5+cosine t)/‖path t‖)) -
    (2-2*axisMean (12*β))
  rw [mul_div_assoc]
  have he : 2*β*6 = 12*β := by ring
  rw [he] at hmul
  nlinarith

/-- Choosing the scale required by the surviving-law comparison gives a
polynomial signal on the aligned path, not yet for arbitrary exteriors. -/
theorem coupling_scale_lower (β : ℝ) (hβ : 1 ≤ β) :
    1 / (48*(β+1)^2) ≤ response β (1/(β+1)) - response β 0 := by
  have hb : 0 < β+1 := by linarith
  have h := aligned_response_lower β hβ (1/(β+1)) (by positivity)
    ((div_le_one hb).mpr (by linarith))
  convert h using 1
  field_simp

/-- An exactly balanced sum of the other staples makes rotations of the
target staple alone invisible to this response. Other directions matter. -/
theorem balanced_target_flat (β : ℝ) (B : SU2QuaternionEquivalence.UnitQuaternion) :
    2 - 2*tiltMean β (B : ℍ) (B : ℍ) = 2 - 2*axisMean (2*β) := by
  rw [tiltMean_rotational, real_inner_self_eq_norm_sq,
    CStarRing.norm_of_mem_unitary B.property]
  simp

end
end UnifiedTheory.Clay.YangMills.SU2NonlinearResponseRotation
