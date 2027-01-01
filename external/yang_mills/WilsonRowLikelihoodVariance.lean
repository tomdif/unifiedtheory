import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! Sharp variance control for normalizing a bounded positive perturbation
of one transfer row. All expectations here use the original probability. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace WilsonRowLikelihoodVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem covariance_sq (R f : Ω → ℝ) (hR : MemLp R 2 μ) (hf : MemLp f 2 μ) :
    (cov[R, f; μ])^2 ≤ variance R μ * variance f μ := by
  have quad (t : ℝ) : 0 ≤ variance R μ * (t*t) + (2*cov[R, f; μ])*t + variance f μ := by
    have h := variance_nonneg ((fun z => t * R z) + f) μ
    rw [variance_add (hR.const_mul t) hf, variance_const_mul,
      covariance_const_mul_left] at h
    linarith only [h]
  have d := discrim_le_zero quad
  unfold discrim at d
  nlinarith only [d]

theorem normalized_row_error {l : ℝ} (hl : 0 < l) {R f : Ω → ℝ}
    (hR : MemLp R 2 μ) (hf : MemLp f 2 μ)
    (hb : ∀ᵐ z ∂μ, R z ∈ Set.Icc l 1) :
    ((∫ z, R z * f z ∂μ) / (∫ z, R z ∂μ) - ∫ z, f z ∂μ)^2 ≤
      ((1-l)^2 / (4*l)) * variance f μ := by
  let m := ∫ z, R z ∂μ
  have hm : l ≤ m := by
    simpa [m] using integral_mono_ae (integrable_const l)
      (hR.integrable (by norm_num)) (hb.mono fun _ h => h.1)
  have hmpos : 0 < m := hl.trans_le hm
  have vb : variance R μ ≤ (1-m)*(m-l) :=
    variance_le_sub_mul_sub hb hR.aemeasurable
  have rel : variance R μ / m^2 ≤ (1-l)^2 / (4*l) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hmpos) (by positivity : 0 < 4*l)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right vb (by positivity : 0 ≤ 4*l),
      sq_nonneg ((1+l)*m-2*l)]
  have eqn : (∫ z, R z * f z ∂μ) / m - ∫ z, f z ∂μ = cov[R, f; μ] / m := by
    rw [covariance_eq_sub hR hf]
    change _ = ((∫ z, R z * f z ∂μ) - m * ∫ z, f z ∂μ) / m
    field_simp [hmpos.ne']
  change ((∫ z, R z * f z ∂μ) / m - ∫ z, f z ∂μ)^2 ≤ _
  rw [eqn, div_pow]
  calc
    _ ≤ (variance R μ * variance f μ) / m^2 :=
      div_le_div_of_nonneg_right (covariance_sq R f hR hf) (sq_nonneg m)
    _ = (variance R μ / m^2) * variance f μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right rel (variance_nonneg f μ)

end WilsonRowLikelihoodVariance
