/- Actual one-link integration removes a polynomial fraction of the
variance of one incident physical plaquette. This uses the full-direction
SU(2) conditional covariance floor, rather than an exponential Haar ratio.
The response is generally not another plaquette, so iteration is not asserted. -/
import UnifiedTheory.Clay.YangMills.SU2CovarianceEllipticity
import UnifiedTheory.Clay.YangMills.SU2RetainedCovariance
import UnifiedTheory.Clay.YangMills.WilsonBlockNoiseKernel
import UnifiedTheory.Clay.YangMills.CompactGibbsOscillation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.SU2PlaquetteResponseContraction
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonSingleLinkStaples SU2WilsonConditionalSource SU2WilsonSourceApproximation
open SU2AnnealedVariance SU2RetainedCovariance GibbsCrossCovariance
open SingleLinkWilsonOscillation
open WilsonBlockNoiseKernel (basis)

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

omit [NeZero n] [Fact (1 < n)] in
/-- The single plaquette probe has unit norm for every exterior; unlike a
general weighted source, its staple cannot cancel. -/
theorem basis_staple_norm (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (r : Exterior n Q x μ) :
    ‖exteriorWeightedStaple n x μ r (basis n p)‖ = 1 := by
  simp [exteriorWeightedStaple, weightedStaple, basis, hp]

/-- A uniform lower bound under the literal normalized Wilson conditional. -/
theorem fiber_variance_lower (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) (r : Exterior n Q x μ) :
    Real.exp (-100) / (1 + 12 * β) ^ 2 ≤ fiberVariance n x μ β (basis n p) r := by
  have h := SU2CovarianceEllipticity.wilson_conditional_source_lower
    n x μ β hβ (basis n p) r
  rw [basis_staple_norm n x μ p hp r, one_pow, mul_one] at h
  apply (div_le_iff₀ (by positivity : 0 < (1 + 12 * β) ^ 2)).mpr
  simpa only [fiberVariance, mul_comm] using h

/-- The same loss survives averaging over the actual interacting exterior. -/
theorem removed_variance_lower (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) :
    Real.exp (-100) / (1 + 12 * β) ^ 2 ≤ defect n x μ β (basis n p) (basis n p) := by
  letI := wilsonLaw_probability n Q character character_continuous β 2
  rw [defect_self_eq_annealed]
  have h := integral_mono (integrable_const (Real.exp (-100) / (1 + 12 * β) ^ 2))
    ((originalVariance_continuous n x μ β (basis n p)).integrable_of_hasCompactSupport
      (μ := wilsonLaw n Q character β 2) (HasCompactSupport.of_compactSpace _))
    (fun U => fiber_variance_lower n x μ p hp β hβ (SU2StarEnergy.exterior n x μ U))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

omit [Fact (1 < n)] in
/-- The original physical plaquette takes values in [0,4], so its variance
is at most four under the actual Wilson probability. -/
theorem plaquette_variance_upper (p : PlaquetteIndex n) (β : ℝ) :
    covariance (wilsonLaw n Q character β 2) (source n (basis n p))
      (source n (basis n p)) ≤ 4 := by
  letI := wilsonLaw_probability n Q character character_continuous β 2
  have h := CompactGibbsOscillation.covariance_bound (wilsonLaw n Q character β 2)
    (source n (basis n p)) (source n (basis n p))
    (source_continuous n (basis n p)) (source_continuous n (basis n p))
    0 4 0 4 (by norm_num) (by norm_num)
    (WilsonBlockNoiseKernel.source_basis_bounds n p)
    (WilsonBlockNoiseKernel.source_basis_bounds n p)
  norm_num at h
  exact (le_abs_self _).trans h

/-- A volume-independent polynomial contraction for a genuine incident
plaquette. No all-observable or repeated-layer contraction is claimed. -/
theorem retained_plaquette_contraction (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) :
    covariance (retainedLaw n x μ β) (conditionalSource n x μ β (basis n p))
      (conditionalSource n x μ β (basis n p)) ≤
      (1 - Real.exp (-100) / (4 * (1 + 12 * β) ^ 2)) *
        covariance (wilsonLaw n Q character β 2) (source n (basis n p))
          (source n (basis n p)) := by
  have hl := removed_variance_lower n x μ p hp β hβ
  have hu := plaquette_variance_upper n p β
  unfold defect at hl
  have hpos : 0 ≤ Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) := by positivity
  have hs := mul_le_mul_of_nonneg_left hu hpos
  have he : Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) * 4 =
      Real.exp (-100) / (1 + 12 * β) ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at hs
  nlinarith

theorem contraction_factor_range (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ 1 - Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) ∧
      1 - Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) < 1 := by
  have he : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hd : 0 < 4 * (1 + 12 * β) ^ 2 := by positivity
  have hsmall : Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) ≤ 1 := by
    apply (div_le_one hd).mpr
    nlinarith [sq_nonneg (12 * β)]
  have hpos : 0 < Real.exp (-100) / (4 * (1 + 12 * β) ^ 2) := by positivity
  constructor <;> linarith

end
end UnifiedTheory.Clay.YangMills.SU2PlaquetteResponseContraction
