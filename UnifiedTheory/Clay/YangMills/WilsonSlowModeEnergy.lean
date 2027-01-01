/-
An actual-model estimate for the spatial plaquette action carried by slow
transfer modes. The weight is f^2 times the constructed Wilson ground law;
it is not replaced by the vacuum distribution. The constants do not depend
on the spatial period.

This controls average spatial action density, not the Hamiltonian energy or
spatial defect clusters. For gauge-invariant observables the existing raw
step equals the full physical transfer. A coercivity estimate for the remaining
low-field modes, with the correct physical-time scaling, is still missing.
-/
import UnifiedTheory.Clay.YangMills.WilsonHighFieldReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonSlowModeEnergy
noncomputable section
open MeasureTheory Filter WilsonTimeSlab WilsonSlabOperator WilsonGroundHeatBath
open WilsonPhysicalVariance WilsonHighFieldNormalization WilsonHighFieldDecay
open WilsonHighFieldReduction CompactDensityEntropy
open WilsonSingleLinkStaples (character)
open scoped Topology

variable (n : ℕ) [NeZero n]

def density (u : Slice n) : ℝ := potential character 2 u / links n

theorem density_continuous : Continuous (density n) :=
  (WilsonHighFieldSector.potentialMap n).continuous.div_const _

theorem density_bounds (u : Slice n) : 0 ≤ density n u ∧ density n u ≤ 4 := by
  have hp := WilsonSlabBounds.potential_bounds n u
  have hl : links n = 3 * (Fintype.card (SpatialVertex n) : ℝ) := by
    simp [links, Fintype.card_prod, mul_comm]
  constructor
  · exact div_nonneg hp.1 (links_pos n).le
  · apply (div_le_iff₀ (links_pos n)).mpr
    rw [hl]
    linarith

/-- The action density seen by a mode, retaining its squared amplitude. -/
def moment (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) : ℝ :=
  ∫ u, density n u * (f u)^2 ∂groundLaw n β hβ

theorem moment_nonneg (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    0 ≤ moment n β hβ f :=
  integral_nonneg fun u => mul_nonneg (density_bounds n u).1 (sq_nonneg _)

/-- A deterministic cutoff decomposition, with no distributional assumption. -/
theorem moment_le_cutoff (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (hr : 0 < r)
    (f : C(Slice n, ℝ)) :
    moment n β hβ f ≤ 2*r*mass n β hβ f +
      4*mass n β hβ (energyCutoff n r*f) := by
  letI := groundLaw_probability n β hβ
  have hp u : density n u * (f u)^2 ≤
      2*r*(f u)^2 + 4*((energyCutoff n r*f) u)^2 := by
    by_cases hu : 2*r*links n ≤ potential character 2 u
    · simp only [ContinuousMap.mul_apply, energyCutoff_one n r hr u hu, one_mul]
      have hh := mul_le_mul_of_nonneg_right (density_bounds n u).2 (sq_nonneg (f u))
      nlinarith [sq_nonneg (f u)]
    · have hd : density n u ≤ 2*r :=
        (div_le_iff₀ (links_pos n)).mpr (le_of_lt (lt_of_not_ge hu))
      have hh := mul_le_mul_of_nonneg_right hd (sq_nonneg (f u))
      nlinarith [sq_nonneg ((energyCutoff n r*f) u)]
  have hi := integral_mono
    (continuous_integrable (groundLaw n β hβ) _ ((density_continuous n).mul (f.continuous.pow 2)))
    (((continuous_integrable (groundLaw n β hβ) _ (f.continuous.pow 2)).const_mul (2*r)).add
      ((continuous_integrable (groundLaw n β hβ) _
        ((energyCutoff n r*f).continuous.pow 2)).const_mul 4)) hp
  simp only [Pi.add_apply, Pi.mul_apply] at hi
  rw [integral_add, integral_const_mul, integral_const_mul] at hi
  · exact hi
  · exact (continuous_integrable (groundLaw n β hβ) _ (f.continuous.pow 2)).const_mul (2*r)
  · exact (continuous_integrable (groundLaw n β hβ) _
      ((energyCutoff n r*f).continuous.pow 2)).const_mul 4

def errorEnvelope (β : ℝ) : ℝ := 2*shrinkingThreshold β + 8/β

/-- Uniform in spatial period and in the observable. The defect is paid by
the actual transfer loss, and the remainder tends to zero at weak coupling. -/
theorem moment_le_loss (β : ℝ) (hβ : 1 ≤ β) (f : C(Slice n, ℝ)) :
    moment n β (by linarith : 0 ≤ β) f ≤
      errorEnvelope β * mass n β (by linarith : 0 ≤ β) f +
        8 * loss n β (by linarith : 0 ≤ β) f := by
  have hb : 0 < β := by linarith
  have hm := moment_le_cutoff n β hb.le (shrinkingThreshold β)
    (shrinkingThreshold_pos β hb) f
  have hl := shrinking_localization n β hβ f
  unfold errorEnvelope
  rw [show 8/β = 4*(2/β) by ring]
  nlinarith

/-- Normalized or unnormalized slow states have small average spatial action.
This is not yet a lower bound on their transfer loss. -/
theorem slow_mode_moment (β : ℝ) (hβ : 1 ≤ β) (δ : ℝ) (f : C(Slice n, ℝ))
    (hslow : loss n β (by linarith : 0 ≤ β) f ≤
      δ * mass n β (by linarith : 0 ≤ β) f) :
    moment n β (by linarith : 0 ≤ β) f ≤
      (errorEnvelope β + 8*δ) * mass n β (by linarith : 0 ≤ β) f := by
  have h := moment_le_loss n β hβ f
  nlinarith

omit n [NeZero n] in
theorem errorEnvelope_tendsto : Tendsto errorEnvelope atTop (𝓝 0) := by
  have hi : Tendsto (fun β : ℝ => 8/β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (8 : ℝ)
  simpa only [errorEnvelope, mul_zero, add_zero] using
    (shrinkingThreshold_tendsto.const_mul 2).add hi

end
end UnifiedTheory.Clay.YangMills.WilsonSlowModeEnergy
