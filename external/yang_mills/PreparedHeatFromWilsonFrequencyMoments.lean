import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The sharp conversion of a zero/alternating temporal frequency estimate into
an upper bound on one physical transfer step, for an arbitrary spectral law. -/

open MeasureTheory

namespace WilsonFrequencyMoments

theorem transfer_le_affine {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) (hy₁ : y ≤ 1) :
    (1 - y) / (1 + y) ≤ (1 - r) / (1 + r) - (y - r^2 * y⁻¹) / (1 + r)^2 := by
  have hrem :
      (1 - r) / (1 + r) - (y - r^2 * y⁻¹) / (1 + r)^2 - (1 - y) / (1 + y)
        = (1 - y) * (y - r)^2 / (y * (1 + y) * (1 + r)^2) := by
    field_simp [ne_of_gt hy, ne_of_gt (by linarith : 0 < 1 + y),
      ne_of_gt (by linarith : 0 < 1 + r)]
    ring
  have hn : 0 ≤ (1 - y) * (y - r)^2 / (y * (1 + y) * (1 + r)^2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hy₁) (sq_nonneg _)) (by positivity)
  linarith

/-- For the centered spectral law, y = (1 - λ)/(1 + λ), where λ is the
one-tick transfer eigenvalue. The hypothesis is the alternating to zero
frequency inequality with lower bound r². -/
theorem mean_transfer_of_frequency_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (y : X → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hband : ∀ᵐ x ∂μ, 0 < y x ∧ y x ≤ 1)
    (hi : Integrable y μ) (hinv : Integrable (fun x => (y x)⁻¹) μ)
    (htransfer : Integrable (fun x => (1 - y x) / (1 + y x)) μ)
    (hm : r^2 * (∫ x, (y x)⁻¹ ∂μ) ≤ ∫ x, y x ∂μ) :
    (∫ x, (1 - y x) / (1 + y x) ∂μ) ≤ (1 - r) / (1 + r) := by
  have hdiff : Integrable (fun x => y x - r^2 * (y x)⁻¹) μ :=
    hi.sub (hinv.const_mul _)
  have hu := integral_mono_ae htransfer
    ((integrable_const ((1 - r) / (1 + r))).sub (hdiff.div_const ((1 + r)^2)))
    (by
      filter_upwards [hband] with x hx
      exact transfer_le_affine hr hx.1 hx.2)
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (integrable_const _) (hdiff.div_const _), integral_const,
    integral_div, integral_sub hi (hinv.const_mul _), integral_const_mul] at hu
  simpa using hu.trans (by
    simp only [probReal_univ, one_smul]
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)))

end WilsonFrequencyMoments
