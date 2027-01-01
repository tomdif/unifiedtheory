import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! The cumulative energy comparison used for an inserted Wilson buffer.
The law can have atoms and no spectral gap is assumed. -/

namespace UnifiedTheory.Clay.YangMills.PhysicalWilsonCumulativeHeat

open MeasureTheory Set

/-- A decreasing preparation gives at least its global mean on every
lower energy interval, in a form valid even when the interval has zero mass. -/
theorem cumulative_preparation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (hmono : Antitone f) (E : ℝ) :
    (∫ x, f x ∂μ) * μ.real (Iic E) ≤ ∫ x in Iic E, f x ∂μ := by
  let s := Iic E
  have hs : MeasurableSet s := measurableSet_Iic
  have hlo : f E * μ.real s ≤ ∫ x in s, f x ∂μ :=
    setIntegral_ge_of_const_le_real hs (measure_ne_top _ _)
      (fun _ hx => hmono hx) hf.integrableOn
  have hhi : (∫ x in sᶜ, f x ∂μ) ≤ μ.real sᶜ * f E := by
    have h := setIntegral_mono_on (s := sᶜ) hf.integrableOn
      ((integrable_const (f E)).integrableOn) hs.compl (fun x hx => by
        apply hmono
        exact (lt_of_not_ge (show ¬ x ≤ E from hx)).le)
    simpa [setIntegral_const, smul_eq_mul] using h
  have hp := measureReal_nonneg (μ := μ) (s := s)
  have hpc := measureReal_nonneg (μ := μ) (s := sᶜ)
  have hleft := mul_le_mul_of_nonneg_right hlo hpc
  have hright := mul_le_mul_of_nonneg_right hhi hp
  rw [probReal_compl_eq_one_sub hs] at hleft hright
  change (∫ x, f x ∂μ) * μ.real s ≤ _
  rw [← integral_add_compl hs hf]
  nlinarith only [hleft, hright]

end UnifiedTheory.Clay.YangMills.PhysicalWilsonCumulativeHeat
