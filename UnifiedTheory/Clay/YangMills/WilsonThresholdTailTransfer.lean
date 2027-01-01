import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Second-moment estimates for the two threshold tails of a Wilson count
and a sum of local conditional expectations. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonThresholdTailTransfer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem tail_cost {s : Set X} (hs : MeasurableSet s)
    {W : X → ℝ} {m p d : ℝ} (hp : p ≤ μ.real s)
    (hi : Integrable (fun x => (W x - m)^2) μ)
    (h : ∀ x ∈ s, d^2 ≤ (W x - m)^2) :
    p * d^2 ≤ ∫ x, (W x - m)^2 ∂μ := by
  calc
    p * d^2 ≤ μ.real s * d^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg d)
    _ = ∫ _ in s, d^2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, (W x - m)^2 ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hs h
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _)

/-- A lower bound about every center, including the mean of another observable. -/
theorem second_moment_from_opposite_tails {W : X → ℝ} (hW : Measurable W)
    {u d p : ℝ} (hd : 0 ≤ d) (m : ℝ)
    (hi : Integrable (fun x => (W x - m)^2) μ)
    (hl : p ≤ μ.real {x | W x ≤ u - d}) (hr : p ≤ μ.real {x | u + d ≤ W x}) :
    p * d^2 ≤ ∫ x, (W x - m)^2 ∂μ := by
  rcases le_total m u with h | h
  · refine tail_cost (measurableSet_le measurable_const hW) hr hi fun x hx => ?_
    change u + d ≤ W x at hx
    exact pow_le_pow_left₀ hd (by linarith) 2
  · refine tail_cost (measurableSet_le hW measurable_const) hl hi fun x hx => ?_
    change W x ≤ u - d at hx
    have hh : d^2 ≤ (m - W x)^2 := pow_le_pow_left₀ hd (by linarith) 2
    linarith only [hh, show (m - W x)^2 = (W x - m)^2 by ring]

/-- Two separated count tails force fluctuations in any predictor whose
squared error is small. The predictor may use an entire spacetime collar. -/
theorem predictor_second_moment {W Y : X → ℝ} (hW : Measurable W)
    {u d p : ℝ} (hd : 0 ≤ d) (m : ℝ)
    (hcount : Integrable (fun x => (W x - m)^2) μ)
    (herr : Integrable (fun x => (W x - Y x)^2) μ)
    (hpred : Integrable (fun x => (Y x - m)^2) μ)
    (hl : p ≤ μ.real {x | W x ≤ u - d}) (hr : p ≤ μ.real {x | u + d ≤ W x}) :
    p * d^2 / 2 - (∫ x, (W x - Y x)^2 ∂μ) ≤ ∫ x, (Y x - m)^2 ∂μ := by
  have hupper := integral_mono hcount ((herr.add hpred).const_mul 2)
    (fun x => show (W x - m)^2 ≤ 2 * ((W x - Y x)^2 + (Y x - m)^2) by
      nlinarith only [sq_nonneg (W x - 2 * Y x + m)])
  simp only [Pi.add_apply] at hupper
  rw [integral_const_mul, integral_add herr hpred] at hupper
  linarith [second_moment_from_opposite_tails hW hd m hcount hl hr]

end UnifiedTheory.Clay.YangMills.WilsonThresholdTailTransfer
