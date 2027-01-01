import Mathlib

/-! A spectral obstruction to carrying a fixed one-tick loss through a
physical inverse transfer. The measure is the spectral measure of the
inverse-prepared comparison vector on the unit transfer interval. -/

open MeasureTheory Set
namespace WilsonShearInverseClockCost

abbrev TransferInterval := Set.Icc (0 : ℝ) 1

private theorem clockWeight_le (z : TransferInterval) (d : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    (1-(z:ℝ))^2 * (z:ℝ)^d ≤ κ^2 * (z:ℝ)^d + (1-κ)^d := by
  have hz := z.property
  by_cases h : (z:ℝ) ≤ 1-κ
  · have hsq : (1-(z:ℝ))^2 ≤ 1 := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    calc
      _ ≤ 1 * (z:ℝ)^d := mul_le_mul_of_nonneg_right hsq (pow_nonneg hz.1 _)
      _ ≤ (1-κ)^d := by simpa using pow_le_pow_left₀ hz.1 h d
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sq_nonneg κ) (pow_nonneg hz.1 _))
  · have hsq : (1-(z:ℝ))^2 ≤ κ^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hz.2) (by linarith) 2
    calc
      _ ≤ κ^2 * (z:ℝ)^d := mul_le_mul_of_nonneg_right hsq (pow_nonneg hz.1 _)
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hκ₁) d)

/-- A fixed part of the squared loss above the near-one contribution
costs an exponential factor in the total inverse-prepared spectral mass.
This applies to arbitrary finite spectral measures, including atomic ones. -/
theorem inverse_clock_cost (μ : Measure TransferInterval) [IsFiniteMeasure μ]
    (d : ℕ) {κ bound loss : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hbound : (∫ z : TransferInterval, (z:ℝ)^d ∂μ) ≤ bound)
    (hloss : loss ≤ ∫ z : TransferInterval, (1-(z:ℝ))^2 * (z:ℝ)^d ∂μ) :
    (loss - κ^2 * bound) / (1-κ)^d ≤ μ.real univ := by
  have hi {f : TransferInterval → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (μ := μ)
    (f := fun z : TransferInterval => (1-(z:ℝ))^2 * (z:ℝ)^d)
    (g := fun z : TransferInterval => κ^2 * (z:ℝ)^d + (1-κ)^d)
    (hi (by fun_prop)) (hi (by fun_prop)) (fun z => clockWeight_le z d hκ hκ₁.le)
  rw [integral_add (hi (by fun_prop)) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at h
  apply (div_le_iff₀ (pow_pos (sub_pos.mpr hκ₁) d)).mpr
  linarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg κ)]

/-- Positive loss at separation one detects weight in the intermediate
transfer band, uniformly in the spectrum outside this band. -/
theorem intermediate_band (μ : Measure TransferInterval) [IsFiniteMeasure μ]
    {α loss : ℝ} (hα : 0 ≤ α)
    (hloss : loss ≤ ∫ z : TransferInterval, (z:ℝ) * (1-(z:ℝ)) ∂μ) :
    4 * (loss - α * μ.real univ) ≤
      μ.real {z : TransferInterval | (z:ℝ) ∈ Icc α (1-α)} := by
  let B : Set TransferInterval := {z | (z:ℝ) ∈ Icc α (1-α)}
  have hB : MeasurableSet B := measurable_subtype_coe measurableSet_Icc
  have hi : Integrable (B.indicator (fun _ => (1:ℝ)/4)) μ :=
    (integrable_const _).indicator hB
  have hpt (z : TransferInterval) : (z:ℝ)*(1-(z:ℝ)) ≤
      α + B.indicator (fun _ => (1:ℝ)/4) z := by
    have hz := z.property
    by_cases hb : z ∈ B
    · rw [Set.indicator_of_mem hb]
      nlinarith [sq_nonneg ((z:ℝ)-1/2)]
    · rw [Set.indicator_of_notMem hb, add_zero]
      change ¬ (α ≤ (z:ℝ) ∧ (z:ℝ) ≤ 1-α) at hb
      by_cases h : α ≤ (z:ℝ)
      · have h' : 1-α < (z:ℝ) := lt_of_not_ge (fun h' => hb ⟨h,h'⟩)
        nlinarith [sq_nonneg (1-(z:ℝ))]
      · nlinarith [sq_nonneg (z:ℝ)]
  have hf : Continuous (fun z : TransferInterval => (z:ℝ)*(1-(z:ℝ))) := by fun_prop
  have h := integral_mono (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((integrable_const α).add hi) hpt
  change (∫ z : TransferInterval, (z:ℝ)*(1-(z:ℝ)) ∂μ) ≤
    ∫ z : TransferInterval, α + B.indicator (fun _ => (1:ℝ)/4) z ∂μ at h
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hB,
    setIntegral_const, smul_eq_mul, smul_eq_mul] at h
  change 4 * (loss - α * μ.real univ) ≤ μ.real B
  linarith

#print axioms intermediate_band

#print axioms inverse_clock_cost

end WilsonShearInverseClockCost
