import Mathlib

/-! A finite positive-energy spectral measure with a quadratic upper bound
on its low-energy mass has a lower bound on its mean energy. The independent
physical input is the bound on the distribution function. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.LocalSourceEnergyLowerBound

open MeasureTheory Set Filter

/-- Layer cake up to an arbitrary nonnegative energy cutoff. -/
theorem firstMoment_cutoff (μ : Measure ℝ) [IsFiniteMeasure μ] (k r : ℝ)
    (hr : 0 ≤ r) (hpos : ∀ᵐ E ∂μ, 0 < E) (hm : Integrable (fun E : ℝ => E) μ)
    (hcap : ∀ t ∈ Ioc 0 r, μ.real (Ioc 0 t) ≤ k * t ^ 2) :
    μ.real univ * r - k * r ^ 3 / 3 ≤ ∫ E, E ∂μ := by
  let tail : ℝ → ℝ := fun t => μ.real {E : ℝ | t ≤ min E r}
  have hanti : Antitone tail := by
    intro s t hst
    exact measureReal_mono (fun E hE => hst.trans hE) (measure_ne_top μ _)
  have hsmall : ∀ t : ℝ, μ.real (Iic t) = μ.real (Ioc 0 t) := by
    intro t
    apply measureReal_congr
    filter_upwards [hpos] with E hE
    apply propext
    change E ≤ t ↔ 0 < E ∧ E ≤ t
    exact ⟨fun h => ⟨hE, h⟩, And.right⟩
  have htail : ∀ t ∈ Ioc 0 r, μ.real univ - k * t ^ 2 ≤ tail t := by
    intro t ht
    have heq : μ.real (Ioi t) = μ.real univ - μ.real (Ioc 0 t) := by
      rw [← hsmall, ← measureReal_compl (μ := μ) measurableSet_Iic, compl_Iic]
    calc
      _ ≤ μ.real (Ioi t) := by rw [heq]; linarith [hcap t ht]
      _ ≤ tail t := measureReal_mono (fun E hE => le_min (le_of_lt hE) ht.2)
  have hpoly : Continuous (fun t : ℝ => μ.real univ - k * t ^ 2) := by fun_prop
  have hpolyInt : (∫ t in Ioc 0 r, μ.real univ - k * t ^ 2) =
      μ.real univ * r - k * r ^ 3 / 3 := by
    rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable ..) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hmin : Integrable (fun E : ℝ => min E r) μ := hm.inf (integrable_const r)
  calc
    _ = ∫ t in Ioc 0 r, μ.real univ - k * t ^ 2 := hpolyInt.symm
    _ ≤ ∫ t in Ioc 0 r, tail t := setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp (hpoly.intervalIntegrable ..))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hanti.intervalIntegrable)
      measurableSet_Ioc htail
    _ = ∫ E, min E r ∂μ := (hmin.integral_eq_integral_Ioc_meas_le
      (hpos.mono fun E hE => le_min hE.le hr)
      (Eventually.of_forall fun E => min_le_right E r)).symm
    _ ≤ _ := integral_mono hmin hm (fun E => min_le_left E r)

/-- Optimizing the cutoff gives the constant `2/3`. The mass may vanish. -/
theorem firstMoment_lowerBound (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ)
    (hk : 0 < k) (hpos : ∀ᵐ E ∂μ, 0 < E) (hm : Integrable (fun E : ℝ => E) μ)
    (hcap : ∀ t : ℝ, 0 < t → μ.real (Ioc 0 t) ≤ k * t ^ 2) :
    (2 / 3 : ℝ) * μ.real univ * Real.sqrt (μ.real univ / k) ≤ ∫ E, E ∂μ := by
  let r := Real.sqrt (μ.real univ / k)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = μ.real univ / k := Real.sq_sqrt (by positivity)
  have hmass : k * r ^ 2 = μ.real univ := by rw [hrsq]; field_simp
  have h := firstMoment_cutoff μ k r hr hpos hm (fun t ht => hcap t ht.1)
  change 2 / 3 * μ.real univ * r ≤ _
  calc
    _ = μ.real univ * r - k * r ^ 3 / 3 := by
      rw [← hmass]
      ring
    _ ≤ _ := h

/-- Mean energy per unit mass for a nonzero positive-energy spectral measure. -/
theorem meanEnergy_lowerBound (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ)
    (hk : 0 < k) (hM : 0 < μ.real univ) (hpos : ∀ᵐ E ∂μ, 0 < E)
    (hm : Integrable (fun E : ℝ => E) μ)
    (hcap : ∀ t : ℝ, 0 < t → μ.real (Ioc 0 t) ≤ k * t ^ 2) :
    (2 / 3 : ℝ) * Real.sqrt (μ.real univ / k) ≤ (∫ E, E ∂μ) / μ.real univ := by
  apply (le_div_iff₀ hM).2
  convert firstMoment_lowerBound μ k hk hpos hm hcap using 1
  ring

/-- Unit mass specialization for normalized excited-state spectral laws. -/
theorem probability_firstMoment_lowerBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ)
    (hk : 0 < k) (hpos : ∀ᵐ E ∂μ, 0 < E) (hm : Integrable (fun E : ℝ => E) μ)
    (hcap : ∀ t : ℝ, 0 < t → μ.real (Ioc 0 t) ≤ k * t ^ 2) :
    (2 / 3 : ℝ) * Real.sqrt (1 / k) ≤ ∫ E, E ∂μ := by
  simpa using firstMoment_lowerBound μ k hk hpos hm hcap

#print axioms firstMoment_cutoff
#print axioms firstMoment_lowerBound
#print axioms meanEnergy_lowerBound
#print axioms probability_firstMoment_lowerBound

end UnifiedTheory.Clay.YangMills.LocalSourceEnergyLowerBound
