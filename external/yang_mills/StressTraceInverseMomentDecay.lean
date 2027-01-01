import Mathlib

/-! Consequences of a finite inverse sixth moment for the positive-energy
spectral measure. The field-theoretic proof of moment finiteness is separate. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.StressTraceInverseMomentDecay

open MeasureTheory Filter Set Asymptotics
open scoped Topology

private lemma scaled_heat_bound (x : ℝ) (hx : 0 ≤ x) :
    x ^ 6 * Real.exp (-x) ≤ 720 := by
  have h := Real.pow_div_factorial_le_exp x hx 6
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- After the whole zero-energy subspace is removed, a finite inverse sixth
moment makes the heat correlation little-o of the inverse sixth power. -/
theorem heat_isLittleO (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ E ∂μ, 0 < E) (hm : Integrable (fun E : ℝ => (E ^ 6)⁻¹) μ) :
    (fun t : ℝ => ∫ E, Real.exp (-(t * E)) ∂μ) =o[atTop]
      (fun t : ℝ => (t ^ 6)⁻¹) := by
  let F := fun t E : ℝ => (t * E) ^ 6 * Real.exp (-(t * E)) * (E ^ 6)⁻¹
  have hlim : Tendsto (fun t => ∫ E, F t E ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0 : ℝ))
        (fun E => 720 * (E ^ 6)⁻¹) (Eventually.of_forall (fun _ => by dsimp [F]; fun_prop))
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          filter_upwards [hpos] with E hE
          simp only [F, Real.norm_eq_abs, abs_of_nonneg (by positivity :
            0 ≤ (t * E) ^ 6 * Real.exp (-(t * E)) * (E ^ 6)⁻¹)]
          exact mul_le_mul_of_nonneg_right (scaled_heat_bound _ (mul_nonneg ht hE.le))
            (by positivity)) (hm.const_mul 720) (by
          filter_upwards [hpos] with E hE
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
            (tendsto_id.atTop_mul_const hE)
          simpa [F, Function.comp_def] using h.mul_const (E ^ 6)⁻¹))
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [ht.ne']
  · apply hlim.congr'
    filter_upwards with t
    rw [div_inv_eq_mul, mul_comm _ (t ^ 6), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hpos] with E hE
    dsimp [F]
    field_simp [hE.ne']

/-- The relative positive-band mass tends to zero at the sixth power
endpoint. The closed upper endpoint includes any atom at the cutoff. -/
theorem lowBand_isLittleO (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ E ∂μ, 0 < E) (hm : Integrable (fun E : ℝ => (E ^ 6)⁻¹) μ) :
    (fun u : ℝ => μ.real (Ioc 0 u)) =o[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ 6) := by
  let F := fun u : ℝ => (Ioc 0 u).indicator (fun _ : ℝ => (u ^ 6)⁻¹)
  have hlim : Tendsto (fun u => ∫ E, F u E ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0 : ℝ))
        (fun E => (E ^ 6)⁻¹) (Eventually.of_forall (fun _ =>
          (stronglyMeasurable_const.indicator measurableSet_Ioc).aestronglyMeasurable))
        (by
          filter_upwards with u
          filter_upwards [hpos] with E hE
          by_cases hi : E ∈ Ioc 0 u
          · rw [show F u E = (u ^ 6)⁻¹ from indicator_of_mem hi _, Real.norm_eq_abs,
                abs_of_nonneg (by positivity : 0 ≤ (u ^ 6)⁻¹)]
            exact inv_anti₀ (pow_pos hE 6) (pow_le_pow_left₀ hE.le hi.2 6)
          · rw [show F u E = 0 from indicator_of_notMem hi _, norm_zero]
            positivity) hm (by
          filter_upwards [hpos] with E hE
          apply tendsto_const_nhds.congr'
          filter_upwards [(eventually_lt_nhds hE).filter_mono nhdsWithin_le_nhds] with u hu
          exact (indicator_of_notMem (fun hi : E ∈ Ioc 0 u => (not_le_of_gt hu) hi.2) _).symm))
  apply isLittleO_of_tendsto'
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun hz => False.elim ((pow_ne_zero 6 (ne_of_gt hu)) hz)
  · apply hlim.congr'
    filter_upwards with u
    rw [show F u = (Ioc 0 u).indicator (fun _ : ℝ => (u ^ 6)⁻¹) from rfl,
        integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [smul_eq_mul, div_eq_mul_inv]

#print axioms heat_isLittleO
#print axioms lowBand_isLittleO

end UnifiedTheory.Clay.YangMills.StressTraceInverseMomentDecay
