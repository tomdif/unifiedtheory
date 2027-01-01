import WilsonKernelNoise

/- The actual output probability measure for an arbitrary input probability
measure. No Wilson-form assumption is made on the input or output. The
pairing formula retains the original normalized StepData density. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPushedLaw
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter

variable (G : Gauge) {c f : Side} (S : StepData c f)

local instance (n : Side) : IsFiniteMeasure (prior G n) := ⟨by simp⟩
local instance (n : Side) : IsFiniteMeasureOnCompacts (prior G n) := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance (n : Side) : SigmaFinite (prior G n) := IsFiniteMeasure.toSigmaFinite _
local instance (n : Side) : SFinite (prior G n) := by infer_instance

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]

local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts μ := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

def pushedDensity (β : ℝ) (V : Config G c) : ℝ := ∫ U, S.density β U V ∂μ

omit [IsProbabilityMeasure μ] in
theorem pushedDensity_nonneg (β : ℝ) (V : Config G c) : 0 ≤ pushedDensity G S μ β V :=
  integral_nonneg (fun U => S.density_positive β U V)

theorem density_joint_integrable (β : ℝ) (h : S.IsKernel β G) :
    Integrable (fun z : Config G f × Config G c => S.density β z.1 z.2) (μ.prod (prior G c)) := by
  obtain ⟨C,hC⟩ := h.bound
  apply Integrable.of_bound h.meas.aestronglyMeasurable C
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_of_nonneg (h.positive z.1 z.2)]
    exact hC z.1 z.2)

theorem pushedDensity_stronglyMeasurable (β : ℝ) (h : S.IsKernel β G) :
    StronglyMeasurable (pushedDensity G S μ β) := h.meas.stronglyMeasurable.integral_prod_left'

theorem pushedDensity_integrable (β : ℝ) (h : S.IsKernel β G) :
    Integrable (pushedDensity G S μ β) (prior G c) := (density_joint_integrable G S μ β h).integral_prod_right

theorem pushedDensity_mass (β : ℝ) (h : S.IsKernel β G) :
    (∫ V, pushedDensity G S μ β V ∂prior G c) = 1 := by
  unfold pushedDensity
  rw [← integral_integral_swap (μ := μ) (ν := prior G c)
    (f := fun (U : Config G f) (V : Config G c) => S.density β U V)
    (density_joint_integrable G S μ β h)]
  simp_rw [h.total]
  simp only [integral_const, probReal_univ, one_smul]

def pushedLaw (β : ℝ) : Measure (Config G c) :=
  (prior G c).withDensity (fun V => ENNReal.ofReal (pushedDensity G S μ β V))

theorem pushedLaw_probability (β : ℝ) (h : S.IsKernel β G) : IsProbabilityMeasure (pushedLaw G S μ β) where
  measure_univ := by
    rw [pushedLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (pushedDensity_integrable G S μ β h)
        (Eventually.of_forall (pushedDensity_nonneg G S μ β)),
      pushedDensity_mass G S μ β h, ENNReal.ofReal_one]

theorem joint_observable_integrable (β : ℝ) (h : S.IsKernel β G) (F : Config G c → ℝ) (hF : Continuous F) :
    Integrable (fun z : Config G f × Config G c => S.density β z.1 z.2*F z.2) (μ.prod (prior G c)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hi := hF.integrable_of_hasCompactSupport (μ := prior G c) (HasCompactSupport.of_compactSpace _)
  have hh := (hi.comp_snd μ).bdd_smul C h.meas.aestronglyMeasurable
    (Eventually.of_forall (fun z => (Real.norm_of_nonneg (h.positive z.1 z.2)).trans_le (hC z.1 z.2)))
  simpa only [smul_eq_mul, Pi.mul_def] using hh

omit μ [IsProbabilityMeasure μ] in
theorem density_observable_integrable (β : ℝ) (U : Config G f)
    (F : Config G c → ℝ) (hF : Continuous F) :
    Integrable (fun V => S.density β U V*F V) (prior G c) := by
  have hd : Continuous (fun V : Config G c => S.density β U V) := by
    unfold StepData.density
    apply continuous_finsetSum
    intro t _
    exact ((S.noise_cont β).comp (continuous_const.prodMk continuous_id)).const_mul _
  exact (hd.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact expectation identity for the actual pushed probability, applicable
again to every later input measure. Integrability is established before Fubini. -/
theorem pushedLaw_integral (β : ℝ) (h : S.IsKernel β G) (F : Config G c → ℝ) (hF : Continuous F) :
    (∫ V, F V ∂pushedLaw G S μ β) = ∫ U, ∫ V, S.density β U V*F V ∂prior G c ∂μ := by
  unfold pushedLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (pushedDensity_stronglyMeasurable G S μ β h).measurable.ennreal_ofReal]
  · have he (V : Config G c) : (ENNReal.ofReal (pushedDensity G S μ β V)).toReal • F V =
        ∫ U, S.density β U V*F V ∂μ := by
      rw [ENNReal.toReal_ofReal (pushedDensity_nonneg G S μ β V), smul_eq_mul, integral_mul_const]
      rfl
    simp_rw [he]
    exact (integral_integral_swap (joint_observable_integrable G S μ β h F hF)).symm
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem pushedLaw_continuous_integrable (β : ℝ) (h : S.IsKernel β G) (F : Config G c → ℝ) (hF : Continuous F) :
    Integrable F (pushedLaw G S μ β) := by
  letI := pushedLaw_probability G S μ β h
  letI : IsFiniteMeasure (pushedLaw G S μ β) := ⟨by simp⟩
  letI : IsFiniteMeasureOnCompacts (pushedLaw G S μ β) := ⟨fun {_} _ => measure_lt_top _ _⟩
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit μ [IsProbabilityMeasure μ] in
/-- On a density input this is precisely the existing upstream push, with
no new normalization or change of tags. -/
theorem pushedDensity_of_density (β : ℝ) (w : Config G f → ℝ)
    (hw : Measurable w) (hw0 : ∀ U, 0 ≤ w U) :
    (fun V => ∫ U, S.density β U V ∂(prior G f).withDensity (fun U => ENNReal.ofReal (w U))) = S.push β w := by
  funext V
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal]
  · unfold StepData.push
    apply integral_congr_ae
    filter_upwards with U
    rw [ENNReal.toReal_ofReal (hw0 U), smul_eq_mul, smul_eq_mul, mul_comm]
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

end UnifiedTheory.Clay.YangMills.ExternalPushedLaw
