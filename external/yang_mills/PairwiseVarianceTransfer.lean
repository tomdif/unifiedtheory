import NoiseObservableComparison

/- A law-sensitive variance bound from average pairwise chi-square cost.
The output variance is the actual joint-law variance. No external reference
law or pointwise comparison to the output density appears in the coefficient. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPairwiseVarianceTransfer
open YM.RG MeasureTheory Set Filter
open ExternalBoundedKernelTransfer ExternalBoundedLocalCovariance ExternalSeparatedPlaquetteContraction

section Envelopes
variable {X : Type*} [MeasurableSpace X]

theorem envelope_sub {F H : X → ℝ} (hF : Envelope F) (hH : Envelope H) : Envelope (fun x => F x-H x) := by
  simpa only [sub_eq_add_neg] using hF.add hH.neg

theorem envelope_sqrt {F : X → ℝ} (hF : Envelope F) : Envelope (fun x => Real.sqrt (F x)) := by
  refine ⟨Real.continuous_sqrt.measurable.comp hF.meas, Real.sqrt hF.cost.choose, fun x => ?_⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self (F x)).trans (hF.cost.choose_spec x))

theorem envelope_inverse {F : X → ℝ} (hF : Envelope F) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ F x) : Envelope (fun x => (F x)⁻¹) := by
  refine ⟨hF.meas.inv, a⁻¹, fun x => ?_⟩
  rw [norm_inv, Real.norm_of_nonneg (ha.le.trans (hlo x))]
  simpa only [one_div] using one_div_le_one_div_of_le ha (hlo x)
end Envelopes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem envelope_integral_right (ν : Measure Y) [IsProbabilityMeasure ν]
    {H : X × Y → ℝ} (hH : Envelope H) : Envelope (fun x => ∫ y, H (x,y) ∂ν) := by
  refine ⟨hH.meas.stronglyMeasurable.integral_prod_right'.measurable, hH.cost.choose, fun x => ?_⟩
  have hh := norm_integral_le_of_norm_le (μ := ν) (integrable_const (hH.cost.choose : ℝ))
    (Eventually.of_forall (fun y => hH.cost.choose_spec (x,y)))
  simpa only [integral_const, probReal_univ, one_smul] using hh

variable (μ : Measure X) [IsProbabilityMeasure μ] (π : Measure Y) [IsProbabilityMeasure π]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasure π := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SigmaFinite π := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance
local instance : SFinite π := by infer_instance

variable (K : X → Y → ℝ)

def mean (F : Y → ℝ) (x : X) : ℝ := ∫ y, K x y*F y ∂π

def pairCost (x : X) : ℝ := ∫ z : X × Y, (K x z.2-K z.1 z.2)^2 / K z.1 z.2 ∂μ.prod π

def pairBudget : ℝ := ∫ x, pairCost μ π K x ∂μ

def outputSquare (F : Y → ℝ) : ℝ :=
  ∫ z : X × Y, K z.1 z.2*(F z.2-(∫ x, mean π K F x ∂μ))^2 ∂μ.prod π

variable (hK : Envelope (fun z : X × Y => K z.1 z.2))
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x y, a ≤ K x y)
    (hmass : ∀ x, (∫ y, K x y ∂π)=1)

include hK in
theorem mean_envelope (F : Y → ℝ) (hF : Envelope F) : Envelope (mean π K F) :=
  envelope_integral_right π (hK.mul (envelope_comp hF measurable_snd))

include hK ha hlo in
theorem pairIntegrand_envelope : Envelope (fun z : X × (X × Y) =>
    (K z.1 z.2.2-K z.2.1 z.2.2)^2 / K z.2.1 z.2.2) := by
  have h1 : Envelope (fun z : X × (X × Y) => K z.1 z.2.2) :=
    envelope_comp hK (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h2 : Envelope (fun z : X × (X × Y) => K z.2.1 z.2.2) := envelope_comp hK measurable_snd
  simpa only [div_eq_mul_inv] using (envelope_square (envelope_sub h1 h2)).mul
    (envelope_inverse h2 a ha (fun z => hlo z.2.1 z.2.2))

include hK ha hlo in
theorem pairCost_envelope : Envelope (pairCost μ π K) :=
  envelope_integral_right (μ.prod π) (pairIntegrand_envelope K hK a ha hlo)

include ha hlo in
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure π] in
theorem pairBudget_nonneg : 0 ≤ pairBudget μ π K :=
  integral_nonneg (fun _ => integral_nonneg (fun z => div_nonneg (sq_nonneg _) (ha.le.trans (hlo z.1 z.2))))

include hK ha hlo in
theorem pairCost_iterated (x : X) : pairCost μ π K x =
    ∫ w, ∫ y, (K x y-K w y)^2/K w y ∂π ∂μ := by
  have hh : Envelope (fun z : X × Y => (K x z.2-K z.1 z.2)^2/K z.1 z.2) :=
    envelope_comp (pairIntegrand_envelope K hK a ha hlo) (measurable_const.prodMk measurable_id)
  exact integral_prod _ (hh.integrable (μ.prod π))

include hK hmass in
theorem mean_difference_integral (F : Y → ℝ) (hF : Envelope F) (x w : X) (m : ℝ) :
    (∫ y, (K x y-K w y)*(F y-m) ∂π) = mean π K F x-mean π K F w := by
  have he (y : Y) : (K x y-K w y)*(F y-m) = K x y*F y-K w y*F y-m*K x y+m*K w y := by ring
  have hx : Envelope (K x) := envelope_comp hK (measurable_const.prodMk measurable_id)
  have hw : Envelope (K w) := envelope_comp hK (measurable_const.prodMk measurable_id)
  have hi1 : Integrable (fun y => K x y*F y-K w y*F y) π := ((hx.mul hF).integrable π).sub ((hw.mul hF).integrable π)
  have hi2 : Integrable (fun y => K x y*F y-K w y*F y-m*K x y) π := hi1.sub ((hx.integrable π).const_mul m)
  simp_rw [he]
  rw [integral_add hi2 ((hw.integrable π).const_mul m), integral_sub hi1 ((hx.integrable π).const_mul m),
    integral_sub ((hx.mul hF).integrable π) ((hw.mul hF).integrable π), integral_const_mul, integral_const_mul,
    hmass x, hmass w]
  unfold mean
  ring

include hK ha hlo hmass in
/-- The pair cost controls variance about the true output mean. Its lower
bound assumption only justifies inverses and integrability; it does not
enter the final coefficient. -/
theorem variance_pairwise (F : Y → ℝ) (hF : Envelope F) :
    variance μ (mean π K F) ≤ pairBudget μ π K * outputSquare μ π K F := by
  let m := ∫ x, mean π K F x ∂μ
  have hA := mean_envelope π K hK F hF
  have hC := pairCost_envelope μ π K hK a ha hlo
  have hp (x : X) : (mean π K F x-m)^2 ≤ pairCost μ π K x*outputSquare μ π K F := by
    let d : X × Y → ℝ := fun z => K x z.2-K z.1 z.2
    let f : X × Y → ℝ := fun z => d z / Real.sqrt (K z.1 z.2)
    let g : X × Y → ℝ := fun z => Real.sqrt (K z.1 z.2)*(F z.2-m)
    have hd : Envelope d := envelope_sub
      (envelope_comp hK (measurable_const.prodMk measurable_snd)) hK
    have hf : Envelope f := by
      simpa only [f, div_eq_mul_inv] using hd.mul (envelope_inverse (envelope_sqrt hK)
        (Real.sqrt a) (Real.sqrt_pos.mpr ha) (fun z => Real.sqrt_le_sqrt (hlo z.1 z.2)))
    have hg : Envelope g := (envelope_sqrt hK).mul (envelope_comp (envelope_center hF m) measurable_snd)
    have hc := covariance_cauchy_square (μ.prod π) f g (envelope_memLp hf _) (envelope_memLp hg _)
    have hfg (z : X × Y) : f z*g z = d z*(F z.2-m) := by
      dsimp [f,g]
      field_simp [(Real.sqrt_pos.mpr (ha.trans_le (hlo z.1 z.2))).ne']
    have hleft : (∫ z, f z*g z ∂μ.prod π) = mean π K F x-m := by
      simp_rw [hfg]
      rw [integral_prod (fun z : X × Y => d z*(F z.2-m))
        ((hd.mul (envelope_comp (envelope_center hF m) measurable_snd)).integrable (μ.prod π))]
      change (∫ w, ∫ y, (K x y-K w y)*(F y-m) ∂π ∂μ) = _
      simp_rw [mean_difference_integral π K hK hmass F hF x]
      rw [integral_sub (integrable_const _) (hA.integrable μ), integral_const, probReal_univ, one_smul]
    have hf2 (z : X × Y) : f z^2 = (K x z.2-K z.1 z.2)^2/K z.1 z.2 := by
      dsimp [f,d]
      rw [div_pow, Real.sq_sqrt (ha.le.trans (hlo z.1 z.2))]
    have hg2 (z : X × Y) : g z^2 = K z.1 z.2*(F z.2-m)^2 := by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (ha.le.trans (hlo z.1 z.2))]
    rw [hleft] at hc
    simpa only [hf2,hg2,pairCost,outputSquare,m] using hc
  have hi : Integrable (fun x => (mean π K F x-m)^2) μ :=
    (envelope_square (envelope_center hA m)).integrable μ
  have hh := integral_mono hi ((hC.integrable μ).mul_const (outputSquare μ π K F)) hp
  rw [integral_mul_const] at hh
  exact hh

end UnifiedTheory.Clay.YangMills.ExternalPairwiseVarianceTransfer
