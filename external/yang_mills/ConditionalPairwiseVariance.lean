import GaugeAlignedContraction

/- Conditional centering bounds retained variance against the variance
removed by the channel, yielding D/(1+D) instead of D. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalConditionalPairwiseVariance
open YM.RG MeasureTheory Set Filter
open ExternalBoundedKernelTransfer ExternalBoundedLocalCovariance ExternalSeparatedPlaquetteContraction
open ExternalPairwiseVarianceTransfer ExternalAlignedPairwiseVariance

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : Measure Y) [IsProbabilityMeasure π]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasure π := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SigmaFinite π := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance
local instance : SFinite π := by infer_instance

variable (K : X → Y → ℝ)

def conditionalSquare (F : Y → ℝ) : ℝ :=
  ∫ z : X × Y, K z.1 z.2*(F z.2-mean π K F z.1)^2 ∂μ.prod π

variable (hK : Envelope (fun z : X × Y => K z.1 z.2))
    (hmass : ∀ x, (∫ y, K x y ∂π)=1)

include hK hmass in
theorem mean_centered_formula (F : Y → ℝ) (hF : Envelope F) (b : ℝ) (x : X) :
    mean π K (fun y => (F y-b)^2) x = mean π K (fun y => F y^2) x-2*b*mean π K F x+b^2 := by
  have hx : Envelope (K x) := envelope_comp hK (measurable_const.prodMk measurable_id)
  have hi1 := (hx.mul (envelope_square hF)).integrable π
  have hi2 := ((hx.mul hF).integrable π).const_mul (2*b)
  have hi3 := (hx.integrable π).const_mul (b^2)
  have he (y : Y) : K x y*(F y-b)^2=K x y*F y^2-(2*b)*(K x y*F y)+b^2*K x y := by ring
  unfold mean
  simp_rw [he]
  have hs : Integrable (fun y => K x y*F y^2-(2*b)*(K x y*F y)) π := hi1.sub hi2
  rw [integral_add hs hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hmass, mul_one]

include hK hmass in
theorem variance_decomposition (F : Y → ℝ) (hF : Envelope F) :
    outputSquare μ π K F = conditionalSquare μ π K F+variance μ (mean π K F) := by
  let m := ∫ x, mean π K F x ∂μ
  have hA := mean_envelope π K hK F hF
  have hdiff : Envelope (fun z : X × Y => F z.2-mean π K F z.1) :=
    envelope_sub (envelope_comp hF measurable_snd) (envelope_comp hA measurable_fst)
  have hcond := hK.mul (envelope_square hdiff)
  have hout := hK.mul (envelope_comp (envelope_square (envelope_center hF m)) measurable_snd)
  have hc := envelope_integral_right π hcond
  have hv := envelope_square (envelope_center hA m)
  have he (x : X) : mean π K (fun y => (F y-m)^2) x=
      mean π K (fun y => (F y-mean π K F x)^2) x+(mean π K F x-m)^2 := by
    rw [mean_centered_formula π K hK hmass F hF, mean_centered_formula π K hK hmass F hF]
    ring
  unfold outputSquare conditionalSquare variance
  rw [integral_prod _ (hout.integrable (μ.prod π)), integral_prod _ (hcond.integrable (μ.prod π)),
    ← integral_add (hc.integrable μ) (hv.integrable μ)]
  apply integral_congr_ae
  filter_upwards with x
  exact he x

variable (R : X × X → X) (hR : Measurable R)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x y, a ≤ K x y)

include ha hlo in
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure π] in
theorem alignedBudget_nonneg : 0 ≤ alignedBudget μ π K R :=
  integral_nonneg (fun _ => integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (ha.le.trans (hlo _ _))))

include hK hR ha hlo hmass in
theorem variance_aligned_loss (F : Y → ℝ) (hF : Envelope F)
    (hmean : ∀ x w, mean π K F (R (x,w))=mean π K F w)
    (hcenter : ∀ x w b, mean π K (fun y => (F y-b)^2) (R (x,w))=
      mean π K (fun y => (F y-b)^2) w) :
    variance μ (mean π K F) ≤ alignedBudget μ π K R * conditionalSquare μ π K F := by
  let m := ∫ x, mean π K F x ∂μ
  have hA := mean_envelope π K hK F hF
  have hC := alignedCost_envelope μ π K R hK hR a ha hlo
  have hp (x : X) : (mean π K F x-m)^2 ≤ alignedCost μ π K R x*conditionalSquare μ π K F := by
    let L : X × Y → ℝ := fun z => K (R (x,z.1)) z.2
    let d : X × Y → ℝ := fun z => K x z.2-L z
    let f : X × Y → ℝ := fun z => d z / Real.sqrt (L z)
    let g : X × Y → ℝ := fun z => Real.sqrt (L z)*(F z.2-mean π K F z.1)
    have hL : Envelope L := envelope_comp (representative_envelope K R hK hR)
      (measurable_const.prodMk measurable_id)
    have hd : Envelope d := envelope_sub
      (envelope_comp hK (measurable_const.prodMk measurable_snd)) hL
    have hf : Envelope f := by
      simpa only [f, div_eq_mul_inv] using hd.mul (envelope_inverse (envelope_sqrt hL)
        (Real.sqrt a) (Real.sqrt_pos.mpr ha) (fun z => Real.sqrt_le_sqrt (hlo (R (x,z.1)) z.2)))
    have hdiff : Envelope (fun z : X × Y => F z.2-mean π K F z.1) :=
      envelope_sub (envelope_comp hF measurable_snd) (envelope_comp hA measurable_fst)
    have hg : Envelope g := (envelope_sqrt hL).mul hdiff
    have hc := covariance_cauchy_square (μ.prod π) f g (envelope_memLp hf _) (envelope_memLp hg _)
    have hfg (z : X × Y) : f z*g z = d z*(F z.2-mean π K F z.1) := by
      have hz : Real.sqrt (L z) ≠ 0 := (Real.sqrt_pos.mpr (ha.trans_le (hlo (R (x,z.1)) z.2))).ne'
      dsimp [f,g]
      field_simp [hz]
    have hleft : (∫ z, f z*g z ∂μ.prod π) = mean π K F x-m := by
      simp_rw [hfg]
      rw [integral_prod (fun z : X × Y => d z*(F z.2-mean π K F z.1))
        ((hd.mul hdiff).integrable (μ.prod π))]
      change (∫ w, ∫ y, (K x y-K (R (x,w)) y)*(F y-mean π K F w) ∂π ∂μ) = _
      simp_rw [mean_difference_integral π K hK hmass F hF x, hmean]
      rw [integral_sub (integrable_const _) (hA.integrable μ), integral_const, probReal_univ, one_smul]
    have hf2 (z : X × Y) : f z^2 = (K x z.2-K (R (x,z.1)) z.2)^2/K (R (x,z.1)) z.2 := by
      dsimp [f,d]
      rw [div_pow, Real.sq_sqrt (ha.le.trans (hlo (R (x,z.1)) z.2))]
    have hg2 (z : X × Y) : g z^2 = L z*(F z.2-mean π K F z.1)^2 := by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (ha.le.trans (hlo (R (x,z.1)) z.2))]
    have hright : (∫ z, g z^2 ∂μ.prod π)=conditionalSquare μ π K F := by
      simp_rw [hg2]
      have hFc := envelope_square hdiff
      have hi := (hL.mul hFc).integrable (μ.prod π)
      have ho := (hK.mul hFc).integrable (μ.prod π)
      change (∫ z : X × Y, L z*(F z.2-mean π K F z.1)^2 ∂μ.prod π)=
        ∫ z : X × Y, K z.1 z.2*(F z.2-mean π K F z.1)^2 ∂μ.prod π
      rw [integral_prod _ hi,integral_prod _ ho]
      apply integral_congr_ae
      filter_upwards with w
      exact hcenter x w (mean π K F w)
    rw [hleft,hright] at hc
    simpa only [hf2,alignedCost] using hc
  have hi := (envelope_square (envelope_center hA m)).integrable μ
  have hh := integral_mono hi ((hC.integrable μ).mul_const (conditionalSquare μ π K F)) hp
  rw [integral_mul_const] at hh
  exact hh

include hK hR ha hlo hmass in
/-- Only a uniform finite bound on D is needed for uniform contraction. -/
theorem variance_aligned_normalized (F : Y → ℝ) (hF : Envelope F)
    (hmean : ∀ x w, mean π K F (R (x,w))=mean π K F w)
    (hcenter : ∀ x w b, mean π K (fun y => (F y-b)^2) (R (x,w))=
      mean π K (fun y => (F y-b)^2) w) :
    variance μ (mean π K F) ≤
      (alignedBudget μ π K R/(1+alignedBudget μ π K R))*outputSquare μ π K F := by
  have hh := variance_aligned_loss μ π K hK hmass R hR a ha hlo F hF hmean hcenter
  have hd := alignedBudget_nonneg μ π K R a ha hlo
  have hv := variance_decomposition μ π K hK hmass F hF
  have hp : 0 < 1+alignedBudget μ π K R := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  nlinarith

end UnifiedTheory.Clay.YangMills.ExternalConditionalPairwiseVariance
