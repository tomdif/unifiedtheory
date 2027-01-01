import LocalPairwiseContraction

/- Pairwise comparisons may choose an input representative depending on both
inputs, provided it preserves the observable's first and centered second
moments. No invariance of the input probability measure is required. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalAlignedPairwiseVariance
open YM.RG MeasureTheory Set Filter
open ExternalBoundedKernelTransfer ExternalBoundedLocalCovariance ExternalSeparatedPlaquetteContraction
open ExternalPairwiseVarianceTransfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : Measure Y) [IsProbabilityMeasure π]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasure π := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SigmaFinite π := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance
local instance : SFinite π := by infer_instance

variable (K : X → Y → ℝ) (R : X × X → X)

def alignedCost (x : X) : ℝ :=
  ∫ z : X × Y, (K x z.2-K (R (x,z.1)) z.2)^2/K (R (x,z.1)) z.2 ∂μ.prod π

def alignedBudget : ℝ := ∫ x, alignedCost μ π K R x ∂μ

variable (hK : Envelope (fun z : X × Y => K z.1 z.2)) (hR : Measurable R)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x y, a ≤ K x y)
    (hmass : ∀ x, (∫ y, K x y ∂π)=1)

include hK hR in
theorem representative_envelope : Envelope (fun z : X × (X × Y) => K (R (z.1,z.2.1)) z.2.2) := by
  have hm : Measurable (fun z : X × (X × Y) => (R (z.1,z.2.1),z.2.2)) :=
    (hR.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  simpa only [Function.comp_def] using envelope_comp hK hm

include hK hR ha hlo in
theorem alignedIntegrand_envelope : Envelope (fun z : X × (X × Y) =>
    (K z.1 z.2.2-K (R (z.1,z.2.1)) z.2.2)^2/K (R (z.1,z.2.1)) z.2.2) := by
  have h1 : Envelope (fun z : X × (X × Y) => K z.1 z.2.2) :=
    envelope_comp hK (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h2 := representative_envelope K R hK hR
  simpa only [div_eq_mul_inv] using (envelope_square (envelope_sub h1 h2)).mul
    (envelope_inverse h2 a ha (fun z => hlo (R (z.1,z.2.1)) z.2.2))

include hK hR ha hlo in
theorem alignedCost_envelope : Envelope (alignedCost μ π K R) :=
  envelope_integral_right (μ.prod π) (alignedIntegrand_envelope K R hK hR a ha hlo)

include hK hR ha hlo in
theorem alignedCost_iterated (x : X) : alignedCost μ π K R x =
    ∫ w, ∫ y, (K x y-K (R (x,w)) y)^2/K (R (x,w)) y ∂π ∂μ := by
  have hh : Envelope (fun z : X × Y => (K x z.2-K (R (x,z.1)) z.2)^2/K (R (x,z.1)) z.2) :=
    envelope_comp (alignedIntegrand_envelope K R hK hR a ha hlo) (measurable_const.prodMk measurable_id)
  exact integral_prod _ (hh.integrable (μ.prod π))

include hK hR ha hlo hmass in
/-- An adaptive representative is allowed without changing the input law.
Preservation of the observable's moments identifies the true output variance. -/
theorem variance_aligned (F : Y → ℝ) (hF : Envelope F)
    (hmean : ∀ x w, mean π K F (R (x,w))=mean π K F w)
    (hcenter : ∀ x w b, mean π K (fun y => (F y-b)^2) (R (x,w))=
      mean π K (fun y => (F y-b)^2) w) :
    variance μ (mean π K F) ≤ alignedBudget μ π K R * outputSquare μ π K F := by
  let m := ∫ x, mean π K F x ∂μ
  have hA := mean_envelope π K hK F hF
  have hC := alignedCost_envelope μ π K R hK hR a ha hlo
  have hp (x : X) : (mean π K F x-m)^2 ≤ alignedCost μ π K R x*outputSquare μ π K F := by
    let L : X × Y → ℝ := fun z => K (R (x,z.1)) z.2
    let d : X × Y → ℝ := fun z => K x z.2-L z
    let f : X × Y → ℝ := fun z => d z / Real.sqrt (L z)
    let g : X × Y → ℝ := fun z => Real.sqrt (L z)*(F z.2-m)
    have hL : Envelope L := envelope_comp (representative_envelope K R hK hR)
      (measurable_const.prodMk measurable_id)
    have hd : Envelope d := envelope_sub
      (envelope_comp hK (measurable_const.prodMk measurable_snd)) hL
    have hf : Envelope f := by
      simpa only [f, div_eq_mul_inv] using hd.mul (envelope_inverse (envelope_sqrt hL)
        (Real.sqrt a) (Real.sqrt_pos.mpr ha) (fun z => Real.sqrt_le_sqrt (hlo (R (x,z.1)) z.2)))
    have hg : Envelope g := (envelope_sqrt hL).mul (envelope_comp (envelope_center hF m) measurable_snd)
    have hc := covariance_cauchy_square (μ.prod π) f g (envelope_memLp hf _) (envelope_memLp hg _)
    have hfg (z : X × Y) : f z*g z = d z*(F z.2-m) := by
      have hz : Real.sqrt (L z) ≠ 0 := (Real.sqrt_pos.mpr (ha.trans_le (hlo (R (x,z.1)) z.2))).ne'
      dsimp [f,g]
      field_simp [hz]
    have hleft : (∫ z, f z*g z ∂μ.prod π) = mean π K F x-m := by
      simp_rw [hfg]
      rw [integral_prod (fun z : X × Y => d z*(F z.2-m))
        ((hd.mul (envelope_comp (envelope_center hF m) measurable_snd)).integrable (μ.prod π))]
      change (∫ w, ∫ y, (K x y-K (R (x,w)) y)*(F y-m) ∂π ∂μ) = _
      simp_rw [mean_difference_integral π K hK hmass F hF x, hmean]
      rw [integral_sub (integrable_const _) (hA.integrable μ), integral_const, probReal_univ, one_smul]
    have hf2 (z : X × Y) : f z^2 = (K x z.2-K (R (x,z.1)) z.2)^2/K (R (x,z.1)) z.2 := by
      dsimp [f,d]
      rw [div_pow, Real.sq_sqrt (ha.le.trans (hlo (R (x,z.1)) z.2))]
    have hg2 (z : X × Y) : g z^2 = L z*(F z.2-m)^2 := by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (ha.le.trans (hlo (R (x,z.1)) z.2))]
    have hright : (∫ z, g z^2 ∂μ.prod π)=outputSquare μ π K F := by
      simp_rw [hg2]
      have hFc := envelope_square (envelope_center hF m)
      have hi := (hL.mul (envelope_comp hFc measurable_snd)).integrable (μ.prod π)
      have ho := (hK.mul (envelope_comp hFc measurable_snd)).integrable (μ.prod π)
      change (∫ z : X × Y, L z*(F z.2-m)^2 ∂μ.prod π)=
        ∫ z : X × Y, K z.1 z.2*(F z.2-m)^2 ∂μ.prod π
      rw [integral_prod _ hi,integral_prod _ ho]
      apply integral_congr_ae
      filter_upwards with w
      exact hcenter x w m
    rw [hleft,hright] at hc
    simpa only [hf2,alignedCost] using hc
  have hi := (envelope_square (envelope_center hA m)).integrable μ
  have hh := integral_mono hi ((hC.integrable μ).mul_const (outputSquare μ π K F)) hp
  rw [integral_mul_const] at hh
  exact hh

end UnifiedTheory.Clay.YangMills.ExternalAlignedPairwiseVariance
