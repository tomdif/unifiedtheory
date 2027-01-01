import TagGaugeComparison

/- A normalized variance bound for the original kernel using the coupled
cost of tag-dependent output gauge representatives. No uniform cost bound
or physical correlation decay is assumed or concluded. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalTagGaugeVariance
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalLocalKernelNoise ExternalBoundedKernelTransfer ExternalKernelVarianceContraction
open ExternalBoundedLocalCovariance ExternalPushedLaw ExternalPairwiseVarianceTransfer
open ExternalAlignedPairwiseVariance ExternalConditionalPairwiseVariance ExternalNormalizedGaugeContraction
open ExternalTagGaugeKernel ExternalTagGaugeComparison ExternalCoupledTagComparison ExternalCommonTagCoupling

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem local_variance_tag_gauge (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (k : Config G f → S.Choices → Site c → G.El) (hk : ∀ t, Measurable (fun U => k U t)) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, tagPairChi G S A β k U W ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  let π := productPrior G A
  let K := tagDensity G S A β k
  let M := mean π K F
  let m := ∫ U, M U ∂μ
  have hK : Envelope (fun z : Config G f × (A → G.El) => K z.1 z.2) := tagDensity_envelope G S A β h k hk
  have hlo := tagDensity_lower G S A β hβ h k
  have he (U : Config G f) : kernelMean G S β (fun V => F (fun i => V i)) U=M U :=
    (tagDensity_mean G S A β k U F hF hInv).symm
  have hL : Envelope (fun V : Config G c => F (fun i : A => V i)) := envelope_comp hF (by fun_prop)
  have hh := variance_aligned_normalized μ π K hK (tagDensity_mass G S A β h k)
    Prod.snd measurable_snd (retention β S.kernel.penalty A.card)
    (retention_pos β S.kernel.penalty A.card) hlo F hF (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hm : (∫ V, F (fun i : A => V i) ∂pushedLaw G S μ β)=m := by
    rw [ExternalBoundedKernelTransfer.pushedLaw_integral G S μ β (S.isKernel h β) _ hL]
    simp_rw [show (fun U => ∫ V, S.density β U V*F (fun i : A => V i) ∂prior G c)=M from funext he]
    rfl
  have hvar : outputSquare μ π K F=variance (pushedLaw G S μ β) (fun V => F (fun i : A => V i)) := by
    unfold variance
    rw [hm]
    have hFc : Envelope (fun v : A → G.El => (F v-m)^2) := envelope_square (envelope_center hF m)
    have hIc : GaugeInvariant (fun V : Config G c => (F (fun i : A => V i)-m)^2) :=
      fun g V => congrArg (fun r : ℝ => (r-m)^2) (hInv g V)
    rw [ExternalBoundedKernelTransfer.pushedLaw_integral G S μ β (S.isKernel h β) _
      (envelope_comp hFc (by fun_prop))]
    have hi : Integrable (fun z : Config G f × (A → G.El) => K z.1 z.2*(F z.2-m)^2) (μ.prod π) :=
      (hK.mul (envelope_comp hFc measurable_snd)).integrable (μ.prod π)
    change (∫ z : Config G f × (A → G.El), K z.1 z.2*(F z.2-m)^2 ∂μ.prod π)=_
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with U
    exact tagDensity_mean G S A β k U _ hFc hIc
  have hc : alignedBudget μ π K Prod.snd=∫ U, ∫ W, tagPairChi G S A β k U W ∂μ ∂μ := by
    unfold alignedBudget
    apply integral_congr_ae
    filter_upwards with U
    exact alignedCost_iterated μ π K Prod.snd hK measurable_snd (retention β S.kernel.penalty A.card)
      (retention_pos β S.kernel.penalty A.card) hlo U
  rw [hvar,hc] at hh
  simpa only [funext he,contractionRatio] using hh

theorem local_variance_tag_coupled (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (k : Config G f → S.Choices → Site c → G.El) (hk : ∀ t, Measurable (fun U => k U t))
    (p : Config G f × Config G f → S.Choices → S.Choices → ℝ)
    (hp : ∀ z, Couples S z.1 z.2 (p z)) (hm : ∀ t s, Measurable (fun z => p z t s)) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, tagExpCost G S A β k U W (p (U,W)) ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hχ := tagPairChi_envelope G S A β hβ h k hk
  have he := tagExpCost_envelope G S A β h k hk p hp hm
  have hh := integral_mono (hχ.integrable (μ.prod μ)) (he.integrable (μ.prod μ))
    (fun z => tagPairChi_coupled_bound G S A β hβ h k z.1 z.2 (p z) (hp z))
  rw [integral_prod _ (hχ.integrable (μ.prod μ)),integral_prod _ (he.integrable (μ.prod μ))] at hh
  have hd : 0 ≤ ∫ U, ∫ W, tagPairChi G S A β k U W ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (fun W => tagPairChi_nonneg G S A β k U W))
  exact (local_variance_tag_gauge G S μ A β hβ h F hF hInv k hk).trans
    (mul_le_mul_of_nonneg_right (contractionRatio_mono hd hh) (variance_nonneg _ _))

theorem local_variance_anchor_shared (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (a : Site c → S.patch.Points) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, tagExpCost G S A β (anchorGauge G S a) U W
        (sharedCoupling S U W) ∂μ ∂μ)*
      variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) :=
  local_variance_tag_coupled G S μ A β hβ h F hF hInv
    (anchorGauge G S a) (anchorGauge_measurable G S h a)
    (fun z => sharedCoupling S z.1 z.2) (fun z => shared_couples S h z.1 z.2) (shared_measurable S h)

end UnifiedTheory.Clay.YangMills.ExternalTagGaugeVariance
