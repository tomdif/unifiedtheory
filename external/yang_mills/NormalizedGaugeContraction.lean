import ConditionalPairwiseVariance

/- The actual gauge-aligned channel contracts by D/(1+D). A uniform finite
bound on the aligned exponential budget suffices for uniform contraction. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalNormalizedGaugeContraction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalLocalKernelNoise ExternalLocalPairwiseContraction
open ExternalBoundedKernelTransfer ExternalKernelVarianceContraction ExternalBoundedLocalCovariance
open ExternalPairwiseVarianceTransfer ExternalAlignedPairwiseVariance ExternalPushedLaw
open ExternalGaugeAlignedContraction ExternalConditionalPairwiseVariance

def contractionRatio (D : ℝ) : ℝ := D/(1+D)

theorem contractionRatio_range {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ contractionRatio D ∧ contractionRatio D < 1 := by
  have hp : 0 < 1+D := by linarith
  refine ⟨div_nonneg hD hp.le,?_⟩
  exact (div_lt_one hp).mpr (by linarith)

theorem contractionRatio_mono {D C : ℝ} (hD : 0 ≤ D) (hDC : D ≤ C) :
    contractionRatio D ≤ contractionRatio C := by
  have hp : 0 < 1+D := by linarith
  have hq : 0 < 1+C := by linarith
  apply (div_le_div_iff₀ hp hq).mpr
  nlinarith

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem local_variance_gauge_normalized (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (g : Config G f × Config G f → (Site f → G.El)) (hg : Measurable g) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, localPairChi G S A β U (gaugeRepresentative G g (U,W)) ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  let π := productPrior G A
  let K := localDensity G S A β
  let M := mean π K F
  let m := ∫ U, M U ∂μ
  have hK : Envelope (fun z : Config G f × (A → G.El) => K z.1 z.2) := localDensity_joint_envelope G S A β h
  have hlo := localDensity_lower G S A β hβ h
  have he (U : Config G f) : kernelMean G S β (fun V => F (fun i => V i)) U=M U :=
    ExternalBoundedKernelTransfer.density_restrict G S A β U F hF
  have hL : Envelope (fun V : Config G c => F (fun i : A => V i)) := envelope_comp hF (by fun_prop)
  let R := gaugeRepresentative G g
  have hR := gaugeRepresentative_measurable G g hg
  have hmean : ∀ U W, mean π K F (R (U,W))=mean π K F W := by
    intro U W
    change M (R (U,W))=M W
    rw [← he,← he]
    exact kernelMean_gauge G S β h _ hL hInv (g (U,W)) W
  have hcenter : ∀ U W b, mean π K (fun v => (F v-b)^2) (R (U,W))=
      mean π K (fun v => (F v-b)^2) W := by
    intro U W b
    have hi : GaugeInvariant (fun V : Config G c => (F (fun i : A => V i)-b)^2) := by
      intro k V
      exact congrArg (fun r : ℝ => (r-b)^2) (hInv k V)
    have hx := kernelMean_gauge G S β h _ (envelope_square (envelope_center hL b)) hi (g (U,W)) W
    have hz (Z : Config G f) := ExternalBoundedKernelTransfer.density_restrict G S A β Z
      (fun v => (F v-b)^2) (envelope_square (envelope_center hF b))
    exact (hz (R (U,W))).symm.trans (hx.trans (hz W))
  have hh := variance_aligned_normalized μ π K hK (localDensity_mass G S A β h) R hR
    (retention β S.kernel.penalty A.card) (retention_pos β S.kernel.penalty A.card) hlo F hF hmean hcenter
  have hm : (∫ V, F (fun i : A => V i) ∂pushedLaw G S μ β)=m := by
    rw [ExternalBoundedKernelTransfer.pushedLaw_integral G S μ β (S.isKernel h β) _ hL]
    simp_rw [show (fun U => ∫ V, S.density β U V*F (fun i : A => V i) ∂prior G c)=M from funext he]
    rfl
  have hvar : outputSquare μ π K F = variance (pushedLaw G S μ β) (fun V => F (fun i : A => V i)) := by
    unfold variance
    rw [hm]
    have hFc : Envelope (fun v : A → G.El => (F v-m)^2) := envelope_square (envelope_center hF m)
    rw [ExternalBoundedKernelTransfer.pushedLaw_integral G S μ β (S.isKernel h β) _
      (envelope_comp hFc (by fun_prop))]
    have hi : Integrable (fun z : Config G f × (A → G.El) => K z.1 z.2*(F z.2-m)^2) (μ.prod π) :=
      (hK.mul (envelope_comp hFc measurable_snd)).integrable (μ.prod π)
    change (∫ z : Config G f × (A → G.El), K z.1 z.2*(F z.2-m)^2 ∂μ.prod π)=_
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with U
    exact (ExternalBoundedKernelTransfer.density_restrict G S A β U (fun v => (F v-m)^2) hFc).symm
  have hc : alignedBudget μ π K R = ∫ U, ∫ W, localPairChi G S A β U (R (U,W)) ∂μ ∂μ := by
    unfold alignedBudget
    apply integral_congr_ae
    filter_upwards with U
    exact alignedCost_iterated μ π K R hK hR (retention β S.kernel.penalty A.card)
      (retention_pos β S.kernel.penalty A.card) hlo U
  rw [hvar,hc] at hh
  simpa only [funext he,contractionRatio] using hh

theorem local_variance_gauge_quadratic_normalized (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (g : Config G f × Config G f → (Site f → G.El)) (hg : Measurable g) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, pairExpCost G S A β U (gaugeRepresentative G g (U,W)) ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hr : Measurable (fun z : Config G f × Config G f => (z.1,gaugeRepresentative G g z)) :=
    measurable_fst.prodMk (gaugeRepresentative_measurable G g hg)
  have hχ : Envelope (fun z : Config G f × Config G f => localPairChi G S A β z.1 (gaugeRepresentative G g z)) := by
    simpa only [Function.comp_def] using envelope_comp (localPairChi_envelope G S A β hβ h) hr
  have he : Envelope (fun z : Config G f × Config G f => pairExpCost G S A β z.1 (gaugeRepresentative G g z)) := by
    simpa only [Function.comp_def] using envelope_comp (pairExpCost_envelope G S A β h) hr
  have hh := integral_mono (hχ.integrable (μ.prod μ)) (he.integrable (μ.prod μ))
    (fun z => localPairChi_bound G S A β hβ h z.1 (gaugeRepresentative G g z))
  rw [integral_prod _ (hχ.integrable (μ.prod μ)), integral_prod _ (he.integrable (μ.prod μ))] at hh
  have hd : 0 ≤ ∫ U, ∫ W, localPairChi G S A β U (gaugeRepresentative G g (U,W)) ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (fun W => localPairChi_nonneg G S A β U _))
  exact (local_variance_gauge_normalized G S μ A β hβ h F hF hInv g hg).trans
    (mul_le_mul_of_nonneg_right (contractionRatio_mono hd hh) (variance_nonneg _ _))

end UnifiedTheory.Clay.YangMills.ExternalNormalizedGaugeContraction
