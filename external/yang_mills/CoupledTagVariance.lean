import CoupledTagComparison

/- A measurable coupling of actual tags can be used in the full normalized
variance estimate, together with adaptive fine-input gauge alignment. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCoupledTagVariance
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalFrameAlignment ExternalQuadraticNoiseComparison ExternalLocalKernelNoise
open ExternalLocalPairwiseContraction ExternalBoundedKernelTransfer ExternalNoiseObservableComparison
open ExternalGaugeAlignedContraction ExternalNormalizedGaugeContraction
open ExternalBoundedLocalCovariance ExternalPushedLaw ExternalKernelVarianceContraction
open ExternalCoupledTagComparison

variable (G : Gauge) {c f : Side} (S : StepData c f)

theorem coupled_cost_envelope (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (R : Config G f × Config G f → Config G f) (hR : Measurable R)
    (p : Config G f × Config G f → S.Choices → S.Choices → ℝ)
    (hp : ∀ z, Couples S z.1 (R z) (p z))
    (hm : ∀ t s, Measurable (fun z => p z t s)) :
    Envelope (fun z : Config G f × Config G f => coupledExpCost S G A β z.1 (R z) (p z)) := by
  have hc : Continuous (fun z : (A → G.El) × (A → G.El) =>
      Real.exp ((β*S.kernel.penalty)*shiftEnergy G z.1 z.2)) := by
    unfold shiftEnergy distance
    fun_prop
  have he := continuous_envelope _ hc
  have hpred (t : S.Choices) : Measurable (fun U : Config G f => fun i : A => S.prediction U t i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (S.prediction_meas h t))
  have ht (t s : S.Choices) : Envelope (fun z : Config G f × Config G f =>
      p z t s*Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => S.prediction z.1 t i) (fun i : A => S.prediction (R z) s i))) := by
    have hw : Envelope (fun z : Config G f × Config G f => p z t s) := by
      refine ⟨hm t s,1,fun z => ?_⟩
      rw [Real.norm_of_nonneg ((hp z).nonneg t s)]
      exact coupling_le_one S h (hp z) t s
    have hg := ((hpred t).comp measurable_fst).prodMk ((hpred s).comp hR)
    have hx : Envelope (fun z : Config G f × Config G f => Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => S.prediction z.1 t i) (fun i : A => S.prediction (R z) s i))) := by
      simpa only [Function.comp_def] using envelope_comp he hg
    exact hw.mul hx
  exact envelope_center (Envelope.sum Finset.univ _ (fun t => Envelope.sum Finset.univ _ (fun s => ht t s))) 1

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem local_variance_gauge_coupled (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (g : Config G f × Config G f → (Site f → G.El)) (hg : Measurable g)
    (p : Config G f × Config G f → S.Choices → S.Choices → ℝ)
    (hp : ∀ z, Couples S z.1 z.2 (p z)) (hm : ∀ t s, Measurable (fun z => p z t s)) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, coupledExpCost S G A β U
        (gaugeRepresentative G g (U,W)) (p (U,W)) ∂μ ∂μ)*
      variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  let R := gaugeRepresentative G g
  have hR := gaugeRepresentative_measurable G g hg
  have hpr (z : Config G f × Config G f) : Couples S z.1 (R z) (p z) :=
    couples_gauge_right S h (hp z) (g z)
  have hr : Measurable (fun z : Config G f × Config G f => (z.1,R z)) :=
    measurable_fst.prodMk hR
  have hχ : Envelope (fun z : Config G f × Config G f => localPairChi G S A β z.1 (R z)) := by
    simpa only [Function.comp_def] using envelope_comp (localPairChi_envelope G S A β hβ h) hr
  have he := coupled_cost_envelope G S A β h R hR p hpr hm
  have hh := integral_mono (hχ.integrable (μ.prod μ)) (he.integrable (μ.prod μ))
    (fun z => localPairChi_coupled_bound S G A β hβ h z.1 (R z) (p z) (hpr z))
  rw [integral_prod _ (hχ.integrable (μ.prod μ)),integral_prod _ (he.integrable (μ.prod μ))] at hh
  have hd : 0 ≤ ∫ U, ∫ W, localPairChi G S A β U (R (U,W)) ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (fun W => localPairChi_nonneg G S A β U _))
  exact (local_variance_gauge_normalized G S μ A β hβ h F hF hInv g hg).trans
    (mul_le_mul_of_nonneg_right (contractionRatio_mono hd hh) (variance_nonneg _ _))

end UnifiedTheory.Clay.YangMills.ExternalCoupledTagVariance
