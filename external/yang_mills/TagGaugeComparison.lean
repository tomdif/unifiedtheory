import TagGaugeKernel

/- Coupled comparison after each sampled prediction is put in its own
measurable coarse-site gauge. The tag marginals remain the original ones. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalTagGaugeComparison
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalTagGaugeKernel ExternalCoupledTagComparison ExternalFrameAlignment
open ExternalLocalKernelNoise ExternalQuadraticNoiseComparison ExternalLocalPairwiseContraction
open ExternalNoiseObservableComparison ExternalBoundedKernelTransfer ExternalPairwiseVarianceTransfer

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩

def tagPairChi (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U W : Config G f) : ℝ :=
  ∫ v, (tagDensity G S A β k U v-tagDensity G S A β k W v)^2/
    tagDensity G S A β k W v ∂productPrior G A

def tagExpCost (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) : ℝ :=
  (∑ t, ∑ s, p t s*Real.exp ((β*S.kernel.penalty)*
    shiftEnergy G (fun i : A => tagPrediction G S k U t i)
      (fun i : A => tagPrediction G S k W s i)))-1

theorem tagPairChi_nonneg (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U W : Config G f) :
    0 ≤ tagPairChi G S A β k U W :=
  integral_nonneg (fun v => div_nonneg (sq_nonneg _) (tagDensity_nonneg G S A β k W v))

theorem tag_ratio_integrable (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U W : Config G f) :
    Integrable (fun v => tagDensity G S A β k U v^2/tagDensity G S A β k W v) (productPrior G A) :=
  (continuous_envelope _ ((tagDensity_continuous G S A β k U).pow 2 |>.div
    (tagDensity_continuous G S A β k W) (fun v =>
      (lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card)
        (tagDensity_lower G S A β hβ h k W v)).ne'))).integrable _

theorem tagPairChi_identity (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U W : Config G f) : tagPairChi G S A β k U W=
      (∫ v, tagDensity G S A β k U v^2/tagDensity G S A β k W v ∂productPrior G A)-1 := by
  have hi (Z : Config G f) := (continuous_envelope _ (tagDensity_continuous G S A β k Z)).integrable (productPrior G A)
  have he (v : A → G.El) : (tagDensity G S A β k U v-tagDensity G S A β k W v)^2/
      tagDensity G S A β k W v=tagDensity G S A β k U v^2/tagDensity G S A β k W v-
        2*tagDensity G S A β k U v+tagDensity G S A β k W v := by
    have hp := (lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card)
      (tagDensity_lower G S A β hβ h k W v)).ne'
    field_simp [hp]
    ring
  unfold tagPairChi
  simp_rw [he]
  have hs : Integrable (fun v => tagDensity G S A β k U v^2/tagDensity G S A β k W v-
      2*tagDensity G S A β k U v) (productPrior G A) :=
    (tag_ratio_integrable G S A β hβ h k U W).sub ((hi U).const_mul 2)
  rw [integral_add hs (hi W),integral_sub (tag_ratio_integrable G S A β hβ h k U W) ((hi U).const_mul 2),
    integral_const_mul,tagDensity_mass G S A β h k U,tagDensity_mass G S A β h k W]
  ring

theorem tag_ratio_pointwise (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U W : Config G f) (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) (v : A → G.El) :
    tagDensity G S A β k U v^2/tagDensity G S A β k W v ≤
      ∑ t, ∑ s, p t s*(productNoise G S β (fun i : A => tagPrediction G S k U t i) v^2/
        productNoise G S β (fun i : A => tagPrediction G S k W s i) v) := by
  let P := fun t : S.Choices => productNoise G S β (fun i : A => tagPrediction G S k U t i) v
  let Q := fun s : S.Choices => productNoise G S β (fun i : A => tagPrediction G S k W s i) v
  have hq : 0 < ∑ ts : S.Choices × S.Choices, p ts.1 ts.2*Q ts.2 := by
    rw [Fintype.sum_prod_type,coupling_right S hp Q]
    exact lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card) (tagDensity_lower G S A β hβ h k W v)
  have hh := weighted_ratio (fun ts : S.Choices × S.Choices => p ts.1 ts.2)
    (fun ts => P ts.1) (fun ts => Q ts.2) (fun ts => hp.nonneg ts.1 ts.2)
    (fun ts => productNoise_pos G S β _ v) hq
  rw [Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*P ts.1),
    Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*Q ts.2),
    Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*(P ts.1^2/Q ts.2))] at hh
  rw [coupling_left S hp P,coupling_right S hp Q] at hh
  exact hh

theorem tagPairChi_coupled_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U W : Config G f) (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) :
    tagPairChi G S A β k U W ≤ tagExpCost G S A β k U W p := by
  have hi (t s : S.Choices) : Integrable (fun v => p t s*
      (productNoise G S β (fun i : A => tagPrediction G S k U t i) v^2/
        productNoise G S β (fun i : A => tagPrediction G S k W s i) v)) (productPrior G A) :=
    (product_ratio_integrable G S β _ _).const_mul _
  have hs (t : S.Choices) := integrable_finsetSum Finset.univ (fun s _ => hi t s)
  have hh := integral_mono (tag_ratio_integrable G S A β hβ h k U W)
    (integrable_finsetSum Finset.univ (fun t _ => hs t)) (tag_ratio_pointwise G S A β hβ h k U W p hp)
  rw [integral_finsetSum _ (fun t _ => hs t)] at hh
  simp_rw [integral_finsetSum _ (fun s _ => hi _ s),integral_const_mul] at hh
  rw [tagPairChi_identity G S A β hβ h k U W]
  unfold tagExpCost
  apply sub_le_sub_right
  apply hh.trans
  apply Finset.sum_le_sum
  intro t _
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (product_density_chi_bound G S β hβ _ _) (hp.nonneg t s)

theorem tagExpCost_nonneg (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U W : Config G f) (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) :
    0 ≤ tagExpCost G S A β k U W p :=
  (tagPairChi_nonneg G S A β k U W).trans (tagPairChi_coupled_bound G S A β hβ h k U W p hp)

theorem tagPairChi_envelope (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (hk : ∀ t, Measurable (fun U => k U t)) :
    Envelope (fun z : Config G f × Config G f => tagPairChi G S A β k z.1 z.2) := by
  have hK := tagDensity_envelope G S A β h k hk
  have h1 : Envelope (fun z : (Config G f × Config G f) × (A → G.El) => tagDensity G S A β k z.1.1 z.2) := by
    have hm : Measurable (fun z : (Config G f × Config G f) × (A → G.El) => (z.1.1,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    simpa only [Function.comp_def] using envelope_comp hK hm
  have h2 : Envelope (fun z : (Config G f × Config G f) × (A → G.El) => tagDensity G S A β k z.1.2 z.2) := by
    have hm : Measurable (fun z : (Config G f × Config G f) × (A → G.El) => (z.1.2,z.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    simpa only [Function.comp_def] using envelope_comp hK hm
  have he := (envelope_square (envelope_sub h1 h2)).mul (envelope_inverse h2
    (retention β S.kernel.penalty A.card) (retention_pos β S.kernel.penalty A.card)
    (fun z => tagDensity_lower G S A β hβ h k z.1.2 z.2))
  simpa only [tagPairChi,div_eq_mul_inv] using envelope_integral_right (productPrior G A) he

theorem tagExpCost_envelope (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (hk : ∀ t, Measurable (fun U => k U t))
    (p : Config G f × Config G f → S.Choices → S.Choices → ℝ)
    (hp : ∀ z, Couples S z.1 z.2 (p z)) (hm : ∀ t s, Measurable (fun z => p z t s)) :
    Envelope (fun z : Config G f × Config G f => tagExpCost G S A β k z.1 z.2 (p z)) := by
  have hc : Continuous (fun z : (A → G.El) × (A → G.El) =>
      Real.exp ((β*S.kernel.penalty)*shiftEnergy G z.1 z.2)) := by
    unfold shiftEnergy distance
    fun_prop
  have he := continuous_envelope _ hc
  have hpred (t : S.Choices) : Measurable (fun U => fun i : A => tagPrediction G S k U t i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (tagPrediction_measurable G S h k hk t))
  have ht (t s : S.Choices) : Envelope (fun z : Config G f × Config G f =>
      p z t s*Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => tagPrediction G S k z.1 t i) (fun i : A => tagPrediction G S k z.2 s i))) := by
    have hw : Envelope (fun z : Config G f × Config G f => p z t s) := by
      refine ⟨hm t s,1,fun z => ?_⟩
      rw [Real.norm_of_nonneg ((hp z).nonneg t s)]
      exact coupling_le_one S h (hp z) t s
    have hg := ((hpred t).comp measurable_fst).prodMk ((hpred s).comp measurable_snd)
    have hx : Envelope (fun z : Config G f × Config G f => Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => tagPrediction G S k z.1 t i) (fun i : A => tagPrediction G S k z.2 s i))) := by
      simpa only [Function.comp_def] using envelope_comp he hg
    exact hw.mul hx
  exact envelope_center (Envelope.sum Finset.univ _ (fun t => Envelope.sum Finset.univ _ (fun s => ht t s))) 1

end UnifiedTheory.Clay.YangMills.ExternalTagGaugeComparison
