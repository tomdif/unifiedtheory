import PredictionLoopBound

/- The all-branch weighted geometric control gives a precise single-input
exponential-moment target for the original plaquette variance contraction.
The moment is finite at fixed parameters; no uniform bound is asserted. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWeightedLoopMoment
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalPredictionLoopBound ExternalPlaquetteTagGauge ExternalFrameAlignment
open ExternalTagGaugeKernel ExternalTagGaugeComparison ExternalTagGaugeVariance
open ExternalCoupledTagComparison ExternalBoundedKernelTransfer ExternalLocalPairwiseContraction
open ExternalNormalizedGaugeContraction ExternalBoundedLocalCovariance ExternalKernelVarianceContraction ExternalPushedLaw

variable (G : Gauge) {c f : Side} (S : StepData c f)

def loopWeight (q : Face (Per c)) (β : ℝ) (U : Config G f) : ℝ :=
  ∑ t, S.likelihood U t*Real.exp ((2*β*S.kernel.penalty)*loopControl G S U t.1 q)

theorem loopWeight_siteExpansion (q : Face (Per c)) (β : ℝ) (U : Config G f) :
    loopWeight G S q β U = ∑ r : S.SitesChoice,
      (∏ x, S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (r x))*
        Real.exp ((2*β*S.kernel.penalty)*loopControl G S U r q) := by
  have hb (r : S.SitesChoice) :
      (∑ b : S.BondChoice, ∏ e, S.patch.predictorMass S.kernel (S.connector U r e) (b e))=1 := by
    rw [← Fintype.prod_sum]
    simp_rw [S.patch.predictorMass_sum]
    simp
  unfold loopWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  unfold StepData.likelihood
  simp only [← Finset.sum_mul,← Finset.mul_sum,hb,mul_one]

theorem loopWeight_ge_one (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) : 1 ≤ loopWeight G S q β U := by
  have hp : 0 ≤ 2*β*S.kernel.penalty := mul_nonneg (mul_nonneg (by norm_num) hβ) S.kernel.penalty_pos.le
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
      (mul_nonneg hp (loopControl_nonneg G S U t.1 q))) (S.likelihood_pos U t))
  simpa only [mul_one,S.chosen h,loopWeight] using hh

theorem loopWeight_bound (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) :
    loopWeight G S q β U ≤ Real.exp ((2*β*S.kernel.penalty)*(8+8*dispersionFactor S.kernel)) := by
  have hp : 0 ≤ 2*β*S.kernel.penalty := mul_nonneg (mul_nonneg (by norm_num) hβ) S.kernel.penalty_pos.le
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (loopControl_le_constant G S U t.1 q) hp)) (S.likelihood_pos U t))
  rwa [← Finset.sum_mul,S.chosen h,one_mul] at hh

theorem loopWeight_envelope (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) : Envelope (loopWeight G S q β) := by
  have hm : Measurable (loopWeight G S q β) := by
    apply Finset.measurable_fun_sum
    intro t _
    exact (S.likelihood_meas h t).mul
      (Real.continuous_exp.measurable.comp ((loopControl_measurable G S h t.1 q).const_mul _))
  refine ⟨hm,Real.exp ((2*β*S.kernel.penalty)*(8+8*dispersionFactor S.kernel)),fun U => ?_⟩
  rw [Real.norm_of_nonneg (le_trans (by norm_num) (loopWeight_ge_one G S q β hβ h U))]
  exact loopWeight_bound G S q β hβ h U

theorem independent_loop_bound (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β) (U W : Config G f) :
    loopExpCost G S q β U W (independent S U W) ≤ loopWeight G S q β U*loopWeight G S q β W-1 := by
  have hp : 0 ≤ β*S.kernel.penalty := mul_nonneg hβ S.kernel.penalty_pos.le
  have he (t s : S.Choices) : Real.exp ((β*S.kernel.penalty)*
      distance G (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2) ≤
        Real.exp ((2*β*S.kernel.penalty)*loopControl G S U t.1 q)*
          Real.exp ((2*β*S.kernel.penalty)*loopControl G S W s.1 q) := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pair_loop_control G S U W t s q) hp)
    apply hh.trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  unfold loopExpCost
  apply sub_le_sub_right
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (s : S.Choices) _ =>
      mul_le_mul_of_nonneg_left (he t s) (mul_nonneg (S.likelihood_pos U t) (S.likelihood_pos W s))))
  apply hh.trans_eq
  unfold loopWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem independent_loop_envelope (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (β : ℝ)
    (h : S.patch.Branches S.kernel G) :
    Envelope (fun z : Config G f × Config G f => loopExpCost G S q β z.1 z.2 (independent S z.1 z.2)) := by
  have hm (t s : S.Choices) : Measurable (fun z : Config G f × Config G f => independent S z.1 z.2 t s) :=
    ((S.likelihood_meas h t).comp measurable_fst).mul ((S.likelihood_meas h s).comp measurable_snd)
  have hh := tagExpCost_envelope G S (edges q) β h (predictionGauge G S q)
    (predictionGauge_measurable G S h q) (fun z => independent S z.1 z.2)
    (fun z => independent_couples S h z.1 z.2) hm
  simpa only [tagExpCost_loop G S q h10] using hh

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

def loopMoment (q : Face (Per c)) (β : ℝ) : ℝ := ∫ U, loopWeight G S q β U ∂μ

theorem loopMoment_ge_one (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) : 1 ≤ loopMoment G S μ q β := by
  have hh := integral_mono (integrable_const (1 : ℝ))
    ((loopWeight_envelope G S q β hβ h).integrable μ) (loopWeight_ge_one G S q β hβ h)
  simpa only [integral_const,probReal_univ,one_smul,loopMoment] using hh

theorem independent_loop_moment_bound (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G) :
    (∫ U, ∫ W, loopExpCost G S q β U W (independent S U W) ∂μ ∂μ) ≤ (loopMoment G S μ q β)^2-1 := by
  have hc := independent_loop_envelope G S q h10 β h
  have he := loopWeight_envelope G S q β hβ h
  have hp : Envelope (fun z : Config G f × Config G f => loopWeight G S q β z.1*loopWeight G S q β z.2) :=
    (envelope_comp he measurable_fst).mul (envelope_comp he measurable_snd)
  have hh := integral_mono (hc.integrable (μ.prod μ)) ((envelope_center hp 1).integrable (μ.prod μ))
    (fun z => independent_loop_bound G S q β hβ z.1 z.2)
  rw [integral_prod _ (hc.integrable (μ.prod μ)),integral_sub (hp.integrable (μ.prod μ)) (integrable_const _),
    integral_prod_mul,integral_const,probReal_univ,one_smul] at hh
  simpa only [loopMoment,pow_two] using hh

theorem local_variance_loop_moment (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (edges q → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : edges q => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio ((loopMoment G S μ q β)^2-1)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hm (t s : S.Choices) : Measurable (fun z : Config G f × Config G f => independent S z.1 z.2 t s) :=
    ((S.likelihood_meas h t).comp measurable_fst).mul ((S.likelihood_meas h s).comp measurable_snd)
  have hh := local_variance_tag_coupled G S μ (edges q) β hβ h F hF hInv
    (predictionGauge G S q) (predictionGauge_measurable G S h q)
    (fun z => independent S z.1 z.2) (fun z => independent_couples S h z.1 z.2) hm
  simp only [tagExpCost_loop G S q h10] at hh
  have hn (U W : Config G f) : 0 ≤ loopExpCost G S q β U W (independent S U W) := by
    rw [← tagExpCost_loop G S q h10]
    exact tagExpCost_nonneg G S (edges q) β hβ h _ U W _ (independent_couples S h U W)
  have hD : 0 ≤ ∫ U, ∫ W, loopExpCost G S q β U W (independent S U W) ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (hn U))
  exact hh.trans (mul_le_mul_of_nonneg_right
    (contractionRatio_mono hD (independent_loop_moment_bound G S μ q h10 β hβ h)) (variance_nonneg _ _))

end UnifiedTheory.Clay.YangMills.ExternalWeightedLoopMoment
