import PairwiseVarianceTransfer

/- The pairwise variance estimate for the actual local blocking kernel.
The coefficient depends on the actual input probability law. Its being
uniformly below one is a separate analytic obligation. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalLocalPairwiseContraction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalWilsonKernelNoise ExternalLocalKernelNoise ExternalQuadraticNoiseComparison
open ExternalBoundedKernelTransfer ExternalKernelVarianceContraction ExternalBoundedLocalCovariance
open ExternalPairwiseVarianceTransfer ExternalPushedLaw

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance : IsFiniteMeasure G.probHaar := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts G.probHaar := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasureOnCompacts (productPrior G ι) :=
  ⟨fun {_} _ => measure_lt_top _ _⟩

theorem penaltyDensity_lower (β : ℝ) (hβ : 0 ≤ β) (v : G.El) :
    Real.exp (-2*β*S.kernel.penalty) ≤ penaltyDensity G S β v := by
  have hi := (penaltyDensity_continuous G S β).integrable_of_hasCompactSupport
    (μ := G.probHaar) (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono (hi.const_mul (Real.exp (-2*β*S.kernel.penalty))) (integrable_const _)
    (fun w => penaltyDensity_compare G S β hβ v w)
  rw [integral_const_mul, penaltyDensity_mass, integral_const, probReal_univ, one_smul, mul_one] at hh
  exact hh

theorem productNoise_lower {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β) (Q V : ι → G.El) :
    retention β S.kernel.penalty (Fintype.card ι) ≤ productNoise G S β Q V := by
  have hh := Finset.prod_le_prod (s := Finset.univ)
    (fun (i : ι) _ => (Real.exp_pos (-2*β*S.kernel.penalty)).le)
    (fun i _ => penaltyDensity_lower G S β hβ (V i*(Q i)⁻¹))
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hh
  simpa only [retention, productNoise, mul_comm (Fintype.card ι : ℝ)] using hh

theorem localDensity_lower (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (v : A → G.El) :
    retention β S.kernel.penalty A.card ≤ localDensity G S A β U v := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (productNoise_lower G S β hβ (fun i : A => S.prediction U t i) v)
      (S.likelihood_pos U t))
  rw [← Finset.sum_mul, S.chosen h, one_mul] at hh
  simpa only [Fintype.card_coe, localDensity] using hh

theorem localDensity_joint_envelope (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) :
    Envelope (fun z : Config G f × (A → G.El) => localDensity G S A β z.1 z.2) := by
  have hm : Measurable (fun z : Config G f × (A → G.El) => localDensity G S A β z.1 z.2) := by
    unfold localDensity
    apply Finset.measurable_fun_sum
    intro t _
    have hp : Measurable (fun U : Config G f => fun i : A => S.prediction U t i) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (S.prediction_meas h t))
    have hn : Measurable (fun z : (A → G.El) × (A → G.El) => productNoise G S β z.1 z.2) :=
      (productNoise_continuous G S (ι := A) β).measurable
    have ht : Measurable (fun z : Config G f × (A → G.El) => ((fun i : A => S.prediction z.1 t i),z.2)) :=
      (hp.comp measurable_fst).prodMk measurable_snd
    have hw : Measurable (fun z : Config G f × (A → G.El) => S.likelihood z.1 t) :=
      (S.likelihood_meas h t).comp measurable_fst
    have hv : Measurable (fun z : Config G f × (A → G.El) => productNoise G S β (fun i : A => S.prediction z.1 t i) z.2) := by
      simpa only [Function.comp_def] using hn.comp ht
    exact hw.mul hv
  obtain ⟨C,hC⟩ := (isCompact_range (productNoise_continuous G S (ι := A) β).norm).bddAbove
  refine ⟨hm,C,fun z => ?_⟩
  rw [Real.norm_of_nonneg (localDensity_nonneg G S A β z.1 z.2)]
  have hp (t : S.Choices) : productNoise G S β (fun i : A => S.prediction z.1 t i) z.2 ≤ C :=
    (le_abs_self _).trans (hC ⟨((fun i : A => S.prediction z.1 t i),z.2),rfl⟩)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (hp t) (S.likelihood_pos z.1 t))
  rw [← Finset.sum_mul, S.chosen h, one_mul] at hh
  exact hh

def localPairChi (A : Finset (Edge (Site c))) (β : ℝ) (U W : Config G f) : ℝ :=
  ∫ v, (localDensity G S A β U v-localDensity G S A β W v)^2/localDensity G S A β W v ∂productPrior G A

/-- A weighted reciprocal inequality; zero tag weights are permitted. -/
theorem weighted_reciprocal {τ : Type*} [Fintype τ] (w q : τ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hm : ∑ t, w t=1) (hq : ∀ t, 0 < q t)
    (hs : 0 < ∑ t, w t*q t) :
    1/(∑ t, w t*q t) ≤ ∑ t, w t/q t := by
  let m := ∑ t, w t*q t
  have hn : 0 ≤ ∑ t, w t*(q t-m)^2/q t :=
    Finset.sum_nonneg (fun t _ => div_nonneg (mul_nonneg (hw t) (sq_nonneg _)) (hq t).le)
  have he (t : τ) : w t*(q t-m)^2/q t = w t*q t-2*m*w t+m^2*(w t/q t) := by
    field_simp [(hq t).ne']
    ring
  simp_rw [he] at hn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm] at hn
  change 0 ≤ m-2*m*1+m^2*(∑ t, w t/q t) at hn
  apply (div_le_iff₀ hs).mpr
  have ht : m*1 ≤ m*((∑ t, w t/q t)*m) := by nlinarith
  exact le_of_mul_le_mul_left ht hs

theorem local_pair_ratio_integrable (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) :
    Integrable (fun v => localDensity G S A β U v^2/localDensity G S A β W v) (productPrior G A) :=
  ((localDensity_continuous G S A β U).pow 2 |>.div (localDensity_continuous G S A β W)
    (fun v => (lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card) (localDensity_lower G S A β hβ h W v)).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem localPairChi_identity (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) :
    localPairChi G S A β U W =
      (∫ v, localDensity G S A β U v^2/localDensity G S A β W v ∂productPrior G A)-1 := by
  have hi (Z : Config G f) := (localDensity_continuous G S A β Z).integrable_of_hasCompactSupport
    (μ := productPrior G A) (HasCompactSupport.of_compactSpace _)
  have he (v : A → G.El) : (localDensity G S A β U v-localDensity G S A β W v)^2/localDensity G S A β W v =
      localDensity G S A β U v^2/localDensity G S A β W v-2*localDensity G S A β U v+localDensity G S A β W v := by
    have hp := (lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card) (localDensity_lower G S A β hβ h W v)).ne'
    field_simp [hp]
    ring
  unfold localPairChi
  simp_rw [he]
  have hsub : Integrable (fun v => localDensity G S A β U v^2/localDensity G S A β W v-2*localDensity G S A β U v)
      (productPrior G A) := (local_pair_ratio_integrable G S A β hβ h U W).sub ((hi U).const_mul 2)
  rw [integral_add hsub (hi W), integral_sub (local_pair_ratio_integrable G S A β hβ h U W) ((hi U).const_mul 2),
    integral_const_mul, localDensity_mass G S A β h U, localDensity_mass G S A β h W]
  ring

def pairExpCost (A : Finset (Edge (Site c))) (β : ℝ) (U W : Config G f) : ℝ :=
  (∑ t, ∑ s, (S.likelihood U t*S.likelihood W s)*Real.exp ((β*S.kernel.penalty)*
    shiftEnergy G (fun i : A => S.prediction U t i) (fun i : A => S.prediction W s i)))-1

theorem local_pair_ratio_pointwise (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) (v : A → G.El) :
    localDensity G S A β U v^2/localDensity G S A β W v ≤
      ∑ t, ∑ s, (S.likelihood U t*S.likelihood W s)*
        (productNoise G S β (fun i : A => S.prediction U t i) v^2/
          productNoise G S β (fun i : A => S.prediction W s i) v) := by
  let p := fun t : S.Choices => productNoise G S β (fun i : A => S.prediction U t i) v
  let q := fun s : S.Choices => productNoise G S β (fun i : A => S.prediction W s i) v
  have hs := weighted_square (S.likelihood U) p (S.likelihood_pos U) (S.chosen h U)
  have hr := weighted_reciprocal (S.likelihood W) q (S.likelihood_pos W) (S.chosen h W)
    (fun s => productNoise_pos G S β _ v)
    (lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card) (localDensity_lower G S A β hβ h W v))
  have hn : 0 ≤ ∑ t, S.likelihood U t*p t^2 := Finset.sum_nonneg (fun t _ => mul_nonneg (S.likelihood_pos U t) (sq_nonneg _))
  calc
    _ ≤ (∑ t, S.likelihood U t*p t^2)/localDensity G S A β W v :=
      div_le_div_of_nonneg_right hs (localDensity_nonneg G S A β W v)
    _ ≤ (∑ t, S.likelihood U t*p t^2)*(∑ s, S.likelihood W s/q s) := by
      simpa only [localDensity, q, div_eq_mul_inv, mul_one, one_mul] using mul_le_mul_of_nonneg_left hr hn
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [p,q]
      ring

theorem localPairChi_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) :
    localPairChi G S A β U W ≤ pairExpCost G S A β U W := by
  have hi (t s : S.Choices) : Integrable (fun v => (S.likelihood U t*S.likelihood W s)*
      (productNoise G S β (fun i : A => S.prediction U t i) v^2 /
        productNoise G S β (fun i : A => S.prediction W s i) v)) (productPrior G A) :=
    (product_ratio_integrable G S β _ _).const_mul _
  have hsum (t : S.Choices) := integrable_finsetSum Finset.univ (fun s _ => hi t s)
  have hh := integral_mono (local_pair_ratio_integrable G S A β hβ h U W)
    (integrable_finsetSum Finset.univ (fun t _ => hsum t)) (local_pair_ratio_pointwise G S A β hβ h U W)
  rw [integral_finsetSum _ (fun t _ => hsum t)] at hh
  simp_rw [integral_finsetSum _ (fun s _ => hi _ s), integral_const_mul] at hh
  rw [localPairChi_identity G S A β hβ h U W]
  unfold pairExpCost
  apply sub_le_sub_right
  apply hh.trans
  apply Finset.sum_le_sum
  intro t _
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (product_density_chi_bound G S β hβ _ _)
    (mul_nonneg (S.likelihood_pos U t) (S.likelihood_pos W s))

theorem localPairChi_nonneg (A : Finset (Edge (Site c))) (β : ℝ) (U W : Config G f) :
    0 ≤ localPairChi G S A β U W :=
  integral_nonneg (fun v => div_nonneg (sq_nonneg _) (localDensity_nonneg G S A β W v))

theorem pairExpCost_nonneg (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) : 0 ≤ pairExpCost G S A β U W :=
  (localPairChi_nonneg G S A β U W).trans (localPairChi_bound G S A β hβ h U W)

theorem likelihood_envelope (h : S.patch.Branches S.kernel G) (t : S.Choices) :
    Envelope (fun U : Config G f => S.likelihood U t) := by
  refine ⟨S.likelihood_meas h t,1,fun U => ?_⟩
  rw [Real.norm_of_nonneg (S.likelihood_pos U t)]
  have hh := Finset.single_le_sum (s := Finset.univ) (f := S.likelihood U)
    (fun s _ => S.likelihood_pos U s) (Finset.mem_univ t)
  rwa [S.chosen h] at hh

theorem localPairChi_envelope (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) :
    Envelope (fun z : Config G f × Config G f => localPairChi G S A β z.1 z.2) := by
  have hK := localDensity_joint_envelope G S A β h
  have h1 : Envelope (fun z : (Config G f × Config G f) × (A → G.El) => localDensity G S A β z.1.1 z.2) :=
    by
      have hm : Measurable (fun z : (Config G f × Config G f) × (A → G.El) => (z.1.1,z.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      simpa only [Function.comp_def] using envelope_comp hK hm
  have h2 : Envelope (fun z : (Config G f × Config G f) × (A → G.El) => localDensity G S A β z.1.2 z.2) :=
    by
      have hm : Measurable (fun z : (Config G f × Config G f) × (A → G.El) => (z.1.2,z.2)) :=
        (measurable_snd.comp measurable_fst).prodMk measurable_snd
      simpa only [Function.comp_def] using envelope_comp hK hm
  have he := (envelope_square (envelope_sub h1 h2)).mul (envelope_inverse h2
    (retention β S.kernel.penalty A.card) (retention_pos β S.kernel.penalty A.card)
    (fun z => localDensity_lower G S A β hβ h z.1.2 z.2))
  simpa only [localPairChi,div_eq_mul_inv] using envelope_integral_right (productPrior G A) he

theorem pairExpCost_envelope (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) :
    Envelope (fun z : Config G f × Config G f => pairExpCost G S A β z.1 z.2) := by
  have hc : Continuous (fun z : (A → G.El) × (A → G.El) =>
      Real.exp ((β*S.kernel.penalty)*shiftEnergy G z.1 z.2)) := by
    unfold shiftEnergy ExternalFrameAlignment.distance
    fun_prop
  have he := ExternalNoiseObservableComparison.continuous_envelope _ hc
  have hp (t : S.Choices) : Measurable (fun U : Config G f => fun i : A => S.prediction U t i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (S.prediction_meas h t))
  have ht (t s : S.Choices) : Envelope (fun z : Config G f × Config G f =>
      (S.likelihood z.1 t*S.likelihood z.2 s)*Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => S.prediction z.1 t i) (fun i : A => S.prediction z.2 s i))) := by
    have hg : Measurable (fun z : Config G f × Config G f =>
        ((fun i : A => S.prediction z.1 t i),(fun i : A => S.prediction z.2 s i))) :=
      ((hp t).comp measurable_fst).prodMk ((hp s).comp measurable_snd)
    have hwu : Envelope (fun z : Config G f × Config G f => S.likelihood z.1 t) :=
      envelope_comp (likelihood_envelope G S h t) measurable_fst
    have hww : Envelope (fun z : Config G f × Config G f => S.likelihood z.2 s) :=
      envelope_comp (likelihood_envelope G S h s) measurable_snd
    have hex : Envelope (fun z : Config G f × Config G f => Real.exp ((β*S.kernel.penalty)*
        shiftEnergy G (fun i : A => S.prediction z.1 t i) (fun i : A => S.prediction z.2 s i))) := by
      simpa only [Function.comp_def] using envelope_comp he hg
    exact (hwu.mul hww).mul hex
  have hs := Envelope.sum Finset.univ _ (fun t => Envelope.sum Finset.univ _ (fun s => ht t s))
  exact envelope_center hs 1

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

/-- The coefficient contains no global minorization factor. The positive
floor is used only to establish integrability of the exact pairwise cost. -/
theorem local_variance_pairwise (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      (∫ U, ∫ W, localPairChi G S A β U W ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  let π := productPrior G A
  let K := localDensity G S A β
  let M := mean π K F
  let m := ∫ U, M U ∂μ
  have hK : Envelope (fun z : Config G f × (A → G.El) => K z.1 z.2) := localDensity_joint_envelope G S A β h
  have hlo := localDensity_lower G S A β hβ h
  have hh := variance_pairwise μ π K hK (retention β S.kernel.penalty A.card)
    (retention_pos β S.kernel.penalty A.card) hlo (localDensity_mass G S A β h) F hF
  have he (U : Config G f) : kernelMean G S β (fun V => F (fun i => V i)) U=M U :=
    ExternalBoundedKernelTransfer.density_restrict G S A β U F hF
  have hL : Envelope (fun V : Config G c => F (fun i : A => V i)) := envelope_comp hF (by fun_prop)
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
  have hc : pairBudget μ π K = ∫ U, ∫ W, localPairChi G S A β U W ∂μ ∂μ := by
    unfold pairBudget
    apply integral_congr_ae
    filter_upwards with U
    exact pairCost_iterated μ π K hK (retention β S.kernel.penalty A.card)
      (retention_pos β S.kernel.penalty A.card) hlo U
  rw [hvar,hc] at hh
  simpa only [funext he] using hh

/-- The pairwise coefficient is bounded by the actual two-input, two-tag
exponential displacement cost. No reference variance remains. -/
theorem local_variance_quadratic (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      (∫ U, ∫ W, pairExpCost G S A β U W ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hχ := localPairChi_envelope G S A β hβ h
  have he := pairExpCost_envelope G S A β h
  have hh := integral_mono (hχ.integrable (μ.prod μ)) (he.integrable (μ.prod μ))
    (fun z => localPairChi_bound G S A β hβ h z.1 z.2)
  rw [integral_prod _ (hχ.integrable (μ.prod μ)), integral_prod _ (he.integrable (μ.prod μ))] at hh
  exact (local_variance_pairwise G S μ A β hβ h F hF).trans
    (mul_le_mul_of_nonneg_right hh (variance_nonneg _ _))

end UnifiedTheory.Clay.YangMills.ExternalLocalPairwiseContraction
