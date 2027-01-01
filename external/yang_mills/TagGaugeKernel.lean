import EligibleFrameEnergy

/- Output gauges may depend on the sampled frame/predictor tag. They preserve
all bounded gauge-invariant moments of the actual channel. The transformed
density is a comparison device, not an equality of the full output laws. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalTagGaugeKernel
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalLocalKernelNoise ExternalProductNoiseSeparation ExternalWilsonKernelNoise
open ExternalNoiseObservableComparison ExternalBoundedKernelTransfer ExternalLocalPairwiseContraction
open ExternalKernelVarianceContraction ExternalQuadraticNoiseComparison

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (n : Side) : IsFiniteMeasure (prior G n) := ⟨by simp⟩

theorem noise_observable_integrable {ι : Type*} [Fintype ι] (β : ℝ)
    (Q : ι → G.El) (F : (ι → G.El) → ℝ) (hF : Envelope F) :
    Integrable (fun V => productNoise G S β Q V*F V) (productPrior G ι) :=
  ((continuous_envelope _ (productNoise_right_continuous G S β Q)).mul hF).integrable _

theorem productNoise_gauge (β : ℝ) (k : Site c → G.El) (Q V : Config G c) :
    productNoise G S β (gauge k Q) (gauge k V)=productNoise G S β Q V := by
  unfold productNoise
  apply Finset.prod_congr rfl
  intro e _
  unfold penaltyDensity StepData.penaltyWeight Lattice.gauge
  rw [show k e.1*V e*(k (e.1+step e.2))⁻¹*
      (k e.1*Q e*(k (e.1+step e.2))⁻¹)⁻¹ = k e.1*(V e*(Q e)⁻¹)*(k e.1)⁻¹ by group,
    G.price_conj]

theorem noiseMean_gauge (β : ℝ) (k : Site c → G.El) (Q : Config G c)
    (F : Config G c → ℝ) (hF : Envelope F) (hInv : GaugeInvariant F) :
    noiseMean G S β (gauge k Q) F=noiseMean G S β Q F := by
  let J := fun V : Config G c => productNoise G S β (gauge k Q) V*F V
  have hi : Integrable J (prior G c) := noise_observable_integrable G S β _ F hF
  have hp := prior_gauge (G := G) k
  have hh := integral_map (f := J) hp.aemeasurable
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at hh
  change (∫ V, J V ∂prior G c)=_
  rw [hh]
  apply integral_congr_ae
  filter_upwards with V
  exact congrArg₂ (·*·) (productNoise_gauge G S β k Q V) (hInv k V)

def tagPrediction (k : Config G f → S.Choices → Site c → G.El)
    (U : Config G f) (t : S.Choices) : Config G c := gauge (k U t) (S.prediction U t)

def tagDensity (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U : Config G f) (v : A → G.El) : ℝ :=
  ∑ t, S.likelihood U t*productNoise G S β (fun i : A => tagPrediction G S k U t i) v

theorem tagPrediction_measurable (h : S.patch.Branches S.kernel G)
    (k : Config G f → S.Choices → Site c → G.El) (hk : ∀ t, Measurable (fun U => k U t))
    (t : S.Choices) : Measurable (fun U => tagPrediction G S k U t) := by
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.1).comp (hk t)).mul
    ((measurable_pi_apply e).comp (S.prediction_meas h t))).mul
      (((measurable_pi_apply (e.1+step e.2)).comp (hk t)).inv)

theorem tagDensity_continuous (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U : Config G f) :
    Continuous (tagDensity G S A β k U) := by
  apply continuous_finsetSum
  intro t _
  exact (productNoise_right_continuous G S β _).const_mul _

theorem tagDensity_nonneg (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U : Config G f) (v : A → G.El) :
    0 ≤ tagDensity G S A β k U v :=
  Finset.sum_nonneg (fun t _ => mul_nonneg (S.likelihood_pos U t) (productNoise_nonneg G S β _ v))

theorem tagDensity_mass (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U : Config G f) : (∫ v, tagDensity G S A β k U v ∂productPrior G A)=1 := by
  unfold tagDensity
  rw [integral_finsetSum _ (fun t _ =>
    ((continuous_envelope _ (productNoise_right_continuous G S β _)).integrable _).const_mul _)]
  simp_rw [integral_const_mul,productNoise_mass,mul_one]
  exact S.chosen h U

theorem tagDensity_lower (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (U : Config G f) (v : A → G.El) :
    retention β S.kernel.penalty A.card ≤ tagDensity G S A β k U v := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (productNoise_lower G S β hβ
      (fun i : A => tagPrediction G S k U t i) v) (S.likelihood_pos U t))
  rw [← Finset.sum_mul,S.chosen h,one_mul] at hh
  simpa only [Fintype.card_coe,tagDensity] using hh

theorem tagDensity_envelope (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (k : Config G f → S.Choices → Site c → G.El)
    (hk : ∀ t, Measurable (fun U => k U t)) :
    Envelope (fun z : Config G f × (A → G.El) => tagDensity G S A β k z.1 z.2) := by
  have hn := continuous_envelope _ (productNoise_continuous G S (ι := A) β)
  have ht (t : S.Choices) : Envelope (fun z : Config G f × (A → G.El) =>
      S.likelihood z.1 t*productNoise G S β (fun i : A => tagPrediction G S k z.1 t i) z.2) := by
    have hp : Measurable (fun U => fun i : A => tagPrediction G S k U t i) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp (tagPrediction_measurable G S h k hk t))
    have hw : Envelope (fun z : Config G f × (A → G.El) => S.likelihood z.1 t) :=
      envelope_comp (likelihood_envelope G S h t) measurable_fst
    have hq : Envelope (fun z : Config G f × (A → G.El) =>
        productNoise G S β (fun i : A => tagPrediction G S k z.1 t i) z.2) := by
      have hm : Measurable (fun z : Config G f × (A → G.El) =>
          ((fun i : A => tagPrediction G S k z.1 t i),z.2)) :=
        (hp.comp measurable_fst).prodMk measurable_snd
      simpa only [Function.comp_def] using envelope_comp hn hm
    exact hw.mul hq
  exact Envelope.sum Finset.univ _ ht

theorem tagDensity_mean (A : Finset (Edge (Site c))) (β : ℝ)
    (k : Config G f → S.Choices → Site c → G.El) (U : Config G f)
    (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i))) :
    (∫ v, tagDensity G S A β k U v*F v ∂productPrior G A)=
      kernelMean G S β (fun V => F (fun i : A => V i)) U := by
  have hL : Envelope (fun V : Config G c => F (fun i : A => V i)) := envelope_comp hF (by fun_prop)
  rw [show kernelMean G S β (fun V => F (fun i : A => V i)) U =
      ∫ v, localDensity G S A β U v*F v ∂productPrior G A from
        ExternalBoundedKernelTransfer.density_restrict G S A β U F hF]
  unfold tagDensity localDensity
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun t _ => (noise_observable_integrable G S β _ F hF).const_mul _),
    integral_finsetSum _ (fun t _ => (noise_observable_integrable G S β _ F hF).const_mul _)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_const_mul,integral_const_mul]
  apply congrArg (fun r => S.likelihood U t*r)
  rw [← productNoise_restrict G S A β (tagPrediction G S k U t) F,
    ← productNoise_restrict G S A β (S.prediction U t) F]
  exact noiseMean_gauge G S β (k U t) (S.prediction U t) _ hL hInv

def anchorGauge (a : Site c → S.patch.Points) (U : Config G f) (t : S.Choices) (x : Site c) : G.El :=
  (S.frames U t.1 x (a x))⁻¹

def anchoredConnector (a : Site c → S.patch.Points) (U : Config G f) (t : S.SitesChoice)
    (e : Edge (Site c)) (y : S.patch.Points) : G.El :=
  ((S.frames U t e.1 (a e.1))⁻¹*S.frames U t e.1 y)*
    travel (expandAt (S.ratio.embed e.1) U) y.val (List.replicate S.patch.L.val (posDir e.2))*
    ((S.frames U t (e.1+step e.2) (a (e.1+step e.2)))⁻¹*S.frames U t (e.1+step e.2) y)⁻¹

theorem anchorGauge_measurable (h : S.patch.Branches S.kernel G) (a : Site c → S.patch.Points)
    (t : S.Choices) : Measurable (fun U => anchorGauge G S a U t) := by
  apply measurable_pi_lambda
  intro x
  exact ((measurable_pi_apply (a x)).comp (S.frames_meas h t.1 x)).inv

theorem anchoredConnector_eq (a : Site c → S.patch.Points) (U : Config G f) (t : S.Choices)
    (e : Edge (Site c)) (y : S.patch.Points) :
    anchoredConnector G S a U t.1 e y=
      anchorGauge G S a U t e.1*S.connector U t.1 e y*(anchorGauge G S a U t (e.1+step e.2))⁻¹ := by
  unfold anchoredConnector anchorGauge StepData.connector
  group

theorem anchored_prediction (h : S.patch.Branches S.kernel G) (a : Site c → S.patch.Points)
    (U : Config G f) (t : S.Choices) (e : Edge (Site c)) :
    S.patch.predict S.kernel (anchoredConnector G S a U t.1 e) (t.2 e)=
      tagPrediction G S (anchorGauge G S a) U t e := by
  have he := funext (anchoredConnector_eq G S a U t e)
  rw [he]
  exact (S.patch.bond_gauge (h := h) _ _ _ _).2

theorem anchored_predictorMass (h : S.patch.Branches S.kernel G) (a : Site c → S.patch.Points)
    (U : Config G f) (t : S.Choices) (e : Edge (Site c)) (y : S.patch.Points) :
    S.patch.predictorMass S.kernel (anchoredConnector G S a U t.1 e) y=
      S.patch.predictorMass S.kernel (S.connector U t.1 e) y := by
  rw [funext (anchoredConnector_eq G S a U t e)]
  exact (S.patch.bond_gauge (h := h) _ _ _ _).1

end UnifiedTheory.Clay.YangMills.ExternalTagGaugeKernel
