import NormalizedGaugeContraction

/- An explicit relative frame aligns two inputs. The remaining displacement
is controlled by prediction error and the frame's residual loop holonomy. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalTransportGaugeAlignment
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalFrameAlignment ExternalPredictorAlignment ExternalWilsonConnectorMoments
open ExternalQuadraticNoiseComparison ExternalLocalPairwiseContraction
open ExternalBoundedKernelTransfer ExternalGaugeAlignedContraction
open ExternalNormalizedGaugeContraction ExternalNoiseObservableComparison
open ExternalBoundedLocalCovariance ExternalKernelVarianceContraction ExternalPushedLaw

theorem contractionRatio_square {M : ℝ} (hM : 1 ≤ M) :
    contractionRatio (M^2-1)=1-(M^2)⁻¹ := by
  have hm : M^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hM))
  unfold contractionRatio
  rw [show 1+(M^2-1)=M^2 by ring, sub_div, div_self hm, one_div]

variable (G : Gauge) {c f : Side} (S : StepData c f)

def relativeGauge (a : Config G f → (Site f → G.El))
    (z : Config G f × Config G f) (x : Site f) : G.El := (a z.1 x)⁻¹*a z.2 x

theorem relativeGauge_continuous (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    Continuous (relativeGauge G a) := by
  unfold relativeGauge
  fun_prop

theorem likelihood_gauge (h : S.patch.Branches S.kernel G)
    (k : Site f → G.El) (U : Config G f) (t : S.Choices) :
    S.likelihood (Lattice.gauge k U) t=S.likelihood U t := by
  unfold StepData.likelihood
  apply congr_arg₂
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [expandAt_gauge]
    exact (S.patch.frame_gauged h ..).1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [S.updateGauged h]
  exact (S.patch.bond_gauge (h:=h) ..).1

theorem prediction_gauge (h : S.patch.Branches S.kernel G)
    (k : Site f → G.El) (U : Config G f) (t : S.Choices) (e : Edge (Site c)) :
    S.prediction (Lattice.gauge k U) t e=
      k (S.ratio.embed e.1)*S.prediction U t e*(k (S.ratio.embed (e.1+step e.2)))⁻¹ := by
  unfold StepData.prediction
  rw [S.updateGauged h, (S.patch.bond_gauge (h:=h) ..).2]

def flatReference (a : Config G f → (Site f → G.El)) (U : Config G f) (e : Edge (Site c)) : G.El :=
  (a U (S.ratio.embed e.1))⁻¹*a U (S.ratio.embed (e.1+step e.2))

def loopResidual (a : Config G f → (Site f → G.El)) (U : Config G f) (e : Edge (Site c)) : G.El :=
  a U (S.ratio.embed e.1)*centerTransport G S U e*(a U (S.ratio.embed (e.1+step e.2)))⁻¹

theorem center_flat_distance (a : Config G f → (Site f → G.El)) (U : Config G f) (e : Edge (Site c)) :
    distance G (centerTransport G S U e) (flatReference G S a U e)=G.chord (loopResidual G S a U e) := by
  unfold distance flatReference
  rw [show centerTransport G S U e*((a U (S.ratio.embed e.1))⁻¹*a U (S.ratio.embed (e.1+step e.2)))⁻¹ =
    (a U (S.ratio.embed e.1))⁻¹*loopResidual G S a U e*((a U (S.ratio.embed e.1))⁻¹)⁻¹ by
      unfold loopResidual; group]
  exact G.chord_conj _ _

theorem flat_alignment (a : Config G f → (Site f → G.El)) (U W : Config G f) (e : Edge (Site c)) :
    relativeGauge G a (U,W) (S.ratio.embed e.1)*flatReference G S a W e*
      (relativeGauge G a (U,W) (S.ratio.embed (e.1+step e.2)))⁻¹ = flatReference G S a U e := by
  unfold relativeGauge flatReference
  group

theorem prediction_flat_bound (a : Config G f → (Site f → G.El))
    (U : Config G f) (l : Lattice.Order) (t : S.Choices) (e : Edge (Site c)) :
    distance G (S.prediction U t e) (flatReference G S a U e)^2 ≤
      2*predictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2 := by
  have hh := distance_sq_triangle G (S.prediction U t e) (centerTransport G S U e) (flatReference G S a U e)
  rw [center_flat_distance] at hh
  have hp := prediction_squared_le_cost G S U l e t
  linarith

theorem aligned_prediction_flat (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (U W : Config G f) (t : S.Choices) (e : Edge (Site c)) :
    distance G (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) t e)
      (flatReference G S a U e)=distance G (S.prediction W t e) (flatReference G S a W e) := by
  change distance G (S.prediction (Lattice.gauge (relativeGauge G a (U,W)) W) t e) _=_
  rw [prediction_gauge G S h, ← flat_alignment G S a U W e, distance_right, distance_left]

def alignmentEnergy (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) : ℝ :=
  4*∑ e ∈ A, (predictionCost G S U l e+(G.chord (loopResidual G S a U e))^2)

theorem alignmentEnergy_nonneg (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) : 0 ≤ alignmentEnergy G S A l a U := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun e _ => add_nonneg (predictionCost_nonneg G S U l e) (sq_nonneg _))

theorem loopResidual_continuous (a : Config G f → (Site f → G.El)) (ha : Continuous a)
    (e : Edge (Site c)) : Continuous (fun U => loopResidual G S a U e) := by
  unfold loopResidual centerTransport expandAt
  fun_prop

theorem alignmentEnergy_continuous (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) : Continuous (alignmentEnergy G S A l a) := by
  unfold alignmentEnergy
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro e _
  exact (predictionCost_continuous G S l e).add ((G.continuous_chord.comp (loopResidual_continuous G S a ha e)).pow 2)

theorem aligned_shift_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (h : S.patch.Branches S.kernel G) (a : Config G f → (Site f → G.El))
    (U W : Config G f) (t s : S.Choices) :
    shiftEnergy G (fun i : A => S.prediction U t i)
      (fun i : A => S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s i) ≤
        alignmentEnergy G S A l a U+alignmentEnergy G S A l a W := by
  have he (e : Edge (Site c)) : distance G (S.prediction U t e)
      (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)^2 ≤
      4*(predictionCost G S U l e+(G.chord (loopResidual G S a U e))^2)+
      4*(predictionCost G S W l e+(G.chord (loopResidual G S a W e))^2) := by
    have hh := distance_sq_triangle G (S.prediction U t e) (flatReference G S a U e)
      (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)
    rw [distance_symm G (flatReference G S a U e), aligned_prediction_flat G S h] at hh
    have hU := prediction_flat_bound G S a U l t e
    have hW := prediction_flat_bound G S a W l s e
    linarith
  have hh := Finset.sum_le_sum (s := A) (fun e _ => he e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  calc
    _ = ∑ e ∈ A, distance G (S.prediction U t e)
        (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)^2 := Finset.sum_coe_sort A _
    _ ≤ _ := hh

theorem aligned_pairExpCost_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (U W : Config G f) :
    pairExpCost G S A β U (gaugeRepresentative G (relativeGauge G a) (U,W)) ≤
      Real.exp ((β*S.kernel.penalty)*alignmentEnergy G S A l a U)*
      Real.exp ((β*S.kernel.penalty)*alignmentEnergy G S A l a W)-1 := by
  have hp : 0 ≤ β*S.kernel.penalty := mul_nonneg hβ S.kernel.penalty_pos.le
  have he (t s : S.Choices) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (aligned_shift_bound G S A l h a U W t s) hp)
  unfold pairExpCost
  apply sub_le_sub_right
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (s : S.Choices) _ =>
      mul_le_mul_of_nonneg_left (he t s)
        (mul_nonneg (S.likelihood_pos U t) (S.likelihood_pos (gaugeRepresentative G (relativeGauge G a) (U,W)) s))))
  apply hh.trans_eq
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, S.chosen h, one_mul]
  simp only [mul_add, Real.exp_add]

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

def alignmentMoment (A : Finset (Edge (Site c))) (l : Lattice.Order) (β : ℝ)
    (a : Config G f → (Site f → G.El)) : ℝ :=
  ∫ U, Real.exp ((β*S.kernel.penalty)*alignmentEnergy G S A l a U) ∂μ

theorem alignment_exp_envelope (A : Finset (Edge (Site c))) (l : Lattice.Order) (β : ℝ)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    Envelope (fun U => Real.exp ((β*S.kernel.penalty)*alignmentEnergy G S A l a U)) :=
  continuous_envelope _ (Real.continuous_exp.comp ((alignmentEnergy_continuous G S A l a ha).const_mul _))

theorem alignmentMoment_ge_one (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    1 ≤ alignmentMoment G S μ A l β a := by
  have hi := (alignment_exp_envelope G S A l β a ha).integrable μ
  have hh := integral_mono (integrable_const (1 : ℝ)) hi (fun U => Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg hβ S.kernel.penalty_pos.le) (alignmentEnergy_nonneg G S A l a U)))
  simpa only [integral_const, probReal_univ, one_smul, alignmentMoment] using hh

theorem aligned_cost_moment_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    (∫ U, ∫ W, pairExpCost G S A β U
      (gaugeRepresentative G (relativeGauge G a) (U,W)) ∂μ ∂μ) ≤
        (alignmentMoment G S μ A l β a)^2-1 := by
  have hg := (relativeGauge_continuous G a ha).measurable
  have hr : Measurable (fun z : Config G f × Config G f =>
      (z.1,gaugeRepresentative G (relativeGauge G a) z)) :=
    measurable_fst.prodMk (gaugeRepresentative_measurable G _ hg)
  have hc : Envelope (fun z : Config G f × Config G f => pairExpCost G S A β z.1
      (gaugeRepresentative G (relativeGauge G a) z)) := by
    simpa only [Function.comp_def] using envelope_comp (pairExpCost_envelope G S A β h) hr
  let E := fun U => Real.exp ((β*S.kernel.penalty)*alignmentEnergy G S A l a U)
  have he : Envelope E := alignment_exp_envelope G S A l β a ha
  have hp : Envelope (fun z : Config G f × Config G f => E z.1*E z.2) :=
    (envelope_comp he measurable_fst).mul (envelope_comp he measurable_snd)
  have hh := integral_mono (hc.integrable (μ.prod μ))
    ((envelope_center hp 1).integrable (μ.prod μ))
    (fun z => aligned_pairExpCost_bound G S A l β hβ h a z.1 z.2)
  rw [integral_prod _ (hc.integrable (μ.prod μ)),
    integral_sub (hp.integrable (μ.prod μ)) (integrable_const _), integral_prod_mul,
    integral_const, probReal_univ, one_smul] at hh
  simpa only [alignmentMoment, E, pow_two] using hh

/-- An explicit relative gauge reduces the normalized contraction estimate
to a single-input exponential moment, without any assumption that it is
uniformly bounded in coupling, volume, or support size. -/
theorem local_variance_alignment_moment (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a)
    (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio ((alignmentMoment G S μ A l β a)^2-1)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hc := aligned_cost_moment_bound G S μ A l β hβ h a ha
  have hn : 0 ≤ ∫ U, ∫ W, pairExpCost G S A β U
      (gaugeRepresentative G (relativeGauge G a) (U,W)) ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (fun W => pairExpCost_nonneg G S A β hβ h U _))
  exact (local_variance_gauge_quadratic_normalized G S μ A β hβ h F hF hInv
    (relativeGauge G a) (relativeGauge_continuous G a ha).measurable).trans
      (mul_le_mul_of_nonneg_right (contractionRatio_mono hn hc) (variance_nonneg _ _))

end UnifiedTheory.Clay.YangMills.ExternalTransportGaugeAlignment
