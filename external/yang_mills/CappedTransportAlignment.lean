import TransportGaugeAlignment

/- Cap the single-input flat-reference error by the exact chord diameter.
This removes the unnormalized route-count blowup from the comparison, but
does not assert a coupling- or support-uniform exponential moment. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCappedTransportAlignment
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalFrameAlignment ExternalPredictorAlignment ExternalWilsonConnectorMoments
open ExternalQuadraticNoiseComparison ExternalLocalPairwiseContraction
open ExternalBoundedKernelTransfer ExternalGaugeAlignedContraction
open ExternalNormalizedGaugeContraction ExternalNoiseObservableComparison
open ExternalBoundedLocalCovariance ExternalKernelVarianceContraction ExternalPushedLaw
open ExternalTransportGaugeAlignment

variable (G : Gauge) {c f : Side} (S : StepData c f)

theorem distance_square_le_four (u v : G.El) : distance G u v ^ 2 ≤ 4 := by
  have hl := distance_nonneg G u v
  have hu : distance G u v ≤ 2 := G.chord_le_two _
  nlinarith

def cappedEdgeEnergy (l : Lattice.Order) (a : Config G f → (Site f → G.El))
    (U : Config G f) (e : Edge (Site c)) : ℝ :=
  min (2*predictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2) 4

theorem cappedEdgeEnergy_nonneg (l : Lattice.Order) (a : Config G f → (Site f → G.El))
    (U : Config G f) (e : Edge (Site c)) : 0 ≤ cappedEdgeEnergy G S l a U e := by
  apply le_min
  · have hp := predictionCost_nonneg G S U l e
    positivity
  · norm_num

theorem prediction_flat_capped (a : Config G f → (Site f → G.El))
    (U : Config G f) (l : Lattice.Order) (t : S.Choices) (e : Edge (Site c)) :
    distance G (S.prediction U t e) (flatReference G S a U e)^2 ≤
      cappedEdgeEnergy G S l a U e :=
  le_min (prediction_flat_bound G S a U l t e) (distance_square_le_four G _ _)

def cappedAlignmentEnergy (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) : ℝ :=
  2*∑ e ∈ A, cappedEdgeEnergy G S l a U e

theorem cappedAlignmentEnergy_nonneg (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) :
    0 ≤ cappedAlignmentEnergy G S A l a U := by
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ => cappedEdgeEnergy_nonneg G S l a U e))

theorem cappedAlignmentEnergy_le_uncapped (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) :
    cappedAlignmentEnergy G S A l a U ≤ alignmentEnergy G S A l a U := by
  have hh := Finset.sum_le_sum (s := A) (fun e _ =>
    min_le_left (2*predictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2) 4)
  unfold cappedAlignmentEnergy cappedEdgeEnergy alignmentEnergy
  calc
    _ ≤ 2*∑ e ∈ A, (2*predictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib]; ring

theorem cappedAlignmentEnergy_le_card (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (U : Config G f) :
    cappedAlignmentEnergy G S A l a U ≤ 8*(A.card : ℝ) := by
  have hh := Finset.sum_le_sum (s := A) (fun e _ =>
    min_le_right (2*predictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2) (4 : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 2*∑ _e ∈ A, (4 : ℝ) := h2
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem cappedAlignmentEnergy_continuous (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    Continuous (cappedAlignmentEnergy G S A l a) := by
  unfold cappedAlignmentEnergy cappedEdgeEnergy
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro e _
  exact (((predictionCost_continuous G S l e).const_mul 2).add
    (((G.continuous_chord.comp (loopResidual_continuous G S a ha e)).pow 2).const_mul 2)).min continuous_const

theorem capped_aligned_shift_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (h : S.patch.Branches S.kernel G) (a : Config G f → (Site f → G.El))
    (U W : Config G f) (t s : S.Choices) :
    shiftEnergy G (fun i : A => S.prediction U t i)
      (fun i : A => S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s i) ≤
        cappedAlignmentEnergy G S A l a U+cappedAlignmentEnergy G S A l a W := by
  have he (e : Edge (Site c)) : distance G (S.prediction U t e)
      (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)^2 ≤
      2*cappedEdgeEnergy G S l a U e+2*cappedEdgeEnergy G S l a W e := by
    have hh := distance_sq_triangle G (S.prediction U t e) (flatReference G S a U e)
      (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)
    rw [distance_symm G (flatReference G S a U e), aligned_prediction_flat G S h] at hh
    have hU := prediction_flat_capped G S a U l t e
    have hW := prediction_flat_capped G S a W l s e
    linarith
  have hh := Finset.sum_le_sum (s := A) (fun e _ => he e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  calc
    _ = ∑ e ∈ A, distance G (S.prediction U t e)
        (S.prediction (gaugeRepresentative G (relativeGauge G a) (U,W)) s e)^2 := Finset.sum_coe_sort A _
    _ ≤ _ := hh

theorem capped_aligned_pairExpCost_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (U W : Config G f) :
    pairExpCost G S A β U (gaugeRepresentative G (relativeGauge G a) (U,W)) ≤
      Real.exp ((β*S.kernel.penalty)*cappedAlignmentEnergy G S A l a U)*
      Real.exp ((β*S.kernel.penalty)*cappedAlignmentEnergy G S A l a W)-1 := by
  have hp : 0 ≤ β*S.kernel.penalty := mul_nonneg hβ S.kernel.penalty_pos.le
  have he (t s : S.Choices) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (capped_aligned_shift_bound G S A l h a U W t s) hp)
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

def cappedAlignmentMoment (A : Finset (Edge (Site c))) (l : Lattice.Order) (β : ℝ)
    (a : Config G f → (Site f → G.El)) : ℝ :=
  ∫ U, Real.exp ((β*S.kernel.penalty)*cappedAlignmentEnergy G S A l a U) ∂μ

theorem capped_alignment_exp_envelope (A : Finset (Edge (Site c))) (l : Lattice.Order) (β : ℝ)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    Envelope (fun U => Real.exp ((β*S.kernel.penalty)*cappedAlignmentEnergy G S A l a U)) :=
  continuous_envelope _ (Real.continuous_exp.comp ((cappedAlignmentEnergy_continuous G S A l a ha).const_mul _))

theorem cappedAlignmentMoment_ge_one (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    1 ≤ cappedAlignmentMoment G S μ A l β a := by
  have hi := (capped_alignment_exp_envelope G S A l β a ha).integrable μ
  have hh := integral_mono (integrable_const (1 : ℝ)) hi (fun U => Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg hβ S.kernel.penalty_pos.le) (cappedAlignmentEnergy_nonneg G S A l a U)))
  simpa only [integral_const, probReal_univ, one_smul, cappedAlignmentMoment] using hh

theorem cappedAlignmentMoment_le_uncapped (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    cappedAlignmentMoment G S μ A l β a ≤ alignmentMoment G S μ A l β a := by
  exact integral_mono ((capped_alignment_exp_envelope G S A l β a ha).integrable μ)
    ((alignment_exp_envelope G S A l β a ha).integrable μ) (fun U =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (cappedAlignmentEnergy_le_uncapped G S A l a U)
        (mul_nonneg hβ S.kernel.penalty_pos.le)))

theorem cappedAlignmentMoment_le_card (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    cappedAlignmentMoment G S μ A l β a ≤ Real.exp ((β*S.kernel.penalty)*(8*(A.card : ℝ))) := by
  have hh := integral_mono ((capped_alignment_exp_envelope G S A l β a ha).integrable μ)
    (integrable_const (Real.exp ((β*S.kernel.penalty)*(8*(A.card : ℝ))))) (fun U =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (cappedAlignmentEnergy_le_card G S A l a U)
        (mul_nonneg hβ S.kernel.penalty_pos.le)))
  simpa only [cappedAlignmentMoment, integral_const, probReal_univ, one_smul] using hh

theorem capped_aligned_cost_moment_bound (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a) :
    (∫ U, ∫ W, pairExpCost G S A β U
      (gaugeRepresentative G (relativeGauge G a) (U,W)) ∂μ ∂μ) ≤
        (cappedAlignmentMoment G S μ A l β a)^2-1 := by
  have hg := (relativeGauge_continuous G a ha).measurable
  have hr : Measurable (fun z : Config G f × Config G f =>
      (z.1,gaugeRepresentative G (relativeGauge G a) z)) :=
    measurable_fst.prodMk (gaugeRepresentative_measurable G _ hg)
  have hc : Envelope (fun z : Config G f × Config G f => pairExpCost G S A β z.1
      (gaugeRepresentative G (relativeGauge G a) z)) := by
    simpa only [Function.comp_def] using envelope_comp (pairExpCost_envelope G S A β h) hr
  let E := fun U => Real.exp ((β*S.kernel.penalty)*cappedAlignmentEnergy G S A l a U)
  have he : Envelope E := capped_alignment_exp_envelope G S A l β a ha
  have hp : Envelope (fun z : Config G f × Config G f => E z.1*E z.2) :=
    (envelope_comp he measurable_fst).mul (envelope_comp he measurable_snd)
  have hh := integral_mono (hc.integrable (μ.prod μ))
    ((envelope_center hp 1).integrable (μ.prod μ))
    (fun z => capped_aligned_pairExpCost_bound G S A l β hβ h a z.1 z.2)
  rw [integral_prod _ (hc.integrable (μ.prod μ)),
    integral_sub (hp.integrable (μ.prod μ)) (integrable_const _), integral_prod_mul,
    integral_const, probReal_univ, one_smul] at hh
  simpa only [cappedAlignmentMoment, E, pow_two] using hh

/-- An explicit relative gauge reduces the normalized contraction estimate
to a single-input exponential moment, without any assumption that it is
uniformly bounded in coupling, volume, or support size. -/
theorem local_variance_capped_alignment_moment (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a)
    (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio ((cappedAlignmentMoment G S μ A l β a)^2-1)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hc := capped_aligned_cost_moment_bound G S μ A l β hβ h a ha
  have hn : 0 ≤ ∫ U, ∫ W, pairExpCost G S A β U
      (gaugeRepresentative G (relativeGauge G a) (U,W)) ∂μ ∂μ :=
    integral_nonneg (fun U => integral_nonneg (fun W => pairExpCost_nonneg G S A β hβ h U _))
  exact (local_variance_gauge_quadratic_normalized G S μ A β hβ h F hF hInv
    (relativeGauge G a) (relativeGauge_continuous G a ha).measurable).trans
      (mul_le_mul_of_nonneg_right (contractionRatio_mono hn hc) (variance_nonneg _ _))

theorem local_variance_capped_ratio (A : Finset (Edge (Site c))) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (a : Config G f → (Site f → G.El)) (ha : Continuous a)
    (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      (1-((cappedAlignmentMoment G S μ A l β a)^2)⁻¹)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hh := local_variance_capped_alignment_moment G S μ A l β hβ h a ha F hF hInv
  rw [contractionRatio_square (cappedAlignmentMoment_ge_one G S μ A l β hβ a ha)] at hh
  exact hh

end UnifiedTheory.Clay.YangMills.ExternalCappedTransportAlignment
