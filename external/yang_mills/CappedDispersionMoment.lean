import CoupledFrameTransport

/- The cap D<=1 and the local bound D<=bQ together turn the squared
dispersion exponential moment into a linear energy moment. All input-law
and good-event hypotheses remain explicit. No uniform energy moment,
fallback estimate, covariance decay, or physical gap is assumed as an axiom. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCappedDispersionMoment
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalBoundedKernelTransfer ExternalWilsonPlaquetteMoments
open ExternalPredictorDispersion ExternalQuaternionWeightedMean
open ExternalSU2QuaternionBridge ExternalSU2ConstantField

theorem exp_sub_one_le (a : ℝ) : Real.exp a-1 ≤ a*Real.exp a := by
  have hh := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg a) (Real.exp_pos a).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  nlinarith

theorem square_le_exp (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 2*Real.exp x := by
  have hh := Real.quadratic_le_exp_of_nonneg hx
  nlinarith

theorem capped_square_linear (D Q b : ℝ) (hD : 0 ≤ D) (hcap : D ≤ 1)
    (hlin : D ≤ b*Q) : D^2 ≤ b*Q := by
  nlinarith

theorem capped_excess_pointwise (D Q b t β η : ℝ)
    (hD : 0 ≤ D) (hcap : D ≤ 1) (hQ : 0 ≤ Q) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η) (hlin : D ≤ b*Q) :
    Real.exp (t*β*D^2)-1 ≤
      (2*t*b^2/(β*η^2))*Real.exp ((t*b+η)*β*Q) := by
  have hsq : D^2 ≤ b^2*Q^2 := by
    have hh := (sq_le_sq₀ hD (mul_nonneg hb hQ)).mpr hlin
    simpa only [mul_pow] using hh
  have hlog : t*β*D^2 ≤ (t*b)*β*Q := by
    have hh := mul_le_mul_of_nonneg_left (capped_square_linear D Q b hD hcap hlin)
      (mul_nonneg ht hβ.le)
    nlinarith
  have hpow := square_le_exp (η*β*Q) (by positivity)
  have hs : t*β*b^2*Q^2 ≤ (2*t*b^2/(β*η^2))*Real.exp (η*β*Q) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0<β*η^2)).mpr
    have hh := mul_le_mul_of_nonneg_left hpow (mul_nonneg ht (sq_nonneg b))
    convert hh using 1 <;> ring
  calc
    _ ≤ (t*β*D^2)*Real.exp (t*β*D^2) := exp_sub_one_le _
    _ ≤ (t*β*(b^2*Q^2))*Real.exp ((t*b)*β*Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (mul_nonneg ht hβ.le))
        (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le (by positivity)
    _ ≤ ((2*t*b^2/(β*η^2))*Real.exp (η*β*Q))*Real.exp ((t*b)*β*Q) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        t*β*(b^2*Q^2)=t*β*b^2*Q^2 := by ring
        _ ≤ _ := hs
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring

theorem event_excess_pointwise (D Q t β s q : ℝ)
    (hcap : D^2 ≤ 1) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hQ : q ≤ Q) :
    Real.exp (t*β*D^2)-1 ≤
      Real.exp (β*(t-s*q))*Real.exp (s*β*Q) := by
  have hh : t*β*D^2 ≤ β*(t-s*q)+s*β*Q := by
    have h1 := mul_le_mul_of_nonneg_left hcap (mul_nonneg ht hβ)
    have h2 := mul_le_mul_of_nonneg_left hQ (mul_nonneg hs hβ)
    nlinarith
  rw [← Real.exp_add]
  exact (sub_le_self _ (by norm_num)).trans (Real.exp_le_exp.mpr hh)

theorem moment_budget (b t β η M ε : ℝ) (hβ : 0<β) (hη : 0<η)
    (hbudget : 2*t*b^2*M ≤ ε*(β*η^2)) :
    1+(2*t*b^2/(β*η^2))*M ≤ 1+ε := by
  have hh : (2*t*b^2/(β*η^2))*M ≤ ε := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr hbudget
  linarith

section Probability
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem capped_exp_integrable (D : X → ℝ) (hDm : Measurable D)
    (hD : ∀ x,0 ≤ D x) (hcap : ∀ x,D x ≤ 1) (t β : ℝ) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    Integrable (fun x => Real.exp (t*β*D x^2)) μ := by
  have he : Envelope (fun x => Real.exp (t*β*D x^2)) := by
    refine ⟨Real.continuous_exp.measurable.comp ((hDm.pow_const 2).const_mul _),Real.exp (t*β),?_⟩
    intro x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hh : D x^2 ≤ 1 := by nlinarith [hD x,hcap x]
    have hb := mul_le_mul_of_nonneg_left hh (mul_nonneg ht hβ)
    simpa only [mul_one] using hb
  exact he.integrable μ

theorem capped_excess_integral (D Q : X → ℝ) (hDm : Measurable D)
    (hD : ∀ x,0 ≤ D x) (hcap : ∀ x,D x ≤ 1) (hQ : ∀ x,0 ≤ Q x)
    (b t β η : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η)
    (hlin : ∀ x,D x ≤ b*Q x)
    (hi : Integrable (fun x => Real.exp ((t*b+η)*β*Q x)) μ) :
    (∫ x,Real.exp (t*β*D x^2) ∂μ)-1 ≤
      (2*t*b^2/(β*η^2))*(∫ x,Real.exp ((t*b+η)*β*Q x) ∂μ) := by
  have hh := integral_mono ((capped_exp_integrable μ D hDm hD hcap t β ht hβ.le).sub
    (integrable_const (1 : ℝ))) (hi.const_mul (2*t*b^2/(β*η^2)))
    (fun x => capped_excess_pointwise (D x) (Q x) b t β η (hD x) (hcap x) (hQ x)
      hb ht hβ hη (hlin x))
  simp only [Pi.sub_apply] at hh
  simpa only [integral_sub (capped_exp_integrable μ D hDm hD hcap t β ht hβ.le)
    (integrable_const (1 : ℝ)),integral_const,probReal_univ,one_smul,integral_const_mul] using hh

theorem capped_moment_bound (D Q : X → ℝ) (hDm : Measurable D)
    (hD : ∀ x,0 ≤ D x) (hcap : ∀ x,D x ≤ 1) (hQ : ∀ x,0 ≤ Q x)
    (b t β η M : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η)
    (hlin : ∀ x,D x ≤ b*Q x)
    (hi : Integrable (fun x => Real.exp ((t*b+η)*β*Q x)) μ)
    (hM : (∫ x,Real.exp ((t*b+η)*β*Q x) ∂μ) ≤ M) :
    (∫ x,Real.exp (t*β*D x^2) ∂μ) ≤ 1+(2*t*b^2/(β*η^2))*M := by
  have hh := capped_excess_integral μ D Q hDm hD hcap hQ b t β η hb ht hβ hη hlin hi
  have hm := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2*t*b^2/(β*η^2))
  linarith

theorem guarded_moment_bound (A : Set X) (hA : MeasurableSet A)
    (D Q : X → ℝ) (hDm : Measurable D)
    (hD : ∀ x,0 ≤ D x) (hcap : ∀ x,D x ≤ 1) (hQ : ∀ x,0 ≤ Q x)
    (b t β η M : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η)
    (hlin : ∀ x∈A,D x ≤ b*Q x)
    (hi : Integrable (fun x => Real.exp ((t*b+η)*β*Q x)) μ)
    (hM : (∫ x,Real.exp ((t*b+η)*β*Q x) ∂μ) ≤ M) :
    (∫ x,Real.exp (t*β*(A.indicator D x)^2) ∂μ) ≤ 1+(2*t*b^2/(β*η^2))*M := by
  apply capped_moment_bound μ (A.indicator D) Q (hDm.indicator hA)
    (fun x => by
      classical
      by_cases hx : x∈A <;> simp [Set.indicator,hx,hD])
    (fun x => by
      classical
      by_cases hx : x∈A <;> simp [Set.indicator,hx,hcap])
    hQ b t β η M hb ht hβ hη _ hi hM
  intro x
  classical
  by_cases hx : x∈A
  · simpa only [Set.indicator_of_mem hx] using hlin x hx
  · simpa only [Set.indicator_of_notMem hx] using mul_nonneg hb (hQ x)

end Probability

section Wilson
variable (G : Gauge) (n : Side)

theorem wilson_energy_tilt (a β : ℝ) :
    (∫ U,Real.exp (a*β*energy U) ∂law G n β)=
      partition G n ((1-a)*β)/partition G n β := by
  rw [real_integral_formula G n β _ (YM.Wilson.continuous_integrable β (by fun_prop))]
  have he (U : Config G n) : bare β U*Real.exp (a*β*energy U)=bare ((1-a)*β) U := by
    unfold bare
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [← partition]
  ring

theorem wilson_local_energy_tilt (Q : Config G n → ℝ) (hQ : Continuous Q)
    (hdom : ∀ U,Q U ≤ 2*energy U) (s β : ℝ) (hs : 0 ≤ s) (hβ : 0 ≤ β) :
    (∫ U,Real.exp (s*β*Q U) ∂law G n β) ≤
      partition G n ((1-2*s)*β)/partition G n β := by
  have hh := integral_mono (YM.Wilson.continuous_integrable β (show Continuous
    (fun U : Config G n => Real.exp (s*β*Q U)) by fun_prop))
    (YM.Wilson.continuous_integrable β (show Continuous (fun U : Config G n =>
      Real.exp ((2*s)*β*energy U)) by fun_prop)) (fun U => Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_left (hdom U) (mul_nonneg hs hβ)
        nlinarith))
  rwa [wilson_energy_tilt] at hh

end Wilson

theorem su2_dispersion_cap (P : Patch) (Y : P.Connector SU2) : dispersion SU2 P Y ≤ 1 := by
  rw [dispersion_mean]
  nlinarith [sq_nonneg ‖connectorMean P Y‖]

section ActualConnector
variable {c f : Side} (S : StepData c f) (μ : Measure (Config SU2 f)) [IsProbabilityMeasure μ]

theorem connector_guarded_moment (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (e : Edge (Site c)) (A : Set (Config SU2 f)) (hA : MeasurableSet A)
    (Q : Config SU2 f → ℝ) (hQ : ∀ U,0 ≤ Q U)
    (b t β η M : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η)
    (hlin : ∀ U∈A,dispersion SU2 S.patch (S.connector U r e) ≤ b*Q U)
    (hi : Integrable (fun U => Real.exp ((t*b+η)*β*Q U)) μ)
    (hM : (∫ U,Real.exp ((t*b+η)*β*Q U) ∂μ) ≤ M) :
    (∫ U,Real.exp (t*β*(A.indicator (fun U => dispersion SU2 S.patch (S.connector U r e)) U)^2) ∂μ)
      ≤ 1+(2*t*b^2/(β*η^2))*M := by
  apply guarded_moment_bound μ A hA _ Q
    ((dispersion_continuous SU2 S.patch).measurable.comp (S.connector_meas h r e))
    (fun U => dispersion_nonneg SU2 S.patch (S.connector U r e))
    (fun U => su2_dispersion_cap S.patch (S.connector U r e)) hQ b t β η M hb ht hβ hη hlin hi hM

theorem likelihood_guarded_moment (h : S.patch.Branches S.kernel SU2)
    (e : Edge (Site c)) (A : Set (Config SU2 f)) (hA : MeasurableSet A)
    (Q : Config SU2 f → ℝ) (hQ : ∀ U,0 ≤ Q U)
    (b t β η M : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hβ : 0<β) (hη : 0<η)
    (hlin : ∀ U∈A,∀ r : S.SitesChoice,dispersion SU2 S.patch (S.connector U r e) ≤ b*Q U)
    (hi : Integrable (fun U => Real.exp ((t*b+η)*β*Q U)) μ)
    (hM : (∫ U,Real.exp ((t*b+η)*β*Q U) ∂μ) ≤ M) :
    (∫ U,∑ k : S.Choices,S.likelihood U k*
      Real.exp (t*β*(A.indicator (fun U => dispersion SU2 S.patch (S.connector U k.1 e)) U)^2) ∂μ)
      ≤ 1+(2*t*b^2/(β*η^2))*M := by
  let D (k : S.Choices) : Config SU2 f → ℝ :=
    A.indicator (fun U => dispersion SU2 S.patch (S.connector U k.1 e))
  let W (U : Config SU2 f) := ∑ k : S.Choices,S.likelihood U k*Real.exp (t*β*D k U^2)
  let K := 2*t*b^2/(β*η^2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDm (k : S.Choices) : Measurable (D k) :=
    ((dispersion_continuous SU2 S.patch).measurable.comp (S.connector_meas h k.1 e)).indicator hA
  have hWm : Measurable W := by
    apply Finset.measurable_fun_sum
    intro k _
    exact (S.likelihood_meas h k).mul
      (Real.continuous_exp.measurable.comp (((hDm k).pow_const 2).const_mul _))
  have hW0 (U) : 0 ≤ W U :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (S.likelihood_pos U k) (Real.exp_pos _).le)
  have hpoint (U) : W U ≤ 1+K*Real.exp ((t*b+η)*β*Q U) := by
    have he (k : S.Choices) : Real.exp (t*β*D k U^2) ≤ 1+K*Real.exp ((t*b+η)*β*Q U) := by
      have hD0 : 0 ≤ D k U := by
        classical
        by_cases hx : U∈A <;> simp [D,hx,dispersion_nonneg]
      have hD1 : D k U ≤ 1 := by
        classical
        by_cases hx : U∈A <;> simp [D,hx,su2_dispersion_cap]
      have hDl : D k U ≤ b*Q U := by
        classical
        by_cases hx : U∈A
        · simpa only [D,Set.indicator_of_mem hx] using hlin U hx k.1
        · simpa only [D,Set.indicator_of_notMem hx] using mul_nonneg hb (hQ U)
      have hh := capped_excess_pointwise (D k U) (Q U) b t β η hD0 hD1 (hQ U) hb ht hβ hη hDl
      change _ ≤ K*_ at hh
      linarith
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => mul_le_mul_of_nonneg_left (he k) (S.likelihood_pos U k))
    simpa only [← Finset.sum_mul,S.chosen h,one_mul,W] using hh
  have hWi : Integrable W μ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add (hi.const_mul K)) hWm.aestronglyMeasurable
      (Eventually.of_forall (fun U => by rw [Real.norm_of_nonneg (hW0 U)]; exact hpoint U))
  have hh := integral_mono hWi ((integrable_const (1 : ℝ)).add (hi.const_mul K)) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (1 : ℝ)) (hi.const_mul K),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hh
  have hm := mul_le_mul_of_nonneg_left hM hK
  change (∫ U,W U ∂μ) ≤ 1+K*M
  linarith

end ActualConnector

theorem su2_imaginary_trace_zero (u : SU2.El) : (matrix u).trace.im=0 := by
  rw [← toMatrix_encode]
  exact trace_im_toMatrix _

end UnifiedTheory.Clay.YangMills.ExternalCappedDispersionMoment
