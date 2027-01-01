import AutomaticLoopMoment

/- First absolute connector moments control every predictor branch.
The flat reference and moment estimates remain explicit hypotheses;
this does not assert an input-law estimate or a mass gap. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalConnectorFirstMoment
open YM YM.Lattice YM.Wilson YM.RG
open ExternalFrameAlignment ExternalPredictorAlignment ExternalCoarsePlaquetteGeometry
open ExternalSU2QuaternionBridge ExternalDirectionalPredictionLoop
open ExternalExceptionalConnectorSamples
open ExternalSU2ConstantField ExternalQuaternionWeightedMean ExternalLocalKernelNoise
open ExternalPlaquetteTagGauge ExternalPredictionLoopBound

def firstMoment (P : Patch) (Y : P.Connector SU2) (u : SU2.El) : ℝ :=
  ∑ x,P.weight x*distance SU2 (Y x) u

theorem firstMoment_nonneg (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    0 ≤ firstMoment P Y u :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (P.weight_nonneg x) (distance_nonneg SU2 _ _))

theorem bondCost_le_firstMoment (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    P.bondCost Y u ≤ firstMoment P Y u := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg x)
  have h0 := distance_nonneg SU2 (Y x) u
  have h2 := SU2.chord_le_two (Y x*u⁻¹)
  have he : distance SU2 (Y x) u^2=2*SU2.price (Y x*u⁻¹) := SU2.chord_price _
  change distance SU2 (Y x) u ≤ 2 at h2
  nlinarith

theorem usesBest_of_firstMoment (P : Patch) (C : KernelChoices) (Y : P.Connector SU2)
    (u : SU2.El) (h : firstMoment P Y u<C.predictor_cut) : P.usesBest C Y :=
  ((P.bond_min Y).choose_spec u).trans_lt ((bondCost_le_firstMoment P Y u).trans_lt h)

theorem best_firstMoment (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    distance SU2 (P.best Y) u ≤ 2*firstMoment P Y u := by
  have h1 := best_distance P Y u
  rw [norm_sub_rev (encode u) (encode (P.best Y)),encode_distance,
    norm_sub_rev (encode u) (connectorMean P Y)] at h1
  have h2 := mean_reference_bound P Y u
  change ‖connectorMean P Y-encode u‖ ≤ firstMoment P Y u at h2
  linarith

theorem dispersion_le_firstMoment (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    ExternalPredictorDispersion.dispersion SU2 P Y ≤ 2*firstMoment P Y u := by
  have h1 := dispersion_reference_bound P Y u
  have h2 := bondCost_le_firstMoment P Y u
  linarith

variable {c f : Side} (S : StepData c f)

theorem good_prediction_firstMoment (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1)
    (hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      16*faceSum q (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2) := by
  have hp (e : Edge (Site c)) (he : e ∈ edges q) :
      distance SU2 (S.prediction U t e) (V e)^2 ≤
        4*firstMoment S.patch (S.connector U t.1 e) (V e)^2 := by
    have hh := best_firstMoment S.patch (S.connector U t.1 e) (V e)
    have hn := firstMoment_nonneg S.patch (S.connector U t.1 e) (V e)
    have hs := (sq_le_sq₀ (distance_nonneg SU2 _ _) (by positivity :
      0 ≤ 2*firstMoment S.patch (S.connector U t.1 e) (V e))).mpr hh
    change distance SU2 (S.patch.predict S.kernel (S.connector U t.1 e) (t.2 e)) (V e)^2 ≤ _
    rw [Patch.predict,if_pos (hb e he)]
    nlinarith only [hs]
  have hh := face_distance_squared SU2 (S.prediction U t) V q
  rw [hV] at hh
  simp only [distance,inv_one,mul_one] at hh
  have hs := faceSum_mono q _ _ hp
  change faceError SU2 (S.prediction U t) V q ≤ _ at hs
  have he : faceSum q (fun e => 4*firstMoment S.patch (S.connector U t.1 e) (V e)^2)=
      4*faceSum q (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2) := by
    simp only [faceSum]; ring
  rw [he] at hs
  linarith

theorem prediction_firstMoment (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      (16+4/S.kernel.predictor_cut^2)*
        faceSum q (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2) := by
  classical
  by_cases hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)
  · have hh := good_prediction_firstMoment S U t q V hV hb
    have h0 := faceSum_nonneg q (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2)
      (fun _ => sq_nonneg _)
    have h1 : 0 ≤ 4/S.kernel.predictor_cut^2 := by positivity
    nlinarith
  · push Not at hb
    obtain ⟨e,he,hb⟩ := hb
    have hcut : S.kernel.predictor_cut ≤ firstMoment S.patch (S.connector U t.1 e) (V e) := by
      by_contra hn
      exact hb (usesBest_of_firstMoment S.patch S.kernel (S.connector U t.1 e) (V e) (lt_of_not_ge hn))
    have hs := (sq_le_sq₀ S.kernel.predictor_cut_pos.le
      (firstMoment_nonneg S.patch (S.connector U t.1 e) (V e))).mpr hcut
    have hsum := faceSum_single_le q
      (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2) (fun _ => sq_nonneg _) e he
    have hmul := mul_le_mul_of_nonneg_left (hs.trans hsum)
      (show 0 ≤ 4/S.kernel.predictor_cut^2 by positivity)
    rw [div_mul_cancel₀ 4 (pow_ne_zero 2 S.kernel.predictor_cut_pos.ne')] at hmul
    have h0 := faceSum_nonneg q (fun e => firstMoment S.patch (S.connector U t.1 e) (V e)^2)
      (fun _ => sq_nonneg _)
    have h1 := SU2.chord_nonneg (faceValue (S.prediction U t) q)
    have h2 := SU2.chord_le_two (faceValue (S.prediction U t) q)
    nlinarith

theorem prediction_firstMoment_energy (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1) (b E : ℝ)
    (h : ∀ e ∈ edges q,firstMoment S.patch (S.connector U t.1 e) (V e)^2 ≤ b*E) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      (64+16/S.kernel.predictor_cut^2)*b*E := by
  have hh := prediction_firstMoment S U t q V hV
  have hs := faceSum_mono q _ (fun _ => b*E) h
  have he : faceSum q (fun _ => b*E)=4*(b*E) := by simp only [faceSum]; ring
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 16+4/S.kernel.predictor_cut^2 by positivity)
  calc
    _ ≤ (16+4/S.kernel.predictor_cut^2)*(4*(b*E)) := hh.trans hm
    _ = _ := by ring

end UnifiedTheory.Clay.YangMills.ExternalConnectorFirstMoment
