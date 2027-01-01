import QuaternionLoopCancellation

/- Actual SU2 predicted-loop control retaining cancellation of the shared
sample loop. Dispersion enters quadratically, on all predictor branches. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalAveragedPredictionLoop
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean
open ExternalQuaternionLoopCancellation ExternalPredictorDispersion ExternalPredictionLoopBound
open ExternalConnectorLoopGeometry ExternalCoarsePlaquetteGeometry ExternalPlaquetteTagGauge
open scoped Quaternion RealInnerProductSpace

theorem mean_error_identity (P : Patch) (Y : P.Connector SU2) :
    ‖connectorMean P Y-1‖^2=(∑ y,P.weight y*SU2.chord (Y y)^2)-dispersion SU2 P Y := by
  have hb := bondCost_mean P Y 1
  rw [encode_one] at hb
  have he : (∑ y,P.weight y*SU2.chord (Y y)^2)=2*P.bondCost Y 1 := by
    simp only [SU2.chord_price,Patch.bondCost,inv_one,mul_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [he,hb,dispersion_mean,norm_sub_sq_real,norm_one]
  ring

theorem best_loop_bound (P : Patch) (a b c d : P.Connector SU2) :
    SU2.chord (P.best a*P.best b*(P.best c)⁻¹*(P.best d)⁻¹)^2 ≤
      2*‖mean P.weight (fun y => encode (a y*b y*(c y)⁻¹*(d y)⁻¹))-1‖^2+
      50*(dispersion SU2 P a^2+dispersion SU2 P b^2+dispersion SU2 P c^2+dispersion SU2 P d^2) := by
  have hn (Y : P.Connector SU2) : ∀ y,‖encode (Y y)‖ ≤ 1 := fun y => (encode_norm _).le
  have hs (Y : P.Connector SU2) : ∀ y,‖star (encode (Y y))‖ ≤ 1 := by
    intro y; rw [norm_star]; exact hn Y y
  have hp (Y : P.Connector SU2) : ‖mean P.weight (fun y => encode (Y y))-encode (P.best Y)‖ ≤
      variance P.weight (fun y => encode (Y y)) := by
    rw [connector_variance]
    exact best_defect_le_dispersion P Y
  have hps (Y : P.Connector SU2) : ‖mean P.weight (fun y => star (encode (Y y)))-star (encode (P.best Y))‖ ≤
      variance P.weight (fun y => star (encode (Y y))) := by
    rw [mean_star,← star_sub,norm_star,variance_star]
    exact hp Y
  have hh := normalized_loop_bound P.weight P.weight_nonneg P.weight_sum
    (fun y => encode (a y)) (fun y => encode (b y))
    (fun y => star (encode (c y))) (fun y => star (encode (d y)))
    (hn a) (hn b) (hs c) (hs d)
    (encode (P.best a)) (encode (P.best b)) (star (encode (P.best c))) (star (encode (P.best d)))
    (encode_norm _) (encode_norm _) (by rw [norm_star,encode_norm]) (hp a) (hp b) (hps c) (hps d)
  simpa only [chord_encode,encode_mul,encode_inv,variance_star,connector_variance] using hh

variable {c f : Side} (S : StepData c f)

def loopSamples (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : S.patch.Connector SU2 :=
  fun y => faceValue (connectorField SU2 S U r y) q

def averagedError (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  ‖connectorMean S.patch (loopSamples S U r q)-1‖^2

def squaredDispersion (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  faceSum q (fun e => dispersion SU2 S.patch (S.connector U r e)^2)

theorem averagedError_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ averagedError S U r q := sq_nonneg _

theorem averagedError_cancellation (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    averagedError S U r q=rectangleEnergy SU2 S U q-dispersion SU2 S.patch (loopSamples S U r q) := by
  rw [averagedError,mean_error_identity]
  simp only [loopSamples,connector_face_chord,rectangleEnergy]

theorem averagedError_le_four (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    averagedError S U r q ≤ 4 := by
  rw [averagedError_cancellation]
  have hD := dispersion_nonneg SU2 S.patch (loopSamples S U r q)
  have hR := rectangleEnergy_le_four SU2 S U q
  linarith

theorem squaredDispersion_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ squaredDispersion S U r q := faceSum_nonneg q _ (fun _ => sq_nonneg _)

theorem squaredDispersion_le_sixteen (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    squaredDispersion S U r q ≤ 16 := by
  have hh := faceSum_mono q (fun e => dispersion SU2 S.patch (S.connector U r e)^2) (fun _ => 4) (by
    intro e _
    have hn := dispersion_nonneg SU2 S.patch (S.connector U r e)
    have hb := dispersion_le_two SU2 S.patch (S.connector U r e)
    nlinarith)
  norm_num [faceSum] at hh
  exact hh

theorem good_prediction_averaged_loop (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      2*averagedError S U t.1 q+50*squaredDispersion S U t.1 q := by
  have hp (e : Edge (Site c)) (he : e ∈ edges q) :
      S.prediction U t e=S.patch.best (S.connector U t.1 e) := by
    change S.patch.predict S.kernel (S.connector U t.1 e) (t.2 e)=_
    simp only [Patch.predict,if_pos (hb e he)]
  rw [face_product,hp _ (by simp [edges]),hp _ (by simp [edges]),
    hp _ (by simp [edges]),hp _ (by simp [edges])]
  have hh := best_loop_bound S.patch
    (S.connector U t.1 (q.1,q.2.val.1))
    (S.connector U t.1 (q.1+step q.2.val.1,q.2.val.2))
    (S.connector U t.1 (q.1+step q.2.val.2,q.2.val.1))
    (S.connector U t.1 (q.1,q.2.val.2))
  simpa only [averagedError,connectorMean,loopSamples,face_product,connectorField,squaredDispersion,faceSum] using hh

omit S in
def squaredFactor (C : KernelChoices) : ℝ := 50+4/C.predictor_cut^2

omit S in
theorem squaredFactor_ge_fifty (C : KernelChoices) : 50 ≤ squaredFactor C := by
  have hp : 0 ≤ 4/C.predictor_cut^2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold squaredFactor; linarith

def averagedControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  2*averagedError S U r q+squaredFactor S.kernel*squaredDispersion S U r q

theorem averagedControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ averagedControl S U r q := by
  have hA := averagedError_nonneg S U r q
  have hB := squaredDispersion_nonneg S U r q
  have hK : 0 ≤ squaredFactor S.kernel := (by norm_num : (0 : ℝ) ≤ 50).trans (squaredFactor_ge_fifty _)
  exact add_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg hK hB)

theorem prediction_averaged_control (U : Config SU2 f) (t : S.Choices) (q : Face (Per c)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤ averagedControl S U t.1 q := by
  classical
  by_cases hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)
  · have hh := good_prediction_averaged_loop S U t q hb
    have hc := mul_le_mul_of_nonneg_right (squaredFactor_ge_fifty S.kernel) (squaredDispersion_nonneg S U t.1 q)
    unfold averagedControl
    linarith
  · push Not at hb
    obtain ⟨e,he,hb⟩ := hb
    have hd := fallback_dispersion SU2 S.patch S.kernel (S.connector U t.1 e) hb
    have hs := faceSum_single_le q (fun e => dispersion SU2 S.patch (S.connector U t.1 e)^2)
      (fun _ => sq_nonneg _) e he
    have hcut : S.kernel.predictor_cut^2 ≤ squaredDispersion S U t.1 q := by
      have hn := S.kernel.predictor_cut_pos
      exact (by nlinarith : S.kernel.predictor_cut^2 ≤ dispersion SU2 S.patch (S.connector U t.1 e)^2).trans hs
    have hp : 0 ≤ 4/S.kernel.predictor_cut^2 := div_nonneg (by norm_num) (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hcut hp
    rw [div_mul_cancel₀ 4 (pow_ne_zero 2 S.kernel.predictor_cut_pos.ne')] at hh
    have hA := averagedError_nonneg S U t.1 q
    have hB := squaredDispersion_nonneg S U t.1 q
    have hc := SU2.chord_le_two (faceValue (S.prediction U t) q)
    have hn := SU2.chord_nonneg (faceValue (S.prediction U t) q)
    unfold averagedControl squaredFactor
    nlinarith

theorem averagedControl_le_constant (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    averagedControl S U r q ≤ 8+16*squaredFactor S.kernel := by
  have hA := averagedError_le_four S U r q
  have hD := mul_le_mul_of_nonneg_left (squaredDispersion_le_sixteen S U r q)
    ((by norm_num : (0 : ℝ) ≤ 50).trans (squaredFactor_ge_fifty S.kernel))
  unfold averagedControl
  linarith

theorem loopSamples_measurable (h : S.patch.Branches S.kernel SU2) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config SU2 f => loopSamples S U r q) := by
  have he (e : Edge (Site c)) (y : S.patch.Points) :
      Measurable (fun U : Config SU2 f => S.connector U r e y) :=
    (measurable_pi_apply y).comp (S.connector_meas h r e)
  apply measurable_pi_lambda
  intro y
  simp only [loopSamples,face_product,connectorField]
  exact (((he _ y).mul (he _ y)).mul (he _ y).inv).mul (he _ y).inv

theorem averagedControl_measurable (h : S.patch.Branches S.kernel SU2) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config SU2 f => averagedControl S U r q) := by
  have hA : Measurable (fun U : Config SU2 f => averagedError S U r q) := by
    simp only [averagedError_cancellation]
    exact (rectangleEnergy_continuous SU2 S q).measurable.sub
      ((dispersion_continuous SU2 S.patch).measurable.comp (loopSamples_measurable S h r q))
  have hd (e : Edge (Site c)) : Measurable (fun U : Config SU2 f => dispersion SU2 S.patch (S.connector U r e)^2) :=
    ((dispersion_continuous SU2 S.patch).measurable.comp (S.connector_meas h r e)).pow_const 2
  have hD : Measurable (fun U : Config SU2 f => squaredDispersion S U r q) :=
    (((hd _).add (hd _)).add (hd _)).add (hd _)
  exact (hA.const_mul 2).add (hD.const_mul _)

theorem pair_averaged_control (U W : Config SU2 f) (t s : S.Choices) (q : Face (Per c)) :
    ExternalFrameAlignment.distance SU2 (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2 ≤
      2*averagedControl S U t.1 q+2*averagedControl S W s.1 q := by
  have hh := ExternalFrameAlignment.distance_sq_triangle SU2 (faceValue (S.prediction U t) q) 1
    (faceValue (S.prediction W s) q)
  simp only [ExternalFrameAlignment.distance,inv_one,mul_one,one_mul,SU2.chord_inv] at hh
  have hU := prediction_averaged_control S U t q
  have hW := prediction_averaged_control S W s q
  exact hh.trans (by linarith)

end UnifiedTheory.Clay.YangMills.ExternalAveragedPredictionLoop
