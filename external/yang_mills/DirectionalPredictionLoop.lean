import AveragedLoopMoment

/- Project the shared SU2 loop mean back to its direction. The scalar
formula is measurable even at a zero mean, where its cost is set to four.
This removes radial bias from the loop term, but does not bound its law. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalDirectionalPredictionLoop
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean
open ExternalQuaternionLoopCancellation ExternalPredictorDispersion ExternalPredictionLoopBound
open ExternalConnectorLoopGeometry ExternalCoarsePlaquetteGeometry ExternalPlaquetteTagGauge
open ExternalAveragedPredictionLoop
open scoped Quaternion RealInnerProductSpace

theorem best_distance (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    ‖encode u-encode (P.best Y)‖ ≤ 2*‖encode u-connectorMean P Y‖ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (encode u) (connectorMean P Y) (encode (P.best Y))
  rw [best_defect] at ht
  have hn := norm_sub_norm_le (encode u) (connectorMean P Y)
  rw [encode_norm] at hn
  linarith

theorem four_mean_defect {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (hm : ∑ i,w i=1)
    (a b c d : ι → ℍ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (hc : ∀ i,‖c i‖ ≤ 1) (hd : ∀ i,‖d i‖ ≤ 1)
    (p q r s : ℍ) (hp : ‖p‖=1) (hq : ‖q‖=1) (hr : ‖r‖=1)
    (hpa : ‖mean w a-p‖ ≤ variance w a) (hqb : ‖mean w b-q‖ ≤ variance w b)
    (hrc : ‖mean w c-r‖ ≤ variance w c) (hsd : ‖mean w d-s‖ ≤ variance w d) :
    ‖p*q*r*s-mean w (fun i => a i*b i*c i*d i)‖ ≤
      (5/2 : ℝ)*(variance w a+variance w b+variance w c+variance w d) := by
  let M := mean w a*mean w b*mean w c*mean w d
  have h1 := mean_four_bound w hw hm a b c d ha hb hc hd
  have h2 := four_product_distance (mean w a) (mean w b) (mean w c) (mean w d) p q r s
    (mean_norm_le_one w hw hm b hb) (mean_norm_le_one w hw hm c hc)
    (mean_norm_le_one w hw hm d hd) hp.le hq.le hr.le
  have ht := norm_sub_le_norm_sub_add_norm_sub (p*q*r*s) M (mean w (fun i => a i*b i*c i*d i))
  rw [norm_sub_rev (p*q*r*s) M,norm_sub_rev M (mean w (fun i => a i*b i*c i*d i))] at ht
  dsimp only [M] at ht
  linarith

theorem best_four_mean_defect (P : Patch) (a b c d : P.Connector SU2) :
    ‖encode (P.best a*P.best b*(P.best c)⁻¹*(P.best d)⁻¹)-
      connectorMean P (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹)‖ ≤
      (5/2 : ℝ)*(dispersion SU2 P a+dispersion SU2 P b+dispersion SU2 P c+dispersion SU2 P d) := by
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
  have hh := four_mean_defect P.weight P.weight_nonneg P.weight_sum
    (fun y => encode (a y)) (fun y => encode (b y))
    (fun y => star (encode (c y))) (fun y => star (encode (d y)))
    (hn a) (hn b) (hs c) (hs d)
    (encode (P.best a)) (encode (P.best b)) (star (encode (P.best c))) (star (encode (P.best d)))
    (encode_norm _) (encode_norm _) (by rw [norm_star,encode_norm]) (hp a) (hp b) (hps c) (hps d)
  simpa only [connectorMean,encode_mul,encode_inv,variance_star,connector_variance] using hh

theorem best_loop_direction_bound (P : Patch) (a b c d : P.Connector SU2) :
    SU2.chord (P.best a*P.best b*(P.best c)⁻¹*(P.best d)⁻¹)^2 ≤
      2*SU2.chord (P.best (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹))^2+
      200*(dispersion SU2 P a^2+dispersion SU2 P b^2+dispersion SU2 P c^2+dispersion SU2 P d^2) := by
  let u := P.best a*P.best b*(P.best c)⁻¹*(P.best d)⁻¹
  let v := P.best (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹)
  let B := dispersion SU2 P a+dispersion SU2 P b+dispersion SU2 P c+dispersion SU2 P d
  have h1 := best_four_mean_defect P a b c d
  change ‖encode u-connectorMean P (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹)‖ ≤ (5/2 : ℝ)*B at h1
  have h2 := best_distance P (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹) u
  change ‖encode u-encode v‖ ≤ 2*‖encode u-connectorMean P (fun y => a y*b y*(c y)⁻¹*(d y)⁻¹)‖ at h2
  have ht := norm_sub_le_norm_sub_add_norm_sub (encode u) (encode v) 1
  have hh : SU2.chord u ≤ SU2.chord v+5*B := by
    rw [chord_encode,chord_encode]
    linarith only [h1,h2,ht]
  have hB : 0 ≤ B := by
    dsimp only [B]
    have := dispersion_nonneg SU2 P a
    have := dispersion_nonneg SU2 P b
    have := dispersion_nonneg SU2 P c
    have := dispersion_nonneg SU2 P d
    linarith
  have hs : B^2 ≤ 4*(dispersion SU2 P a^2+dispersion SU2 P b^2+dispersion SU2 P c^2+dispersion SU2 P d^2) := by
    dsimp only [B]
    nlinarith [sq_nonneg (dispersion SU2 P a-dispersion SU2 P b),sq_nonneg (dispersion SU2 P a-dispersion SU2 P c),
      sq_nonneg (dispersion SU2 P a-dispersion SU2 P d),sq_nonneg (dispersion SU2 P b-dispersion SU2 P c),
      sq_nonneg (dispersion SU2 P b-dispersion SU2 P d),sq_nonneg (dispersion SU2 P c-dispersion SU2 P d)]
  have hsum : 0 ≤ SU2.chord v+5*B := add_nonneg (SU2.chord_nonneg v) (mul_nonneg (by norm_num) hB)
  have hsq := (sq_le_sq₀ (SU2.chord_nonneg u) hsum).mpr hh
  change SU2.chord u^2 ≤ 2*SU2.chord v^2+_
  nlinarith [sq_nonneg (SU2.chord v-5*B)]

def directionalChord (P : Patch) (Y : P.Connector SU2) : ℝ :=
  if dispersion SU2 P Y=1 then 4 else
    2-(2-(∑ y,P.weight y*SU2.chord (Y y)^2))/Real.sqrt (1-dispersion SU2 P Y)

theorem mean_radius (P : Patch) (Y : P.Connector SU2) :
    Real.sqrt (1-dispersion SU2 P Y)=‖connectorMean P Y‖ := by
  rw [dispersion_mean,show 1-(1-‖connectorMean P Y‖^2)=‖connectorMean P Y‖^2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

theorem zero_mean_iff (P : Patch) (Y : P.Connector SU2) :
    connectorMean P Y=0 ↔ dispersion SU2 P Y=1 := by
  rw [dispersion_mean]
  constructor
  · intro h; simp [h]
  · intro h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (connectorMean P Y)])

theorem directionalChord_eq (P : Patch) (Y : P.Connector SU2) (h : connectorMean P Y≠0) :
    directionalChord P Y=SU2.chord (P.best Y)^2 := by
  have hD : dispersion SU2 P Y≠1 := fun hh => h ((zero_mean_iff P Y).mpr hh)
  have hR : (∑ y,P.weight y*SU2.chord (Y y)^2)=2*(1-inner ℝ (connectorMean P Y) 1) := by
    have hh := bondCost_mean P Y 1
    rw [encode_one] at hh
    rw [← hh]
    simp only [SU2.chord_price,Patch.bondCost,inv_one,mul_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hi : inner ℝ (connectorMean P Y) 1=‖connectorMean P Y‖*inner ℝ (encode (P.best Y)) 1 := by
    conv_lhs => rw [best_mean P Y]
    rw [real_inner_smul_left]
  have hc : SU2.chord (P.best Y)^2=2*(1-inner ℝ (encode (P.best Y)) 1) := by
    rw [chord_encode,norm_sub_sq_real,encode_norm,norm_one]
    ring
  rw [directionalChord,if_neg hD,mean_radius,hR,hi,hc]
  field_simp [norm_ne_zero_iff.mpr h]
  ring

theorem best_chord_le_directionalChord (P : Patch) (Y : P.Connector SU2) :
    SU2.chord (P.best Y)^2 ≤ directionalChord P Y := by
  by_cases h : connectorMean P Y=0
  · rw [directionalChord,if_pos ((zero_mean_iff P Y).mp h)]
    have := SU2.chord_le_two (P.best Y)
    have := SU2.chord_nonneg (P.best Y)
    nlinarith
  · exact (directionalChord_eq P Y h).symm.le

theorem directionalChord_nonneg (P : Patch) (Y : P.Connector SU2) :
    0 ≤ directionalChord P Y := (sq_nonneg _).trans (best_chord_le_directionalChord P Y)

theorem directionalChord_le_four (P : Patch) (Y : P.Connector SU2) :
    directionalChord P Y ≤ 4 := by
  by_cases h : connectorMean P Y=0
  · rw [directionalChord,if_pos ((zero_mean_iff P Y).mp h)]
  · rw [directionalChord_eq P Y h]
    have := SU2.chord_le_two (P.best Y)
    have := SU2.chord_nonneg (P.best Y)
    nlinarith

theorem radial_direction_zero (P : Patch) (Y : P.Connector SU2) (a : ℝ) (ha : 0<a)
    (h : connectorMean P Y=a • (1 : ℍ)) : directionalChord P Y=0 := by
  have hn : ‖connectorMean P Y‖=a := by rw [h,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos ha]
  have hz : connectorMean P Y≠0 := norm_ne_zero_iff.mp (hn.trans_ne ha.ne')
  have hb := best_mean P Y
  rw [hn,h] at hb
  have he : encode (P.best Y)=1 := by
    exact (smul_right_injective ℍ ha.ne' hb).symm
  rw [directionalChord_eq P Y hz,chord_encode,he,sub_self,norm_zero,zero_pow (by norm_num : 2≠0)]

variable {c f : Side} (S : StepData c f)

def directionalError (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  directionalChord S.patch (loopSamples S U r q)

theorem directionalError_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ directionalError S U r q := directionalChord_nonneg _ _

theorem directionalError_le_four (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    directionalError S U r q ≤ 4 := directionalChord_le_four _ _

theorem good_prediction_directional_loop (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      2*directionalError S U t.1 q+200*squaredDispersion S U t.1 q := by
  have hp (e : Edge (Site c)) (he : e ∈ edges q) :
      S.prediction U t e=S.patch.best (S.connector U t.1 e) := by
    change S.patch.predict S.kernel (S.connector U t.1 e) (t.2 e)=_
    simp only [Patch.predict,if_pos (hb e he)]
  rw [face_product,hp _ (by simp [edges]),hp _ (by simp [edges]),
    hp _ (by simp [edges]),hp _ (by simp [edges])]
  have hh := best_loop_direction_bound S.patch
    (S.connector U t.1 (q.1,q.2.val.1))
    (S.connector U t.1 (q.1+step q.2.val.1,q.2.val.2))
    (S.connector U t.1 (q.1+step q.2.val.2,q.2.val.1))
    (S.connector U t.1 (q.1,q.2.val.2))
  have he : loopSamples S U t.1 q=(fun y =>
      S.connector U t.1 (q.1,q.2.val.1) y*
      S.connector U t.1 (q.1+step q.2.val.1,q.2.val.2) y*
      (S.connector U t.1 (q.1+step q.2.val.2,q.2.val.1) y)⁻¹*
      (S.connector U t.1 (q.1,q.2.val.2) y)⁻¹) := by
    funext y
    exact face_product (connectorField SU2 S U t.1 y) q
  have hH := best_chord_le_directionalChord S.patch (loopSamples S U t.1 q)
  rw [he] at hH
  simp only [directionalError,he,squaredDispersion,faceSum]
  linarith only [hh,hH]

omit S in
def directionalFactor (C : KernelChoices) : ℝ := 200+4/C.predictor_cut^2

omit S in
theorem directionalFactor_ge_two_hundred (C : KernelChoices) : 200 ≤ directionalFactor C := by
  have hp : 0 ≤ 4/C.predictor_cut^2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold directionalFactor; linarith

def directionalControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  2*directionalError S U r q+directionalFactor S.kernel*squaredDispersion S U r q

theorem directionalControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ directionalControl S U r q := by
  have hA := directionalError_nonneg S U r q
  have hB := squaredDispersion_nonneg S U r q
  have hK : 0 ≤ directionalFactor S.kernel := (by norm_num : (0 : ℝ) ≤ 200).trans (directionalFactor_ge_two_hundred _)
  exact add_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg hK hB)

theorem prediction_directional_control (U : Config SU2 f) (t : S.Choices) (q : Face (Per c)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤ directionalControl S U t.1 q := by
  classical
  by_cases hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)
  · have hh := good_prediction_directional_loop S U t q hb
    have hc := mul_le_mul_of_nonneg_right (directionalFactor_ge_two_hundred S.kernel) (squaredDispersion_nonneg S U t.1 q)
    unfold directionalControl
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
    have hA := directionalError_nonneg S U t.1 q
    have hB := squaredDispersion_nonneg S U t.1 q
    have hc := SU2.chord_le_two (faceValue (S.prediction U t) q)
    have hn := SU2.chord_nonneg (faceValue (S.prediction U t) q)
    unfold directionalControl directionalFactor
    nlinarith

theorem directionalControl_le_constant (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    directionalControl S U r q ≤ 8+16*directionalFactor S.kernel := by
  have hA := directionalError_le_four S U r q
  have hD := mul_le_mul_of_nonneg_left (squaredDispersion_le_sixteen S U r q)
    ((by norm_num : (0 : ℝ) ≤ 200).trans (directionalFactor_ge_two_hundred S.kernel))
  unfold directionalControl
  linarith

theorem directionalError_measurable (h : S.patch.Branches S.kernel SU2) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config SU2 f => directionalError S U r q) := by
  have hd := (dispersion_continuous SU2 S.patch).measurable.comp (loopSamples_measurable S h r q)
  have hR := (rectangleEnergy_continuous SU2 S q).measurable
  have he (U : Config SU2 f) : directionalError S U r q=
      if dispersion SU2 S.patch (loopSamples S U r q)=1 then 4 else
        2-(2-rectangleEnergy SU2 S U q)/Real.sqrt (1-dispersion SU2 S.patch (loopSamples S U r q)) := by
    simp only [directionalError,directionalChord,loopSamples,connector_face_chord,rectangleEnergy]
  simp only [he]
  exact Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
    (measurable_const.sub ((measurable_const.sub hR).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub hd))))

theorem directionalControl_measurable (h : S.patch.Branches S.kernel SU2) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config SU2 f => directionalControl S U r q) := by
  have hd (e : Edge (Site c)) : Measurable (fun U : Config SU2 f => dispersion SU2 S.patch (S.connector U r e)^2) :=
    ((dispersion_continuous SU2 S.patch).measurable.comp (S.connector_meas h r e)).pow_const 2
  have hD : Measurable (fun U : Config SU2 f => squaredDispersion S U r q) :=
    (((hd _).add (hd _)).add (hd _)).add (hd _)
  exact ((directionalError_measurable S h r q).const_mul 2).add (hD.const_mul _)

/-- Retain whichever of the two certified controls is smaller. -/
def refinedControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  min (averagedControl S U r q) (directionalControl S U r q)

theorem refinedControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ refinedControl S U r q := le_min (averagedControl_nonneg S U r q) (directionalControl_nonneg S U r q)

theorem prediction_refined_control (U : Config SU2 f) (t : S.Choices) (q : Face (Per c)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤ refinedControl S U t.1 q :=
  le_min (prediction_averaged_control S U t q) (prediction_directional_control S U t q)

theorem refinedControl_le_averaged (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    refinedControl S U r q ≤ averagedControl S U r q := min_le_left _ _

theorem refinedControl_le_directional (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    refinedControl S U r q ≤ directionalControl S U r q := min_le_right _ _

theorem refinedControl_le_constant (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) :
    refinedControl S U r q ≤ 8+16*squaredFactor S.kernel :=
  (refinedControl_le_averaged S U r q).trans (averagedControl_le_constant S U r q)

theorem refinedControl_measurable (h : S.patch.Branches S.kernel SU2) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config SU2 f => refinedControl S U r q) :=
  (averagedControl_measurable S h r q).min (directionalControl_measurable S h r q)

theorem pair_refined_control (U W : Config SU2 f) (t s : S.Choices) (q : Face (Per c)) :
    ExternalFrameAlignment.distance SU2 (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2 ≤
      2*refinedControl S U t.1 q+2*refinedControl S W s.1 q := by
  have hh := ExternalFrameAlignment.distance_sq_triangle SU2 (faceValue (S.prediction U t) q) 1
    (faceValue (S.prediction W s) q)
  simp only [ExternalFrameAlignment.distance,inv_one,mul_one,one_mul,SU2.chord_inv] at hh
  have hU := prediction_refined_control S U t q
  have hW := prediction_refined_control S W s q
  exact hh.trans (by linarith)

end UnifiedTheory.Clay.YangMills.ExternalDirectionalPredictionLoop
