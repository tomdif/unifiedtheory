import PredictorDispersion

/- A pointwise bound for the actual predicted plaquette on every branch.
The costs are a normalized average of fine block rectangles and normalized
pair dispersion of the actual connectors, not maxima over patch routes. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictionLoopBound
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalFrameAlignment ExternalPredictorAlignment ExternalCoarsePlaquetteGeometry
open ExternalConnectorLoopGeometry ExternalPredictorDispersion ExternalPlaquetteTagGauge

variable (G : Gauge) {c f : Side} (S : StepData c f)

omit G S in
def faceSum (q : Face (Per c)) (F : Edge (Site c) → ℝ) : ℝ :=
  F (q.1,q.2.val.1)+F (q.1+step q.2.val.1,q.2.val.2)+
    F (q.1+step q.2.val.2,q.2.val.1)+F (q.1,q.2.val.2)

omit G S in
theorem faceSum_nonneg (q : Face (Per c)) (F : Edge (Site c) → ℝ) (hF : ∀ e, 0 ≤ F e) :
    0 ≤ faceSum q F := add_nonneg (add_nonneg (add_nonneg (hF _) (hF _)) (hF _)) (hF _)

omit G S in
theorem faceSum_mono (q : Face (Per c)) (F H : Edge (Site c) → ℝ)
    (h : ∀ e ∈ edges q, F e ≤ H e) : faceSum q F ≤ faceSum q H := by
  exact add_le_add (add_le_add (add_le_add (h _ (by simp [edges]))
    (h _ (by simp [edges]))) (h _ (by simp [edges]))) (h _ (by simp [edges]))

omit G S in
theorem faceSum_single_le (q : Face (Per c)) (F : Edge (Site c) → ℝ)
    (hF : ∀ e, 0 ≤ F e) (e : Edge (Site c)) (he : e ∈ edges q) : F e ≤ faceSum q F := by
  have h0 := hF (q.1,q.2.val.1)
  have h1 := hF (q.1+step q.2.val.1,q.2.val.2)
  have h2 := hF (q.1+step q.2.val.2,q.2.val.1)
  have h3 := hF (q.1,q.2.val.2)
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he
  unfold faceSum
  rcases he with rfl | rfl | rfl | rfl <;> linarith

def faceDispersion (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  faceSum q (fun e => dispersion G S.patch (S.connector U r e))

def faceMismatch (U : Config G f) (t : S.Choices) (q : Face (Per c)) : ℝ :=
  faceSum q (fun e => ∑ y, S.patch.weight y*distance G (S.prediction U t e) (S.connector U t.1 e y)^2)

theorem faceDispersion_nonneg (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ faceDispersion G S U r q := faceSum_nonneg q _ (fun _ => dispersion_nonneg G S.patch _)

theorem faceDispersion_le_eight (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) :
    faceDispersion G S U r q ≤ 8 := by
  have hh := faceSum_mono q (fun e => dispersion G S.patch (S.connector U r e)) (fun _ => 2)
    (fun e _ => dispersion_le_two G S.patch _)
  norm_num [faceSum] at hh
  exact hh

theorem faceError_weighted (U : Config G f) (t : S.Choices) (q : Face (Per c)) :
    (∑ y, S.patch.weight y*faceError G (S.prediction U t) (connectorField G S U t.1 y) q)=
      faceMismatch G S U t q := by
  simp [faceError,faceMismatch,faceSum,connectorField,mul_add,Finset.sum_add_distrib]

theorem prediction_loop_mismatch (U : Config G f) (t : S.Choices) (q : Face (Per c)) :
    G.chord (faceValue (S.prediction U t) q)^2 ≤
      2*rectangleEnergy G S U q+8*faceMismatch G S U t q := by
  have hp (y : S.patch.Points) :
      S.patch.weight y*G.chord (faceValue (S.prediction U t) q)^2 ≤
        2*(S.patch.weight y*G.chord (faceValue (rawBlockField G S U y) q)^2)+
        8*(S.patch.weight y*faceError G (S.prediction U t) (connectorField G S U t.1 y) q) := by
    have hh := mul_le_mul_of_nonneg_left
      (chord_face_control G (S.prediction U t) (connectorField G S U t.1 y) q) (S.patch.weight_nonneg y)
    rw [connector_face_chord] at hh
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  rw [← Finset.sum_mul,S.patch.weight_sum,one_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,faceError_weighted] at hs
  exact hs

theorem good_faceMismatch (U : Config G f) (t : S.Choices) (q : Face (Per c))
    (hb : ∀ e ∈ edges q, S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    faceMismatch G S U t q ≤ 2*faceDispersion G S U t.1 q := by
  have hh := faceSum_mono q
    (fun e => ∑ y, S.patch.weight y*distance G (S.prediction U t e) (S.connector U t.1 e y)^2)
    (fun e => 2*dispersion G S.patch (S.connector U t.1 e))
    (fun e he => good_predictor_mismatch G S.patch S.kernel _ (hb e he) (t.2 e))
  have he : faceSum q (fun e => 2*dispersion G S.patch (S.connector U t.1 e))=
      2*faceDispersion G S U t.1 q := by simp only [faceDispersion,faceSum]; ring
  rw [he] at hh
  exact hh

theorem good_prediction_loop (U : Config G f) (t : S.Choices) (q : Face (Per c))
    (hb : ∀ e ∈ edges q, S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    G.chord (faceValue (S.prediction U t) q)^2 ≤
      2*rectangleEnergy G S U q+16*faceDispersion G S U t.1 q := by
  have hh := prediction_loop_mismatch G S U t q
  have hm := good_faceMismatch G S U t q hb
  linarith

omit G S in
def dispersionFactor (C : KernelChoices) : ℝ := 16+4/C.predictor_cut

omit G S in
theorem dispersionFactor_ge_sixteen (C : KernelChoices) : 16 ≤ dispersionFactor C := by
  have hp : 0 ≤ 4/C.predictor_cut := div_nonneg (by norm_num) C.predictor_cut_pos.le
  unfold dispersionFactor
  linarith

def loopControl (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) : ℝ :=
  2*rectangleEnergy G S U q+dispersionFactor S.kernel*faceDispersion G S U r q

theorem loopControl_nonneg (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) :
    0 ≤ loopControl G S U r q :=
  add_nonneg (mul_nonneg (by norm_num) (rectangleEnergy_nonneg G S U q))
    (mul_nonneg (le_trans (by norm_num) (dispersionFactor_ge_sixteen S.kernel)) (faceDispersion_nonneg G S U r q))

theorem loopControl_le_constant (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) :
    loopControl G S U r q ≤ 8+8*dispersionFactor S.kernel := by
  have hR := rectangleEnergy_le_four G S U q
  have hD := mul_le_mul_of_nonneg_left (faceDispersion_le_eight G S U r q)
    (le_trans (by norm_num) (dispersionFactor_ge_sixteen S.kernel))
  unfold loopControl
  linarith

theorem prediction_loop_control (U : Config G f) (t : S.Choices) (q : Face (Per c)) :
    G.chord (faceValue (S.prediction U t) q)^2 ≤ loopControl G S U t.1 q := by
  classical
  by_cases hb : ∀ e ∈ edges q, S.patch.usesBest S.kernel (S.connector U t.1 e)
  · have hh := good_prediction_loop G S U t q hb
    have hc := mul_le_mul_of_nonneg_right (dispersionFactor_ge_sixteen S.kernel)
      (faceDispersion_nonneg G S U t.1 q)
    unfold loopControl
    linarith
  · push Not at hb
    obtain ⟨e,he,hb⟩ := hb
    have hd := fallback_dispersion G S.patch S.kernel (S.connector U t.1 e) hb
    have hs := faceSum_single_le q (fun e => dispersion G S.patch (S.connector U t.1 e))
      (fun e => dispersion_nonneg G S.patch _) e he
    have hcut : S.kernel.predictor_cut ≤ faceDispersion G S U t.1 q := hd.trans hs
    have hp : 0 ≤ 4/S.kernel.predictor_cut := div_nonneg (by norm_num) S.kernel.predictor_cut_pos.le
    have hh := mul_le_mul_of_nonneg_left hcut hp
    rw [div_mul_cancel₀ 4 S.kernel.predictor_cut_pos.ne'] at hh
    have hR := rectangleEnergy_nonneg G S U q
    have hD := faceDispersion_nonneg G S U t.1 q
    have hc := G.chord_le_two (faceValue (S.prediction U t) q)
    have hn := G.chord_nonneg (faceValue (S.prediction U t) q)
    unfold loopControl dispersionFactor
    nlinarith

theorem loopControl_measurable (h : S.patch.Branches S.kernel G) (r : S.SitesChoice)
    (q : Face (Per c)) : Measurable (fun U : Config G f => loopControl G S U r q) := by
  have hd (e : Edge (Site c)) : Measurable (fun U : Config G f => dispersion G S.patch (S.connector U r e)) :=
    (dispersion_continuous G S.patch).measurable.comp (S.connector_meas h r e)
  have hD : Measurable (fun U : Config G f => faceDispersion G S U r q) :=
    (((hd _).add (hd _)).add (hd _)).add (hd _)
  exact ((rectangleEnergy_continuous G S q).measurable.const_mul 2).add (hD.const_mul _)

theorem pair_loop_control (U W : Config G f) (t s : S.Choices) (q : Face (Per c)) :
    distance G (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2 ≤
      2*loopControl G S U t.1 q+2*loopControl G S W s.1 q := by
  have hh := distance_sq_triangle G (faceValue (S.prediction U t) q) 1 (faceValue (S.prediction W s) q)
  simp only [distance,inv_one,mul_one,one_mul,G.chord_inv] at hh
  have hU := prediction_loop_control G S U t q
  have hW := prediction_loop_control G S W s q
  exact hh.trans (by linarith)

end UnifiedTheory.Clay.YangMills.ExternalPredictionLoopBound
