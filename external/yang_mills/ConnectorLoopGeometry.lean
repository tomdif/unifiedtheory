import PlaquetteTagGauge

/- Shared endpoint frames cancel around a connector plaquette, before the
nonlinear predictor is applied. The remaining loop is an actual translated
fine-field block rectangle, with no worst-route reference gauge. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalConnectorLoopGeometry
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalWilsonConnectorMoments ExternalCoarsePlaquetteGeometry ExternalWilsonPlaquetteMoments

variable (G : Gauge) {c f : Side} (S : StepData c f)

def rawBlockField (U : Config G f) (y : S.patch.Points) : Config G c := fun e =>
  travel (expandAt (S.ratio.embed e.1) U) y.val (blockWalk S.patch e.2)

def connectorField (U : Config G f) (r : S.SitesChoice) (y : S.patch.Points) : Config G c :=
  fun e => S.connector U r e y

theorem connectorField_gauge (U : Config G f) (r : S.SitesChoice) (y : S.patch.Points) :
    connectorField G S U r y=gauge (fun x => S.frames U r x y) (rawBlockField G S U y) := rfl

theorem connector_face_value (U : Config G f) (r : S.SitesChoice) (y : S.patch.Points)
    (q : Face (Per c)) : faceValue (connectorField G S U r y) q=
      S.frames U r q.1 y*faceValue (rawBlockField G S U y) q*(S.frames U r q.1 y)⁻¹ := by
  rw [connectorField_gauge,face_gauge]

theorem connector_face_chord (U : Config G f) (r : S.SitesChoice) (y : S.patch.Points)
    (q : Face (Per c)) : G.chord (faceValue (connectorField G S U r y) q)=
      G.chord (faceValue (rawBlockField G S U y) q) := by
  rw [connector_face_value,G.chord_conj]

theorem rawBlockField_translate (U : Config G f) (y : S.patch.Points) :
    rawBlockField G S U y=centerTransport G S (translate (wrap f y.val) U) := by
  funext e
  unfold rawBlockField centerTransport
  rw [travel_at,travel_at,travel_translate]
  simp [Patch.center,add_comm]

theorem raw_face_rectangle (U : Config G f) (y : S.patch.Points) (q : Face (Per c)) :
    faceValue (rawBlockField G S U y) q=
      travel (expandAt (S.ratio.embed q.1) U) y.val (rectangleWalk S.patch q.2) := by
  rw [rawBlockField_translate,center_face_value,travel_at,travel_at,travel_translate]
  simp [add_comm]

def rectangleEnergy (U : Config G f) (q : Face (Per c)) : ℝ :=
  ∑ y, S.patch.weight y*G.chord (faceValue (rawBlockField G S U y) q)^2

theorem rectangleEnergy_nonneg (U : Config G f) (q : Face (Per c)) :
    0 ≤ rectangleEnergy G S U q :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (S.patch.weight_nonneg y) (sq_nonneg _))

theorem rectangleEnergy_le_four (U : Config G f) (q : Face (Per c)) :
    rectangleEnergy G S U q ≤ 4 := by
  have hp (y : S.patch.Points) : G.chord (faceValue (rawBlockField G S U y) q)^2 ≤ 4 := by
    have hn := G.chord_nonneg (faceValue (rawBlockField G S U y) q)
    have hh := G.chord_le_two (faceValue (rawBlockField G S U y) q)
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (hp y) (S.patch.weight_nonneg y))
  rwa [← Finset.sum_mul,S.patch.weight_sum,one_mul] at hs

theorem rectangleEnergy_continuous (q : Face (Per c)) :
    Continuous (fun U : Config G f => rectangleEnergy G S U q) := by
  unfold rectangleEnergy
  apply continuous_finsetSum
  intro y _
  unfold rawBlockField faceValue expandAt
  fun_prop

end UnifiedTheory.Clay.YangMills.ExternalConnectorLoopGeometry
