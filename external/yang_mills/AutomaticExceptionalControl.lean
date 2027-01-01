import ExceptionalConnectorSamples

/- Finite automatic flat references and exceptional-sample budgets.
There is no assumed reference or exceptional set: both are constructed
from actual connectors. No probability estimate on the resulting cost is
claimed. The finite minimum is combined with the previous refined cost. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalAutomaticExceptionalControl
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalSU2ConstantField ExternalFrameAlignment ExternalPlaquetteTagGauge
open ExternalCoarsePlaquetteGeometry ExternalConnectorLoopGeometry
open ExternalPredictionLoopBound ExternalDirectionalPredictionLoop ExternalAveragedPredictionLoop
open ExternalExceptionalConnectorSamples

section Minimum
variable {I X : Type*} [Fintype I] [Nonempty I]

def finiteMinimum (v : I → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

theorem finiteMinimum_le (v : I → ℝ) (i : I) : finiteMinimum v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

theorem le_finiteMinimum (v : I → ℝ) (b : ℝ) (h : ∀ i,b ≤ v i) : b ≤ finiteMinimum v :=
  Finset.le_inf' _ _ (fun i _ => h i)

theorem finiteMinimum_measurable [MeasurableSpace X] (v : I → X → ℝ)
    (h : ∀ i,Measurable (v i)) : Measurable (fun x => finiteMinimum (fun i => v i x)) := by
  have hc : Continuous (fun z : I → ℝ => finiteMinimum z) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)
  exact hc.measurable.comp (measurable_pi_lambda _ h)
end Minimum

variable {c f : Side}

def flatReference (q : Face (Per c)) (Q : Config SU2 c) : Config SU2 c := fun e =>
  (treeGauge SU2 q Q e.1)⁻¹*treeGauge SU2 q Q (e.1+step e.2)

theorem flatReference_gauge (q : Face (Per c)) (Q : Config SU2 c) :
    flatReference q Q=Lattice.gauge (fun x => (treeGauge SU2 q Q x)⁻¹) (1 : Config SU2 c) := by
  funext e
  simp [flatReference,Lattice.gauge]

theorem flatReference_face (q p : Face (Per c)) (Q : Config SU2 c) :
    faceValue (flatReference q Q) p=1 := by
  rw [flatReference_gauge,face_gauge]
  simp [face_product]

theorem flatReference_continuous (q : Face (Per c)) : Continuous (flatReference q) := by
  apply continuous_pi
  intro e
  exact (((continuous_apply e.1).comp (treeGauge_continuous SU2 q)).inv).mul
    ((continuous_apply (e.1+step e.2)).comp (treeGauge_continuous SU2 q))

theorem flatReference_matches (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0)
    (Q : Config SU2 c) (hQ : faceValue Q q=1) (e : Edge (Site c)) (he : e ∈ edges q) :
    flatReference q Q e=Q e := by
  obtain ⟨h0,h1,h2,h3⟩ := gauged_edges SU2 q h10 Q
  rw [hQ,inv_one] at h3
  have hg : Lattice.gauge (treeGauge SU2 q Q) Q e=1 := by
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h3
    · exact h2
  unfold Lattice.gauge at hg
  unfold flatReference
  calc
    _ = (treeGauge SU2 q Q e.1)⁻¹*
        (treeGauge SU2 q Q e.1*Q e*(treeGauge SU2 q Q (e.1+step e.2))⁻¹)*
        treeGauge SU2 q Q (e.1+step e.2) := by rw [hg]; group
    _ = Q e := by group

variable (S : StepData c f)
local instance : Nonempty S.patch.Points := ⟨S.patch.center⟩

def sampleReference (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) : Config SU2 c :=
  flatReference q (connectorField SU2 S U r y)

theorem sampleReference_face (U : Config SU2 f) (r : S.SitesChoice) (q p : Face (Per c))
    (y : S.patch.Points) : faceValue (sampleReference S U r q y) p=1 :=
  flatReference_face q p _

theorem sampleReference_measurable (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (q : Face (Per c)) (y : S.patch.Points) :
    Measurable (fun U : Config SU2 f => sampleReference S U r q y) := by
  have hm : Measurable (fun U : Config SU2 f => connectorField SU2 S U r y) := by
    apply measurable_pi_lambda
    intro e
    exact (measurable_pi_apply y).comp (S.connector_meas h r e)
  exact (flatReference_continuous q).measurable.comp hm

theorem sampleReference_matches (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (h10 : (1 : Per c) ≠ 0) (y : S.patch.Points) (V : Config SU2 c) (hV : faceValue V q=1)
    (hy : ∀ e ∈ edges q,S.connector U r e y=V e) (e : Edge (Site c)) (he : e ∈ edges q) :
    sampleReference S U r q y e=V e := by
  let Q := connectorField SU2 S U r y
  have hd (a : Edge (Site c)) (ha : a ∈ edges q) : Q a=V a := hy a ha
  have hQ : faceValue Q q=1 := by
    rw [face_product,hd _ (by simp [edges]),hd _ (by simp [edges]),
      hd _ (by simp [edges]),hd _ (by simp [edges]),← face_product,hV]
  exact (flatReference_matches q h10 Q hQ e he).trans (hd e he)

def exceptionalSet (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) : Finset S.patch.Points := by
  classical
  exact Finset.univ.filter (fun x => ε<distance SU2 (S.connector U r e x) (sampleReference S U r q y e))

theorem outside_exceptionalSet (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) (x : S.patch.Points)
    (hx : x ∉ exceptionalSet S U r q y ε e) :
    distance SU2 (S.connector U r e x) (sampleReference S U r q y e) ≤ ε := by
  simpa only [exceptionalSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] using hx

def exceptionalMass (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) : ℝ :=
  sampleMass S.patch (exceptionalSet S U r q y ε e)

theorem exceptionalMass_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) : 0 ≤ exceptionalMass S U r q y ε e :=
  sampleMass_nonneg _ _

theorem exceptionalMass_le_one (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) : exceptionalMass S U r q y ε e ≤ 1 :=
  sampleMass_le_one _ _

theorem exceptionalMass_sum (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) : exceptionalMass S U r q y ε e=
      ∑ x,if ε<distance SU2 (S.connector U r e x) (sampleReference S U r q y e)
        then S.patch.weight x else 0 := by
  classical
  exact Finset.sum_filter _ _

theorem exceptionalMass_measurable (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (q : Face (Per c)) (y : S.patch.Points) (ε : ℝ) (e : Edge (Site c)) :
    Measurable (fun U : Config SU2 f => exceptionalMass S U r q y ε e) := by
  classical
  simp only [exceptionalMass_sum]
  apply Finset.measurable_fun_sum
  intro x _
  have hd : Continuous (fun z : SU2.El × SU2.El => distance SU2 z.1 z.2) := by
    unfold distance
    fun_prop
  have hm := hd.measurable.comp
    (((measurable_pi_apply x).comp (S.connector_meas h r e)).prodMk
      ((measurable_pi_apply e).comp (sampleReference_measurable S h r q y)))
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const

theorem exceptionalMass_le_sparse (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (e : Edge (Site c)) (A : Finset S.patch.Points)
    (h : ∀ x,x ∉ A → S.connector U r e x=sampleReference S U r q y e) :
    exceptionalMass S U r q y 0 e ≤ sampleMass S.patch A := by
  classical
  have hs : exceptionalSet S U r q y 0 e ⊆ A := by
    intro x hx
    by_contra hn
    have hp : 0<distance SU2 (S.connector U r e x) (sampleReference S U r q y e) :=
      (Finset.mem_filter.mp hx).2
    simp [h x hn,distance] at hp
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => S.patch.weight_nonneg x)

def sampleControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) : ℝ :=
  16*faceSum q (fun e => (ε+2*exceptionalMass S U r q y ε e)^2)+
    (4/S.kernel.predictor_cut^2)*faceSum q (fun e => (ε^2/2+2*exceptionalMass S U r q y ε e)^2)

theorem sampleControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) : 0 ≤ sampleControl S U r q y ε := by
  unfold sampleControl
  exact add_nonneg (mul_nonneg (by norm_num) (faceSum_nonneg q _ (fun _ => sq_nonneg _)))
    (mul_nonneg (by positivity) (faceSum_nonneg q _ (fun _ => sq_nonneg _)))

theorem prediction_sampleControl (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (y : S.patch.Points) (ε : ℝ) (hε : 0 ≤ ε) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤ sampleControl S U t.1 q y ε := by
  exact prediction_exceptional_loop S U t q (sampleReference S U t.1 q y)
    (sampleReference_face S U t.1 q q y) (exceptionalSet S U t.1 q y ε) (fun _ => ε)
    (fun _ => hε) (fun e _ x hx => outside_exceptionalSet S U t.1 q y ε e x hx)

theorem sampleControl_measurable (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (q : Face (Per c)) (y : S.patch.Points) (ε : ℝ) :
    Measurable (fun U : Config SU2 f => sampleControl S U r q y ε) := by
  have h1 (e : Edge (Site c)) : Measurable (fun U : Config SU2 f => (ε+2*exceptionalMass S U r q y ε e)^2) :=
    ((exceptionalMass_measurable S h r q y ε e).const_mul 2 |>.const_add ε).pow_const 2
  have h2 (e : Edge (Site c)) : Measurable (fun U : Config SU2 f => (ε^2/2+2*exceptionalMass S U r q y ε e)^2) :=
    ((exceptionalMass_measurable S h r q y ε e).const_mul 2 |>.const_add (ε^2/2)).pow_const 2
  exact ((((h1 _).add (h1 _)).add (h1 _)).add (h1 _) |>.const_mul 16).add
    ((((h2 _).add (h2 _)).add (h2 _)).add (h2 _) |>.const_mul (4/S.kernel.predictor_cut^2))

theorem sampleControl_zero (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (y : S.patch.Points) : sampleControl S U r q y 0=
      (64+16/S.kernel.predictor_cut^2)*faceSum q (fun e => exceptionalMass S U r q y 0 e^2) := by
  simp only [sampleControl,faceSum]
  ring

theorem sampleControl_sparse_le (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (h10 : (1 : Per c) ≠ 0) (y : S.patch.Points) (V : Config SU2 c) (hV : faceValue V q=1)
    (hy : ∀ e ∈ edges q,S.connector U r e y=V e)
    (A : Edge (Site c) → Finset S.patch.Points)
    (hA : ∀ e ∈ edges q,∀ x,x ∉ A e → S.connector U r e x=V e) :
    sampleControl S U r q y 0 ≤
      (64+16/S.kernel.predictor_cut^2)*faceSum q (fun e => sampleMass S.patch (A e)^2) := by
  rw [sampleControl_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply faceSum_mono
  intro e he
  apply (sq_le_sq₀ (exceptionalMass_nonneg S U r q y 0 e) (sampleMass_nonneg S.patch (A e))).mpr
  apply exceptionalMass_le_sparse S U r q y e (A e)
  intro x hx
  exact (hA e he x hx).trans (sampleReference_matches S U r q h10 y V hV hy e he).symm

def automaticControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) : ℝ :=
  finiteMinimum (fun y => sampleControl S U r q y ε)

theorem automaticControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    0 ≤ automaticControl S U r q ε :=
  le_finiteMinimum _ 0 (fun y => sampleControl_nonneg S U r q y ε)

theorem automaticControl_le_sample (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (ε : ℝ) (y : S.patch.Points) : automaticControl S U r q ε ≤ sampleControl S U r q y ε :=
  finiteMinimum_le _ y

theorem prediction_automaticControl (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (ε : ℝ) (hε : 0 ≤ ε) : SU2.chord (faceValue (S.prediction U t) q)^2 ≤ automaticControl S U t.1 q ε :=
  le_finiteMinimum _ _ (fun y => prediction_sampleControl S U t q y ε hε)

theorem automaticControl_measurable (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    Measurable (fun U : Config SU2 f => automaticControl S U r q ε) :=
  finiteMinimum_measurable _ (fun y => sampleControl_measurable S h r q y ε)

theorem automaticControl_sparse_le (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (h10 : (1 : Per c) ≠ 0) (y : S.patch.Points) (V : Config SU2 c) (hV : faceValue V q=1)
    (hy : ∀ e ∈ edges q,S.connector U r e y=V e)
    (A : Edge (Site c) → Finset S.patch.Points)
    (hA : ∀ e ∈ edges q,∀ x,x ∉ A e → S.connector U r e x=V e) :
    automaticControl S U r q 0 ≤
      (64+16/S.kernel.predictor_cut^2)*faceSum q (fun e => sampleMass S.patch (A e)^2) :=
  (automaticControl_le_sample S U r q 0 y).trans (sampleControl_sparse_le S U r q h10 y V hV hy A hA)

def combinedControl (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) : ℝ :=
  min (refinedControl S U r q) (automaticControl S U r q ε)

theorem combinedControl_nonneg (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    0 ≤ combinedControl S U r q ε :=
  le_min (refinedControl_nonneg S U r q) (automaticControl_nonneg S U r q ε)

theorem combinedControl_le_refined (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    combinedControl S U r q ε ≤ refinedControl S U r q := min_le_left _ _

theorem combinedControl_le_sample (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (ε : ℝ) (y : S.patch.Points) : combinedControl S U r q ε ≤ sampleControl S U r q y ε :=
  (min_le_right _ _).trans (automaticControl_le_sample S U r q ε y)

theorem combinedControl_sparse_le (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c))
    (h10 : (1 : Per c) ≠ 0) (y : S.patch.Points) (V : Config SU2 c) (hV : faceValue V q=1)
    (hy : ∀ e ∈ edges q,S.connector U r e y=V e)
    (A : Edge (Site c) → Finset S.patch.Points)
    (hA : ∀ e ∈ edges q,∀ x,x ∉ A e → S.connector U r e x=V e) :
    combinedControl S U r q 0 ≤
      (64+16/S.kernel.predictor_cut^2)*faceSum q (fun e => sampleMass S.patch (A e)^2) :=
  (combinedControl_le_sample S U r q 0 y).trans (sampleControl_sparse_le S U r q h10 y V hV hy A hA)

theorem combinedControl_le_constant (U : Config SU2 f) (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    combinedControl S U r q ε ≤ 8+16*squaredFactor S.kernel :=
  (combinedControl_le_refined S U r q ε).trans (refinedControl_le_constant S U r q)

theorem prediction_combinedControl (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (ε : ℝ) (hε : 0 ≤ ε) : SU2.chord (faceValue (S.prediction U t) q)^2 ≤ combinedControl S U t.1 q ε :=
  le_min (prediction_refined_control S U t q) (prediction_automaticControl S U t q ε hε)

theorem combinedControl_measurable (h : S.patch.Branches S.kernel SU2)
    (r : S.SitesChoice) (q : Face (Per c)) (ε : ℝ) :
    Measurable (fun U : Config SU2 f => combinedControl S U r q ε) :=
  (refinedControl_measurable S h r q).min (automaticControl_measurable S h r q ε)

theorem pair_combinedControl (U W : Config SU2 f) (t s : S.Choices) (q : Face (Per c))
    (ε : ℝ) (hε : 0 ≤ ε) : distance SU2 (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2 ≤
      2*combinedControl S U t.1 q ε+2*combinedControl S W s.1 q ε := by
  have hh := distance_sq_triangle SU2 (faceValue (S.prediction U t) q) 1 (faceValue (S.prediction W s) q)
  simp only [distance,inv_one,mul_one,one_mul,SU2.chord_inv] at hh
  have hU := prediction_combinedControl S U t q ε hε
  have hW := prediction_combinedControl S W s q ε hε
  exact hh.trans (by linarith)

end UnifiedTheory.Clay.YangMills.ExternalAutomaticExceptionalControl
