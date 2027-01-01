import TagGaugeVariance

/- On a nondegenerate coarse plaquette, an explicit measurable gauge fixes
three links to one. The exact comparison cost then depends only on the
predicted loop holonomy. No estimate of that physical fluctuation is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPlaquetteTagGauge
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalFrameAlignment ExternalPredictorAlignment ExternalCoarsePlaquetteGeometry
open ExternalQuadraticNoiseComparison ExternalTagGaugeKernel ExternalTagGaugeComparison
open ExternalTagGaugeVariance ExternalCoupledTagComparison ExternalCommonTagCoupling
open ExternalBoundedLocalCovariance ExternalKernelVarianceContraction ExternalPushedLaw
open ExternalNormalizedGaugeContraction

variable (G : Gauge) {c : Side}

def edges (q : Face (Per c)) : Finset (Edge (Site c)) := by
  classical
  exact {(q.1,q.2.val.1),(q.1+step q.2.val.1,q.2.val.2),
    (q.1+step q.2.val.2,q.2.val.1),(q.1,q.2.val.2)}

def treeGauge (q : Face (Per c)) (Q : Config G c) (x : Site c) : G.El := by
  classical
  exact if x=q.1+step q.2.val.1 then Q (q.1,q.2.val.1)
  else if x=q.1+step q.2.val.1+step q.2.val.2 then
    Q (q.1,q.2.val.1)*Q (q.1+step q.2.val.1,q.2.val.2)
  else if x=q.1+step q.2.val.2 then Q (q.1,q.2.val.2) else 1

omit G in
theorem square_sites_distinct (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) :
    q.1 ≠ q.1+step q.2.val.1 ∧ q.1 ≠ q.1+step q.2.val.2 ∧
    q.1 ≠ q.1+step q.2.val.1+step q.2.val.2 ∧
    q.1+step q.2.val.1 ≠ q.1+step q.2.val.2 ∧
    q.1+step q.2.val.1 ≠ q.1+step q.2.val.1+step q.2.val.2 ∧
    q.1+step q.2.val.2 ≠ q.1+step q.2.val.1+step q.2.val.2 := by
  have hij : q.2.val.1 ≠ q.2.val.2 := ne_of_lt q.2.property
  have hv {a : Per c} (hh : a=a+1) : False := h10 (by
    have he : a+0=a+1 := by simpa only [add_zero] using hh
    exact (add_left_cancel he).symm)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h; apply hv (a := q.1 q.2.val.1); simpa using congrFun h q.2.val.1
  · intro h; apply hv (a := q.1 q.2.val.2); simpa using congrFun h q.2.val.2
  · intro h; apply hv (a := q.1 q.2.val.1); simpa [hij] using congrFun h q.2.val.1
  · intro h; apply hv (a := q.1 q.2.val.2); simpa [Ne.symm hij] using congrFun h q.2.val.2
  · intro h; apply hv (a := q.1 q.2.val.2); simpa [Ne.symm hij] using congrFun h q.2.val.2
  · intro h; apply hv (a := q.1 q.2.val.1); simpa [hij] using congrFun h q.2.val.1

theorem treeGauge_values (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (Q : Config G c) :
    treeGauge G q Q q.1=1 ∧
    treeGauge G q Q (q.1+step q.2.val.1)=Q (q.1,q.2.val.1) ∧
    treeGauge G q Q (q.1+step q.2.val.2)=Q (q.1,q.2.val.2) ∧
    treeGauge G q Q (q.1+step q.2.val.1+step q.2.val.2)=
      Q (q.1,q.2.val.1)*Q (q.1+step q.2.val.1,q.2.val.2) := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := square_sites_distinct q h10
  simp [treeGauge,h01,h02,h03,h23,Ne.symm h12,Ne.symm h13]

theorem treeGauge_continuous (q : Face (Per c)) : Continuous (treeGauge G q) := by
  apply continuous_pi
  intro x
  unfold treeGauge
  split_ifs <;> fun_prop

theorem gauged_edges (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (Q : Config G c) :
    gauge (treeGauge G q Q) Q (q.1,q.2.val.1)=1 ∧
    gauge (treeGauge G q Q) Q (q.1+step q.2.val.1,q.2.val.2)=1 ∧
    gauge (treeGauge G q Q) Q (q.1,q.2.val.2)=1 ∧
    gauge (treeGauge G q Q) Q (q.1+step q.2.val.2,q.2.val.1)=(faceValue Q q)⁻¹ := by
  obtain ⟨h0,h1,h2,h3⟩ := treeGauge_values G q h10 Q
  have hs : q.1+step q.2.val.2+step q.2.val.1=q.1+step q.2.val.1+step q.2.val.2 := by abel
  simp only [Lattice.gauge,hs,h0,h1,h2,h3,face_product]
  group
  trivial

theorem tree_shiftEnergy (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (Q R : Config G c) :
    shiftEnergy G (fun i : edges q => gauge (treeGauge G q Q) Q i)
      (fun i : edges q => gauge (treeGauge G q R) R i)=
        distance G (faceValue Q q) (faceValue R q)^2 := by
  obtain ⟨hQa,hQb,hQd,hQc⟩ := gauged_edges G q h10 Q
  obtain ⟨hRa,hRb,hRd,hRc⟩ := gauged_edges G q h10 R
  unfold shiftEnergy
  rw [Finset.sum_coe_sort (edges q) (fun e =>
    distance G (gauge (treeGauge G q Q) Q e) (gauge (treeGauge G q R) R e)^2)]
  rw [Finset.sum_eq_single (q.1+step q.2.val.2,q.2.val.1)]
  · rw [hQc,hRc,distance_inverse]
  · intro e he hne
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with ha | hb | hc | hd
    · subst e; simp [hQa,hRa,distance]
    · subst e; simp [hQb,hRb,distance]
    · exact False.elim (hne hc)
    · subst e; simp [hQd,hRd,distance]
  · intro he
    exact False.elim (he (by simp [edges]))

variable {f : Side} (S : StepData c f)

def predictionGauge (q : Face (Per c)) (U : Config G f) (t : S.Choices) : Site c → G.El :=
  treeGauge G q (S.prediction U t)

theorem predictionGauge_measurable (h : S.patch.Branches S.kernel G) (q : Face (Per c))
    (t : S.Choices) : Measurable (fun U => predictionGauge G S q U t) :=
  (treeGauge_continuous G q).measurable.comp (S.prediction_meas h t)

def loopExpCost (q : Face (Per c)) (β : ℝ) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) : ℝ :=
  (∑ t, ∑ s, p t s*Real.exp ((β*S.kernel.penalty)*
    distance G (faceValue (S.prediction U t) q) (faceValue (S.prediction W s) q)^2))-1

theorem tagExpCost_loop (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0)
    (β : ℝ) (U W : Config G f) (p : S.Choices → S.Choices → ℝ) :
    tagExpCost G S (edges q) β (predictionGauge G S q) U W p=loopExpCost G S q β U W p := by
  unfold tagExpCost loopExpCost tagPrediction predictionGauge
  simp_rw [tree_shiftEnergy G q h10]

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]

theorem local_variance_loop (q : Face (Per c)) (h10 : (1 : Per c) ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (edges q → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : edges q => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, loopExpCost G S q β U W (sharedCoupling S U W) ∂μ ∂μ)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hh := local_variance_tag_coupled G S μ (edges q) β hβ h F hF hInv
    (predictionGauge G S q) (predictionGauge_measurable G S h q)
    (fun z => sharedCoupling S z.1 z.2) (fun z => shared_couples S h z.1 z.2) (shared_measurable S h)
  simpa only [tagExpCost_loop G S q h10] using hh

end UnifiedTheory.Clay.YangMills.ExternalPlaquetteTagGauge
