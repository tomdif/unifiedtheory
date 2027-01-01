import TransportGaugeAlignment

/- Canonical path frames are continuous, hence measurable. Their residuals
are cover-closed loops only under the explicit compatible-lift hypothesis;
no unwinding of a torus cycle is silently assumed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPathFrameCurvature
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalFrameAlignment ExternalPredictorAlignment ExternalFrameTransportControl
open ExternalRoutePlaquetteControl ExternalWilsonPlaquetteMoments ExternalWilsonConnectorMoments
open ExternalTransportGaugeAlignment ExternalPushedPlaquetteMoments

variable (G : Gauge) {c f : Side} (S : StepData c f)

def pathFrame (b : Site f) (l : Lattice.Order) (U : Config G f) (x : Site f) : G.El :=
  travel (expandAt b U) 0 (route 0 (lift (x-b)) l)

theorem pathFrame_continuous (b : Site f) (l : Lattice.Order) : Continuous (pathFrame G b l) := by
  unfold pathFrame expandAt
  fun_prop

theorem pathFrame_gauge (b : Site f) (l : Lattice.Order) (k : Site f → G.El)
    (U : Config G f) (x : Site f) :
    pathFrame G b l (Lattice.gauge k U) x=k b*pathFrame G b l U x*(k x)⁻¹ := by
  unfold pathFrame
  rw [expandAt_gauge, travel_gauge, route_end]
  simp only [map_zero, zero_add, wrap_lift, sub_add_cancel]

theorem centerTransport_gauge (k : Site f → G.El) (U : Config G f) (e : Edge (Site c)) :
    centerTransport G S (Lattice.gauge k U) e=
      k (S.ratio.embed e.1)*centerTransport G S U e*(k (S.ratio.embed (e.1+step e.2)))⁻¹ := by
  unfold centerTransport
  rw [expandAt_gauge, travel_gauge, blockWalk_stop]
  change k (wrap f 0+S.ratio.embed e.1)*_*(k (wrap f (0+blockDisplacement S.patch e.2)+S.ratio.embed e.1))⁻¹=_
  rw [zero_add, map_zero, zero_add, add_comm (wrap f _), ← embed_blockDisplacement S]

theorem path_residual_gauge (b : Site f) (l : Lattice.Order) (k : Site f → G.El)
    (U : Config G f) (e : Edge (Site c)) :
    loopResidual G S (pathFrame G b l) (Lattice.gauge k U) e=
      k b*loopResidual G S (pathFrame G b l) U e*(k b)⁻¹ := by
  unfold loopResidual
  rw [pathFrame_gauge, pathFrame_gauge, centerTransport_gauge]
  group

/-- The lifted target must be exactly one block displacement from the
lifted source, not merely equal after wrapping onto the torus. -/
def CompatibleLift (A : Finset (Edge (Site c))) (b : Site f) : Prop :=
  ∀ e ∈ A, lift (S.ratio.embed (e.1+step e.2)-b)=
    lift (S.ratio.embed e.1-b)+blockDisplacement S.patch e.2

theorem blockDisplacement_range (i j : Axis) :
    0 ≤ blockDisplacement S.patch i j ∧ blockDisplacement S.patch i j ≤ (S.patch.L.val : ℤ) := by
  by_cases hj : j=i <;> simp [blockDisplacement, Pi.smul_apply, step_apply, hj]

theorem compatibleLift_of_box (A : Finset (Edge (Site c))) (b : Site f) (r : ℕ)
    (hperiod : 2*(r+S.patch.L.val) < f.val)
    (hs : ∀ e ∈ A, ∀ i, (lift (S.ratio.embed e.1-b) i).natAbs ≤ r) : CompatibleLift S A b := by
  intro e he
  apply lift_eq_iff.mpr
  constructor
  · rw [map_add,wrap_lift,embed_blockDisplacement S]
    abel
  intro i
  have hx := hs e he i
  have hd := blockDisplacement_range S e.2 i
  change -(f.val : ℤ) < 2*(lift (S.ratio.embed e.1-b) i+blockDisplacement S.patch e.2 i) ∧
    2*(lift (S.ratio.embed e.1-b) i+blockDisplacement S.patch e.2 i) ≤ (f.val : ℤ)
  omega

theorem compatible_target_bound (A : Finset (Edge (Site c))) (b : Site f) (r : ℕ)
    (hA : CompatibleLift S A b)
    (hs : ∀ e ∈ A, ∀ i, (lift (S.ratio.embed e.1-b) i).natAbs ≤ r) :
    ∀ e ∈ A, ∀ i, (lift (S.ratio.embed (e.1+step e.2)-b) i).natAbs ≤ r+S.patch.L.val := by
  intro e he i
  rw [hA e he]
  have hx := hs e he i
  have hd := blockDisplacement_range S e.2 i
  change (lift (S.ratio.embed e.1-b) i+blockDisplacement S.patch e.2 i).natAbs ≤ r+S.patch.L.val
  omega

def pathLoop (b : Site f) (l : Lattice.Order) (e : Edge (Site c)) : Walk :=
  route 0 (lift (S.ratio.embed e.1-b)) l ++ blockWalk S.patch e.2 ++
    reverse (route 0 (lift (S.ratio.embed (e.1+step e.2)-b)) l)

theorem pathLoop_closed (b : Site f) (l : Lattice.Order) (e : Edge (Site c))
    (he : lift (S.ratio.embed (e.1+step e.2)-b)=
      lift (S.ratio.embed e.1-b)+blockDisplacement S.patch e.2) :
    stop (0 : Cover) (pathLoop S b l e)=0 := by
  unfold pathLoop
  rw [stop_append, stop_append, route_end, blockWalk_stop, ← he]
  have hr := reverse_stop (route 0 (lift (S.ratio.embed (e.1+step e.2)-b)) l) (0 : Cover)
  rwa [route_end] at hr

theorem pathLoop_value (b : Site f) (l : Lattice.Order) (U : Config G f) (e : Edge (Site c))
    (he : lift (S.ratio.embed (e.1+step e.2)-b)=
      lift (S.ratio.embed e.1-b)+blockDisplacement S.patch e.2) :
    travel (expandAt b U) 0 (pathLoop S b l e)=loopResidual G S (pathFrame G b l) U e := by
  have hr := travel_reverse (route 0 (lift (S.ratio.embed (e.1+step e.2)-b)) l) (expandAt b U) (0 : Cover)
  rw [route_end] at hr
  have hm : travel (expandAt b U) (lift (S.ratio.embed e.1-b)) (blockWalk S.patch e.2)=
      centerTransport G S U e := by
    rw [travel_at]
    unfold centerTransport
    rw [travel_at]
    simp only [wrap_lift, sub_add_cancel, Patch.center, map_zero, zero_add]
  unfold pathLoop loopResidual pathFrame
  rw [travel_append, travel_append, stop_append, route_end, blockWalk_stop, ← he, hr, hm]

theorem pathLoop_length (b : Site f) (l : Lattice.Order) (e : Edge (Site c)) (r : ℕ)
    (hs : ∀ i, (lift (S.ratio.embed e.1-b) i).natAbs ≤ r)
    (ht : ∀ i, (lift (S.ratio.embed (e.1+step e.2)-b) i).natAbs ≤ r) :
    (pathLoop S b l e).length ≤ 8*r+S.patch.L.val := by
  have h1 := axisRoute_length_le 0 (lift (S.ratio.embed e.1-b)) (allAxes l) r (by simpa using hs)
  have h2 := axisRoute_length_le 0 (lift (S.ratio.embed (e.1+step e.2)-b)) (allAxes l) r (by simpa using ht)
  have hlen : (allAxes l).length=4 := by simp only [allAxes, List.length_map, List.length_finRange]
  rw [hlen] at h1 h2
  simp only [pathLoop, reverse, List.length_append, List.length_map, List.length_reverse, blockWalk, List.length_replicate]
  change (axisRoute _ _ _).length+S.patch.L.val+(axisRoute _ _ _).length ≤ _
  omega

theorem axialEnergy_gauge (k : Site f → G.El) (U : Config G f) (l : Lattice.Order)
    (e : Edge (Site c)) : axialEnergy G S (Lattice.gauge k U) l e=axialEnergy G S U l e := by
  unfold axialEnergy
  simp_rw [axialConnector_loop, expandAt_gauge, travel_gauge, connectorLoop_closed, G.chord_conj]

theorem predictionCost_gauge (k : Site f → G.El) (U : Config G f) (l : Lattice.Order)
    (e : Edge (Site c)) : predictionCost G S (Lattice.gauge k U) l e=predictionCost G S U l e := by
  unfold predictionCost
  simp_rw [expandAt_gauge, routeEnergy_gauge, axialEnergy_gauge]

theorem path_alignment_gauge (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order)
    (k : Site f → G.El) (U : Config G f) :
    alignmentEnergy G S A l (pathFrame G b l) (Lattice.gauge k U)=
      alignmentEnergy G S A l (pathFrame G b l) U := by
  unfold alignmentEnergy
  simp_rw [predictionCost_gauge, path_residual_gauge, G.chord_conj]

/-- The plaquette filling is chosen before the gauge configuration. -/
theorem path_residual_fill (b : Site f) (l : Lattice.Order) (e : Edge (Site c))
    (he : lift (S.ratio.embed (e.1+step e.2)-b)=
      lift (S.ratio.embed e.1-b)+blockDisplacement S.patch e.2) :
    ∃ F : List (Face ℤ), F.length ≤ (pathLoop S b l e).length^2 ∧ ∀ U : Config G f,
      (G.chord (loopResidual G S (pathFrame G b l) U e))^2 ≤
        ((pathLoop S b l e).length : ℝ)^2*squaredFaceCost G (expandAt b U) F := by
  obtain ⟨F,hF,hbound⟩ := closed_squared_fill G 0 (pathLoop S b l e) (pathLoop_closed S b l e he)
  refine ⟨F,hF,fun U => ?_⟩
  simpa only [pathLoop_value G S b l U e he] using hbound (expandAt b U)

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩

theorem path_residual_moment (b : Site f) (l : Lattice.Order) (e : Edge (Site c))
    (he : lift (S.ratio.embed (e.1+step e.2)-b)=
      lift (S.ratio.embed e.1-b)+blockDisplacement S.patch e.2)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, (G.chord (loopResidual G S (pathFrame G b l) U e))^2 ∂μ) ≤
      ((pathLoop S b l e).length : ℝ)^4*M := by
  have hh := closed_loop_moment G f μ b 0 (pathLoop S b l e) (pathLoop_closed S b l e he) M hM0 hM
  simpa only [pathLoop_value G S b l _ e he] using hh

def pathGeometry (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order) : ℝ :=
  4*∑ e ∈ A, (predictionGeometry S.patch l+((pathLoop S b l e).length : ℝ)^4)

theorem path_alignment_moment (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order)
    (hA : CompatibleLift S A b) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, alignmentEnergy G S A l (pathFrame G b l) U ∂μ) ≤ pathGeometry S A b l*M := by
  have hp (e : Edge (Site c)) := measure_continuous_integrable G f μ _ (predictionCost_continuous G S l e)
  have hr (e : Edge (Site c)) : Integrable (fun U =>
      (G.chord (loopResidual G S (pathFrame G b l) U e))^2) μ :=
    measure_continuous_integrable G f μ _
      ((G.continuous_chord.comp (loopResidual_continuous G S _ (pathFrame_continuous G b l) e)).pow 2)
  have hi (e : Edge (Site c)) : Integrable (fun U => predictionCost G S U l e+
      (G.chord (loopResidual G S (pathFrame G b l) U e))^2) μ := (hp e).add (hr e)
  unfold alignmentEnergy
  rw [integral_const_mul,integral_finsetSum _ (fun e _ => hi e)]
  unfold pathGeometry
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  rw [integral_add (hp e) (hr e)]
  have h1 := prediction_cost_moment G S μ l e M hM0 hM
  have h2 := path_residual_moment G S μ b l e (hA e he) M hM0 hM
  nlinarith

theorem pathGeometry_bound (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order) (r : ℕ)
    (hs : ∀ e ∈ A, ∀ i, (lift (S.ratio.embed e.1-b) i).natAbs ≤ r)
    (ht : ∀ e ∈ A, ∀ i, (lift (S.ratio.embed (e.1+step e.2)-b) i).natAbs ≤ r) :
    pathGeometry S A b l ≤ 4*(A.card : ℝ)*
      (predictionGeometry S.patch l+((8*r+S.patch.L.val : ℕ) : ℝ)^4) := by
  have he (e : Edge (Site c)) (he : e ∈ A) :
      ((pathLoop S b l e).length : ℝ)^4 ≤ ((8*r+S.patch.L.val : ℕ) : ℝ)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast pathLoop_length S b l e r (hs e he) (ht e he)
  have hh := Finset.sum_le_sum (s := A) (fun e heA => add_le_add (le_refl (predictionGeometry S.patch l)) (he e heA))
  have hm := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
  simpa only [pathGeometry, Finset.sum_const, nsmul_eq_mul, mul_assoc] using hm

theorem pathGeometry_of_box (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order) (r : ℕ)
    (hperiod : 2*(r+S.patch.L.val) < f.val)
    (hs : ∀ e ∈ A, ∀ i, (lift (S.ratio.embed e.1-b) i).natAbs ≤ r) :
    pathGeometry S A b l ≤ 4*(A.card : ℝ)*
      (predictionGeometry S.patch l+((8*(r+S.patch.L.val)+S.patch.L.val : ℕ) : ℝ)^4) :=
  pathGeometry_bound S A b l (r+S.patch.L.val)
    (fun e he i => (hs e he i).trans (Nat.le_add_right r S.patch.L.val))
    (compatible_target_bound S A b r (compatibleLift_of_box S A b r hperiod hs) hs)

omit μ [IsProbabilityMeasure μ] in
theorem path_alignment_wilson_moment (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order)
    (hA : CompatibleLift S A b) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) :
    (∫ U, alignmentEnergy G S A l (pathFrame G b l) U ∂law G f β) ≤
      pathGeometry S A b l*plaquetteEnvelope G β r :=
  path_alignment_moment G S (law G f β) A b l hA (plaquetteEnvelope G β r)
    (plaquetteEnvelope_nonneg G β r hβ hr) (plaquette_moment_bound G f β r hβ hr)

open ExternalNormalizedGaugeContraction ExternalBoundedLocalCovariance
open ExternalKernelVarianceContraction ExternalPushedLaw

theorem path_variance_moment (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order)
    (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i))) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      (1-((alignmentMoment G S μ A l β (pathFrame G b l))^2)⁻¹)*
        variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) := by
  have hh := local_variance_alignment_moment G S μ A l β hβ h _ (pathFrame_continuous G b l) F hF hInv
  rwa [contractionRatio_square (alignmentMoment_ge_one G S μ A l β hβ _ (pathFrame_continuous G b l))] at hh

end UnifiedTheory.Clay.YangMills.ExternalPathFrameCurvature
