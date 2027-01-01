import PushedLaw
import CoarsePlaquetteGeometry

/- Geometric moment bounds for arbitrary input probabilities, followed by
the actual kernel. No Wilson-form closure of the evolving law is assumed.
The displayed constants amplify errors; this is not covariance contraction. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPushedPlaquetteMoments
open YM YM.Lattice YM.Wilson YM.RG YM.RG.Patch MeasureTheory Set Filter
open ExternalFrameAlignment ExternalPredictorAlignment ExternalFrameTransportControl
open ExternalRoutePlaquetteControl ExternalWilsonConnectorMoments ExternalWilsonKernelNoise ExternalPushedLaw
open ExternalCoarsePlaquetteGeometry

variable (G : Gauge)

section Measures
variable (n : Side) (μ : Measure (Config G n)) [IsProbabilityMeasure μ]

local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts μ := ⟨fun {_} _ => measure_lt_top _ _⟩

theorem measure_continuous_integrable (F : Config G n → ℝ) (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem faceCost_integrable (b : Site n) (F : List (Face ℤ)) :
    Integrable (fun U : Config G n => squaredFaceCost G (expandAt b U) F) μ :=
  measure_continuous_integrable G n μ _
    ((squaredFaceCost_continuous G F).comp (by unfold expandAt; fun_prop))

theorem faceCost_moment (b : Site n) (F : List (Face ℤ)) (M : ℝ)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, squaredFaceCost G (expandAt b U) F ∂μ) ≤ (F.length : ℝ)*M := by
  induction F with
  | nil => simp [squaredFaceCost]
  | cons p F ih =>
    have hi : Integrable (fun U : Config G n => G.chord (faceValue (expandAt b U) p)^2) μ :=
      measure_continuous_integrable G n μ _ (by unfold faceValue expandAt; fun_prop)
    have hp : (∫ U : Config G n, G.chord (faceValue (expandAt b U) p)^2 ∂μ) ≤ M := by
      simpa only [faceValue, travel_at] using hM (wrap n p.1+b,p.2)
    change (∫ U : Config G n, G.chord (faceValue (expandAt b U) p)^2 +
      squaredFaceCost G (expandAt b U) F ∂μ) ≤ ((F.length+1 : ℕ) : ℝ)*M
    rw [integral_add hi (faceCost_integrable G n μ b F)]
    push_cast
    linarith

theorem closed_loop_moment (b : Site n) (x : Cover) (w : Walk) (hc : stop x w = x)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, G.chord (travel (expandAt b U) x w)^2 ∂μ) ≤ (w.length : ℝ)^4*M := by
  obtain ⟨F,hF,hbound⟩ := closed_squared_fill G x w hc
  have hi : Integrable (fun U : Config G n => G.chord (travel (expandAt b U) x w)^2) μ :=
    measure_continuous_integrable G n μ _ (by unfold expandAt; fun_prop)
  have hh := integral_mono hi ((faceCost_integrable G n μ b F).const_mul ((w.length : ℝ)^2))
    (fun U => hbound (expandAt b U))
  rw [integral_const_mul] at hh
  have hm := faceCost_moment G n μ b F M hM
  have hn : (F.length : ℝ) ≤ (w.length : ℝ)^2 := by exact_mod_cast hF
  calc
    _ ≤ (w.length : ℝ)^2*(∫ U, squaredFaceCost G (expandAt b U) F ∂μ) := hh
    _ ≤ (w.length : ℝ)^2*((F.length : ℝ)*M) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ ≤ (w.length : ℝ)^2*((w.length : ℝ)^2*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hM0) (sq_nonneg _)
    _ = _ := by ring

theorem route_energy_moment (P : Patch) (b : Site n) (l : Lattice.Order) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, routeEnergy G P (expandAt b U) l ∂μ) ≤ routeGeometry P l*M := by
  let f := fun (x y : P.Points) (k : Lattice.Order) (U : Config G n) =>
    G.chord (P.via (P.axial (expandAt b U) (P.center,l)) (expandAt b U) x y k)^2
  have hi (x y : P.Points) (k : Lattice.Order) : Integrable (f x y k) μ :=
    measure_continuous_integrable G n μ _ (by unfold f via axial expandAt; fun_prop)
  have he : (∫ U, routeEnergy G P (expandAt b U) l ∂μ) =
      ∑ x : P.Points, ∑ y : P.Points, ∑ k : Lattice.Order, ∫ U, f x y k U ∂μ := by
    change (∫ U, ∑ x, ∑ y, ∑ k, f x y k U ∂μ) = _
    rw [integral_finsetSum _]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum _]
      · apply Finset.sum_congr rfl
        intro y _
        exact integral_finsetSum _ (fun k _ => hi x y k)
      · intro y _
        exact integrable_finsetSum _ (fun k _ => hi x y k)
    · intro x _
      exact integrable_finsetSum _ (fun y _ => integrable_finsetSum _ (fun k _ => hi x y k))
  rw [he, routeGeometry, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have hh := closed_loop_moment G n μ b P.center.val (routeLoop P l k x y)
    (routeLoop_closed P l k x y) M hM0 hM
  simpa only [routeLoop_value, f] using hh
end Measures

variable {c f : Side} (S : StepData c f) (μ : Measure (Config G f)) [IsProbabilityMeasure μ]

local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts μ := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem axial_energy_moment (l : Lattice.Order) (e : Edge (Site c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, axialEnergy G S U l e ∂μ) ≤ connectorGeometry S.patch*M := by
  have hi (x : S.patch.Points) : Integrable (fun U : Config G f =>
      distance G (axialConnector G S U l e x) (centerTransport G S U e)^2) μ :=
    measure_continuous_integrable G f μ _ (by unfold distance axialConnector centerTransport axial expandAt; fun_prop)
  unfold axialEnergy
  rw [integral_finsetSum _ (fun x _ => hi x)]
  have hp (x : S.patch.Points) :
      (∫ U, distance G (axialConnector G S U l e x) (centerTransport G S U e)^2 ∂μ) ≤
        (18*(S.patch.radius : ℝ))^4*M := by
    simp_rw [axialConnector_loop]
    have hh := closed_loop_moment G f μ (S.ratio.embed e.1) S.patch.center.val
      (connectorLoop S.patch l e.2 x) (connectorLoop_closed S.patch l e.2 x) M hM0 hM
    have hl4 : ((connectorLoop S.patch l e.2 x).length : ℝ)^4 ≤ (18*(S.patch.radius : ℝ))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast connectorLoop_length S.patch l e.2 x
    exact hh.trans (mul_le_mul_of_nonneg_right hl4 hM0)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, connectorGeometry, mul_assoc] using hh

theorem prediction_cost_moment (l : Lattice.Order) (e : Edge (Site c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, predictionCost G S U l e ∂μ) ≤ predictionGeometry S.patch l*M := by
  have hi (b : Site f) : Integrable (fun U : Config G f => routeEnergy G S.patch (expandAt b U) l) μ :=
    measure_continuous_integrable G f μ _ ((routeEnergy_continuous G S.patch l).comp (by unfold expandAt; fun_prop))
  have ha := measure_continuous_integrable G f μ _ (axialEnergy_continuous G S l e)
  have hiR : Integrable (fun U : Config G f =>
      routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
      routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) μ :=
    (hi (S.ratio.embed e.1)).add (hi (S.ratio.embed (e.1+step e.2)))
  unfold predictionCost
  rw [integral_add (hiR.const_mul 1600) (ha.const_mul 8), integral_const_mul, integral_const_mul,
    integral_add (hi (S.ratio.embed e.1)) (hi (S.ratio.embed (e.1+step e.2)))]
  have h1 := route_energy_moment G f μ S.patch (S.ratio.embed e.1) l M hM0 hM
  have h2 := route_energy_moment G f μ S.patch (S.ratio.embed (e.1+step e.2)) l M hM0 hM
  have h3 := axial_energy_moment G S μ l e M hM0 hM
  unfold predictionGeometry
  nlinarith

theorem output_error_integrable (h : S.patch.Branches S.kernel G) (β : ℝ) (e : Edge (Site c)) :
    Integrable (fun U => outputError G S β U e) μ := by
  apply Integrable.of_bound (outputError_stronglyMeasurable G S h β e).aestronglyMeasurable 4
  exact Eventually.of_forall (fun U => by
    rw [Real.norm_of_nonneg (outputError_nonneg G S β U e)]
    exact outputError_le_four G S h β U e)

theorem output_error_moment (h : S.patch.Branches S.kernel G) (β : ℝ) (l : Lattice.Order)
    (e : Edge (Site c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    (∫ U, outputError G S β U e ∂μ) ≤ 2*penaltyMoment G S β+2*predictionGeometry S.patch l*M := by
  have hi := measure_continuous_integrable G f μ _ (predictionCost_continuous G S l e)
  have hh := integral_mono (output_error_integrable G S μ h β e)
    ((integrable_const (2*penaltyMoment G S β)).add (hi.const_mul 2))
    (fun U => outputError_bound G S h β U l e)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (2*penaltyMoment G S β)) (hi.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hh
  have hp := prediction_cost_moment G S μ l e M hM0 hM
  nlinarith

theorem reference_face_moment (p : Face (Per c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ q : Face (Per f), (∫ U, G.chord (faceValue U q)^2 ∂μ) ≤ M) :
    (∫ U, G.chord (faceValue (centerTransport G S U) p)^2 ∂μ) ≤
      (4*(S.patch.L.val : ℝ))^4*M := by
  simp_rw [center_face_value]
  have hh := closed_loop_moment G f μ (S.ratio.embed p.1) 0 (rectangleWalk S.patch p.2)
    (rectangle_closed S.patch p.2) M hM0 hM
  simpa only [rectangle_length, Nat.cast_mul, Nat.cast_ofNat] using hh

def errorSum (β : ℝ) (U : Config G f) (p : Face (Per c)) : ℝ :=
  outputError G S β U (p.1,p.2.val.1) +
  outputError G S β U (p.1+step p.2.val.1,p.2.val.2) +
  outputError G S β U (p.1+step p.2.val.2,p.2.val.1) +
  outputError G S β U (p.1,p.2.val.2)

omit μ [IsProbabilityMeasure μ] in
theorem faceError_integral (β : ℝ) (U : Config G f) (p : Face (Per c)) :
    (∫ V, S.density β U V*faceError G V (centerTransport G S U) p ∂prior G c) =
      errorSum G S β U p := by
  have h1 := density_error_integrable G S β U (p.1,p.2.val.1)
  have h2 := density_error_integrable G S β U (p.1+step p.2.val.1,p.2.val.2)
  have h3 := density_error_integrable G S β U (p.1+step p.2.val.2,p.2.val.1)
  have h4 := density_error_integrable G S β U (p.1,p.2.val.2)
  have h12 : Integrable (fun V =>
      S.density β U V*distance G (V (p.1,p.2.val.1)) (centerTransport G S U (p.1,p.2.val.1))^2 +
      S.density β U V*distance G (V (p.1+step p.2.val.1,p.2.val.2))
        (centerTransport G S U (p.1+step p.2.val.1,p.2.val.2))^2) (prior G c) := h1.add h2
  have h123 : Integrable (fun V =>
      S.density β U V*distance G (V (p.1,p.2.val.1)) (centerTransport G S U (p.1,p.2.val.1))^2 +
      S.density β U V*distance G (V (p.1+step p.2.val.1,p.2.val.2))
        (centerTransport G S U (p.1+step p.2.val.1,p.2.val.2))^2 +
      S.density β U V*distance G (V (p.1+step p.2.val.2,p.2.val.1))
        (centerTransport G S U (p.1+step p.2.val.2,p.2.val.1))^2) (prior G c) := h12.add h3
  unfold faceError
  simp only [mul_add]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  rfl

def outputFace (β : ℝ) (U : Config G f) (p : Face (Per c)) : ℝ :=
  ∫ V, S.density β U V*G.chord (faceValue V p)^2 ∂prior G c

omit μ [IsProbabilityMeasure μ] in
theorem outputFace_bound (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (p : Face (Per c)) :
    outputFace G S β U p ≤ 2*G.chord (faceValue (centerTransport G S U) p)^2 +
      8*errorSum G S β U p := by
  have hiF := density_observable_integrable G S β U
    (fun V => G.chord (faceValue V p)^2) (by unfold faceValue; fun_prop)
  have hiE := density_observable_integrable G S β U
    (fun V => faceError G V (centerTransport G S U) p) (by unfold faceError distance; fun_prop)
  have hiC := (S.density_integrable β U).const_mul (2*G.chord (faceValue (centerTransport G S U) p)^2)
  have hh := integral_mono hiF (hiC.add (hiE.const_mul 8)) (fun V => by
    have hm := mul_le_mul_of_nonneg_left (chord_face_control G V (centerTransport G S U) p)
      (S.density_positive β U V)
    simp only [Pi.add_apply]
    nlinarith)
  simp only [Pi.add_apply] at hh
  rw [integral_add hiC (hiE.const_mul 8), integral_const_mul, integral_const_mul,
    S.density_total h, mul_one, faceError_integral] at hh
  exact hh

theorem outputFace_integrable (h : S.patch.Branches S.kernel G) (β : ℝ) (p : Face (Per c)) :
    Integrable (fun U => outputFace G S β U p) μ :=
  (joint_observable_integrable G S μ β (S.isKernel h β)
    (fun V => G.chord (faceValue V p)^2) (by unfold faceValue; fun_prop)).integral_prod_left

theorem errorSum_integrable (h : S.patch.Branches S.kernel G) (β : ℝ) (p : Face (Per c)) :
    Integrable (fun U => errorSum G S β U p) μ :=
  (((output_error_integrable G S μ h β (p.1,p.2.val.1)).add
    (output_error_integrable G S μ h β (p.1+step p.2.val.1,p.2.val.2))).add
    (output_error_integrable G S μ h β (p.1+step p.2.val.2,p.2.val.1))).add
    (output_error_integrable G S μ h β (p.1,p.2.val.2))

theorem errorSum_moment (h : S.patch.Branches S.kernel G) (β : ℝ) (l : Lattice.Order)
    (p : Face (Per c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ q : Face (Per f), (∫ U, G.chord (faceValue U q)^2 ∂μ) ≤ M) :
    (∫ U, errorSum G S β U p ∂μ) ≤ 8*penaltyMoment G S β+8*predictionGeometry S.patch l*M := by
  have h1 := output_error_integrable G S μ h β (p.1,p.2.val.1)
  have h2 := output_error_integrable G S μ h β (p.1+step p.2.val.1,p.2.val.2)
  have h3 := output_error_integrable G S μ h β (p.1+step p.2.val.2,p.2.val.1)
  have h4 := output_error_integrable G S μ h β (p.1,p.2.val.2)
  have h12 : Integrable (fun U => outputError G S β U (p.1,p.2.val.1) +
      outputError G S β U (p.1+step p.2.val.1,p.2.val.2)) μ := h1.add h2
  have h123 : Integrable (fun U => outputError G S β U (p.1,p.2.val.1) +
      outputError G S β U (p.1+step p.2.val.1,p.2.val.2) +
      outputError G S β U (p.1+step p.2.val.2,p.2.val.1)) μ := h12.add h3
  unfold errorSum
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  have m1 := output_error_moment G S μ h β l (p.1,p.2.val.1) M hM0 hM
  have m2 := output_error_moment G S μ h β l (p.1+step p.2.val.1,p.2.val.2) M hM0 hM
  have m3 := output_error_moment G S μ h β l (p.1+step p.2.val.2,p.2.val.1) M hM0 hM
  have m4 := output_error_moment G S μ h β l (p.1,p.2.val.2) M hM0 hM
  linarith

def amplification (P : Patch) (l : Lattice.Order) : ℝ :=
  512*(P.L.val : ℝ)^4+64*predictionGeometry P l

omit G S μ [IsProbabilityMeasure μ] in
theorem amplification_gt_one (P : Patch) (l : Lattice.Order) : 1 < amplification P l := by
  have hL : (1 : ℝ) ≤ P.L.val := by exact_mod_cast (show 1 ≤ P.L.val by have := P.coarse; omega)
  have hL4 : (1 : ℝ)^4 ≤ (P.L.val : ℝ)^4 := pow_le_pow_left₀ (by norm_num) hL 4
  have hD := predictionGeometry_nonneg P l
  unfold amplification
  norm_num at hL4
  linarith

/-- Actual output-law recurrence. It holds for every input probability with
the stated moment bound, so no Wilson-form closure is hidden in iteration.
The coefficient is strictly larger than one: no contraction follows. -/
theorem pushed_plaquette_moment (h : S.patch.Branches S.kernel G) (β : ℝ) (l : Lattice.Order)
    (p : Face (Per c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ q : Face (Per f), (∫ U, G.chord (faceValue U q)^2 ∂μ) ≤ M) :
    (∫ V, G.chord (faceValue V p)^2 ∂pushedLaw G S μ β) ≤
      amplification S.patch l*M + 64*penaltyMoment G S β := by
  rw [pushedLaw_integral G S μ β (S.isKernel h β) _ (by unfold faceValue; fun_prop)]
  have hiR := measure_continuous_integrable G f μ
    (fun U => G.chord (faceValue (centerTransport G S U) p)^2)
    (by unfold faceValue centerTransport expandAt; fun_prop)
  have hiE := errorSum_integrable G S μ h β p
  have hh := integral_mono (outputFace_integrable G S μ h β p)
    ((hiR.const_mul 2).add (hiE.const_mul 8)) (fun U => outputFace_bound G S h β U p)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hiR.const_mul 2) (hiE.const_mul 8), integral_const_mul, integral_const_mul] at hh
  have hR := reference_face_moment G S μ p M hM0 hM
  have hE := errorSum_moment G S μ h β l p M hM0 hM
  change (∫ U, outputFace G S β U p ∂μ) ≤ _
  unfold amplification
  nlinarith

end UnifiedTheory.Clay.YangMills.ExternalPushedPlaquetteMoments
