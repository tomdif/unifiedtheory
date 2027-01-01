import PredictorAlignment

/- Actual route errors control both frame branches. No branch uniqueness,
small-field event, or fixed cutoff error is assumed. Tail estimates below use
outer measure, so no measurability of a classical minimizing selection is
silently inferred. Loop-moment decay remains an analytic obligation. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalFrameTransportControl
open YM YM.RG YM.RG.Patch YM.Wilson YM.Lattice Finset MeasureTheory
open ExternalFrameAlignment ExternalPredictorAlignment

variable (G : Gauge) (P : Patch)

theorem minimizing_reference_bound (U : CoverConfig G) (h a : P.Frame G)
    (hm : P.minimizing U h) (ha : a P.center = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ x y k, G.chord (P.via a U x y k) ≤ δ) (x : P.Points) :
    distance G (h x) (a x) ≤ 10*δ := by
  let v : P.Frame G := fun y => h y*(a y)⁻¹
  have hv : v P.center = 1 := by simp [v, hm.1, ha]
  have hdiag (y : P.Points) (k : Lattice.Order) : P.via a U y y k = 1 := by
    simp [via, route_same, travel]
  have hmin (w : P.Frame G) : ExternalFrameAlignment.energy G (P.via a U) v ≤
      ExternalFrameAlignment.energy G (P.via a U) w := by
    rw [energy_score, energy_score]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [v, inv_mul_cancel_right] using
      minimizing_global G P U h hm (fun y => w y*a y)
  have hh := minimizing_diameter G (P.via a U) v hdiag hmin δ hδ hT x P.center
  simpa only [distance, hv, inv_one, mul_one, v] using hh

theorem fallback_relative (U : CoverConfig G) (a : P.Frame G) (ha : a P.center = 1)
    (t : P.FrameTag) (x : P.Points) :
    ((P.axial U t P.center)⁻¹ * P.axial U t x) * (a x)⁻¹ =
      (P.via a U t.1 P.center t.2)⁻¹ * P.via a U t.1 x t.2 := by
  unfold via axial
  rw [ha]
  group

/-- Uniform in the tag and in the branch chosen by the actual code. -/
theorem frame_reference_bound (C : KernelChoices) (U : CoverConfig G)
    (a : P.Frame G) (ha : a P.center = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ x y k, G.chord (P.via a U x y k) ≤ δ)
    (t : P.FrameTag) (x : P.Points) : distance G (P.frame C U t x) (a x) ≤ 10*δ := by
  classical
  unfold frame
  split
  · exact minimizing_reference_bound G P U (P.selected U) a
      (P.min_exists U).choose_spec ha δ hδ hT x
  · unfold distance
    rw [fallback_relative G P U a ha t x]
    have hh := G.chord_triangle (P.via a U t.1 P.center t.2)⁻¹ (P.via a U t.1 x t.2)
    rw [G.chord_inv] at hh
    linarith [hT t.1 P.center t.2, hT t.1 x t.2]

/-- Unnormalized sum of actual axial route-loop squared chords. This cost
can grow with patch size; only the preceding radius constant is size independent. -/
def routeEnergy (U : CoverConfig G) (l : Lattice.Order) : ℝ :=
  ∑ x : P.Points, ∑ y : P.Points, ∑ k : Lattice.Order,
    G.chord (P.via (P.axial U (P.center,l)) U x y k)^2

theorem axial_via_gauge (U : CoverConfig G) (g : Cover → G.El)
    (l k : Lattice.Order) (x y : P.Points) :
    P.via (P.axial (gauge g U) (P.center,l)) (gauge g U) x y k =
      g P.center.val * P.via (P.axial U (P.center,l)) U x y k * (g P.center.val)⁻¹ := by
  simp only [via, axial, travel_gauge, route_end]
  group

/-- The cost is made of closed-loop observables, not bare link errors. -/
theorem routeEnergy_gauge (U : CoverConfig G) (g : Cover → G.El) (l : Lattice.Order) :
    routeEnergy G P (gauge g U) l = routeEnergy G P U l := by
  simp only [routeEnergy, axial_via_gauge, G.chord_conj]

theorem routeEnergy_nonneg (U : CoverConfig G) (l : Lattice.Order) :
    0 ≤ routeEnergy G P U l := by unfold routeEnergy; positivity

@[fun_prop] theorem routeEnergy_continuous (l : Lattice.Order) :
    Continuous (fun U : CoverConfig G => routeEnergy G P U l) := by
  unfold routeEnergy via axial
  fun_prop

theorem transport_sq_le_energy (U : CoverConfig G) (l : Lattice.Order)
    (x y : P.Points) (k : Lattice.Order) :
    G.chord (P.via (P.axial U (P.center,l)) U x y k)^2 ≤ routeEnergy G P U l := by
  let e : P.Points → P.Points → Lattice.Order → ℝ := fun x y k => G.chord (P.via (P.axial U (P.center,l)) U x y k)^2
  have he (i j : P.Points) (k : Lattice.Order) : 0 ≤ e i j k := sq_nonneg _
  have hk : e x y k ≤ ∑ j, e x y j := single_le_sum (fun j _ => he x y j) (mem_univ k)
  have hy : (∑ j, e x y j) ≤ ∑ z, ∑ j, e x z j :=
    single_le_sum (fun z _ => sum_nonneg (fun j _ => he x z j)) (mem_univ y)
  have hx : (∑ z, ∑ j, e x z j) ≤ ∑ w, ∑ z, ∑ j, e w z j :=
    single_le_sum (fun w _ => sum_nonneg (fun z _ => sum_nonneg (fun j _ => he w z j)))
      (mem_univ x)
  exact hk.trans (hy.trans hx)

theorem transport_le_radius (U : CoverConfig G) (l : Lattice.Order)
    (x y : P.Points) (k : Lattice.Order) :
    G.chord (P.via (P.axial U (P.center,l)) U x y k) ≤ Real.sqrt (routeEnergy G P U l) := by
  apply (sq_le_sq₀ (G.chord_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (routeEnergy_nonneg G P U l)]
  exact transport_sq_le_energy G P U l x y k

theorem frame_transport_bound (C : KernelChoices) (U : CoverConfig G)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) :
    distance G (P.frame C U t x) (P.axial U (P.center,l) x) ≤
      10*Real.sqrt (routeEnergy G P U l) :=
  frame_reference_bound G P C U (P.axial U (P.center,l))
    (by simp [axial, route_same, travel]) _ (Real.sqrt_nonneg _)
    (transport_le_radius G P U l) t x

theorem frame_transport_squared (C : KernelChoices) (U : CoverConfig G)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) :
    distance G (P.frame C U t x) (P.axial U (P.center,l) x)^2 ≤
      100*routeEnergy G P U l := by
  have hh := (sq_le_sq₀ (distance_nonneg G _ _) (by positivity)).mpr
    (frame_transport_bound G P C U t l x)
  nlinarith [Real.sq_sqrt (routeEnergy_nonneg G P U l)]

section Block
variable {c f : Side} (S : StepData c f) (U : Config G f)
omit P in
theorem connector_transport_squared (t : S.SitesChoice) (e : Edge (Site c))
    (l : Lattice.Order) (x : S.patch.Points) :
    distance G (S.connector U t e x) (axialConnector G S U l e x)^2 ≤
      200*(routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
        routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) := by
  have h1 := frame_transport_squared G S.patch S.kernel (expandAt (S.ratio.embed e.1) U) (t e.1) l x
  have h2 := frame_transport_squared G S.patch S.kernel (expandAt (S.ratio.embed (e.1+step e.2)) U)
    (t (e.1+step e.2)) l x
  have hh := connector_perturbation G (S.frames U t e.1 x) (S.frames U t (e.1+step e.2) x)
    (S.patch.axial (expandAt (S.ratio.embed e.1) U) (S.patch.center,l) x)
    (S.patch.axial (expandAt (S.ratio.embed (e.1+step e.2)) U) (S.patch.center,l) x)
    (travel (expandAt (S.ratio.embed e.1) U) x.val (List.replicate S.patch.L.val (posDir e.2)))
  change distance G (S.connector U t e x) (axialConnector G S U l e x) ≤ _ at hh
  have hn := distance_nonneg G (S.connector U t e x) (axialConnector G S U l e x)
  have hs := sq_nonneg
    (distance G (S.frames U t e.1 x) (S.patch.axial (expandAt (S.ratio.embed e.1) U) (S.patch.center,l) x) -
      distance G (S.frames U t (e.1+step e.2) x)
        (S.patch.axial (expandAt (S.ratio.embed (e.1+step e.2)) U) (S.patch.center,l) x))
  have hp1 := distance_nonneg G (S.frames U t e.1 x)
    (S.patch.axial (expandAt (S.ratio.embed e.1) U) (S.patch.center,l) x)
  have hp2 := distance_nonneg G (S.frames U t (e.1+step e.2) x)
    (S.patch.axial (expandAt (S.ratio.embed (e.1+step e.2)) U) (S.patch.center,l) x)
  dsimp only [StepData.frames] at hh hs hp1 hp2
  nlinarith

omit P in
/-- Both actual frame branches and both actual predictor branches. -/
theorem prediction_transport_weighted (t : S.SitesChoice) (e : Edge (Site c))
    (l : Lattice.Order) (u : G.El) :
    (∑ r, S.patch.predictorMass S.kernel (S.connector U t e) r *
      distance G (S.patch.predict S.kernel (S.connector U t e) r) u^2) ≤
      1600*(routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
        routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) +
      8*(∑ x, S.patch.weight x * distance G (axialConnector G S U l e x) u^2) := by
  let R := routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
    routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  have hp (x : S.patch.Points) : S.patch.weight x * distance G (S.connector U t e x) u^2 ≤
      (400*R)*S.patch.weight x +
        2*(S.patch.weight x * distance G (axialConnector G S U l e x) u^2) := by
    have hc := connector_transport_squared G S U t e l x
    have hh := distance_sq_triangle G (S.connector U t e x) (axialConnector G S U l e x) u
    have hb : distance G (S.connector U t e x) u^2 ≤
        400*R + 2*distance G (axialConnector G S U l e x) u^2 := by
      change _ ≤ 200*R at hc
      linarith
    have hw := mul_le_mul_of_nonneg_left hb (S.patch.weight_nonneg x)
    nlinarith
  have hb := sum_le_sum (s := univ) (fun x _ => hp x)
  simp only [sum_add_distrib, ← mul_sum, S.patch.weight_sum, mul_one] at hb
  have hh := predict_weighted_squared_bound G S.patch S.kernel (S.connector U t e) u
  change _ ≤ 1600*R + _
  linarith
end Block

section Tail
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit G P in
/-- The error need not be measurable: the left side is its outer measure.
Only the dominating nonnegative cost is integrated. -/
theorem outer_tail_of_square_control (F E : X → ℝ) (hE : ∀ x, 0 ≤ E x)
    (hi : Integrable E μ) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, F x^2 ≤ K*E x)
    (r : ℝ) (hr : 0 < r) : μ.real {x | r ≤ F x} ≤ K/(r^2)*(∫ x, E x ∂μ) := by
  have hs : {x | r ≤ F x} ⊆ {x | r^2 ≤ K*E x} := by
    intro x hx
    have hx' : r ≤ F x := hx
    have hh := hb x
    dsimp only [Set.mem_setOf_eq]
    nlinarith
  have hm := measureReal_mono (μ := μ) hs
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => mul_nonneg hK (hE x))) (hi.const_mul K) (r^2)
  rw [integral_const_mul] at ht
  have ht' : μ.real {x | r^2 ≤ K*E x} ≤ (K*(∫ x, E x ∂μ))/(r^2) :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith)
  calc
    _ ≤ μ.real {x | r^2 ≤ K*E x} := hm
    _ ≤ _ := ht'.trans_eq (by ring)
end Tail

/-- An unconditional tail reduction under the actual Wilson law. It supplies
no estimate of the loop moment on the right. The error event uses outer measure. -/
theorem wilson_frame_tail (n : Side) (β : ℝ) (b : Site n) (C : KernelChoices)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) (r : ℝ) (hr : 0 < r) :
    (law G n β).real {U | r ≤ distance G
      (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} ≤
      100/(r^2)*(∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) := by
  apply outer_tail_of_square_control (law G n β)
    (fun U => distance G (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x))
    (fun U => routeEnergy G P (expandAt b U) l)
    (fun U => routeEnergy_nonneg G P (expandAt b U) l) _ 100 (by norm_num)
    (fun U => frame_transport_squared G P C (expandAt b U) t l x) r hr
  apply YM.Wilson.continuous_integrable β
  apply (routeEnergy_continuous G P l).comp
  unfold expandAt
  fun_prop

/-- The same tail estimate covers all tags and all patch points simultaneously.
No extra union-bound factor is paid beyond the explicitly unnormalized route cost. -/
theorem wilson_uniform_frame_tail (n : Side) (β : ℝ) (b : Site n) (C : KernelChoices)
    (l : Lattice.Order) (r : ℝ) (hr : 0 < r) :
    (law G n β).real {U | ∃ t : P.FrameTag, ∃ x : P.Points, r ≤ distance G
      (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} ≤
      100/(r^2)*(∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) := by
  have hi : Integrable (fun U : Config G n => routeEnergy G P (expandAt b U) l) (law G n β) := by
    apply YM.Wilson.continuous_integrable β
    apply (routeEnergy_continuous G P l).comp
    unfold expandAt
    fun_prop
  have hs : {U : Config G n | ∃ t : P.FrameTag, ∃ x : P.Points, r ≤ distance G
      (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} ⊆
        {U | r^2 ≤ 100*routeEnergy G P (expandAt b U) l} := by
    rintro U ⟨t,x,hx⟩
    have hh := frame_transport_squared G P C (expandAt b U) t l x
    dsimp only [Set.mem_setOf_eq]
    nlinarith
  have hm := measureReal_mono (μ := law G n β) hs
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun U =>
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (routeEnergy_nonneg G P (expandAt b U) l)))
    (hi.const_mul 100) (r^2)
  rw [integral_const_mul] at ht
  have hb : (law G n β).real {U | r^2 ≤ 100*routeEnergy G P (expandAt b U) l} ≤
      (100*(∫ U, routeEnergy G P (expandAt b U) l ∂law G n β))/(r^2) :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith)
  exact hm.trans (hb.trans_eq (by ring))

end UnifiedTheory.Clay.YangMills.ExternalFrameTransportControl
