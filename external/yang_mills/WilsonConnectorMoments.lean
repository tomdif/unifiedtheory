import WilsonPlaquetteMoments

/- Actual blocking connectors compared with the center-to-center straight
path. Their relative holonomies close on the integer cover, including when
the projected path crosses a torus seam. This is one-step approximation,
not a covariance contraction or an iteration theorem. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWilsonConnectorMoments
open YM YM.Lattice YM.Wilson YM.RG YM.RG.Patch MeasureTheory
open ExternalFrameAlignment ExternalPredictorAlignment ExternalFrameTransportControl
open ExternalRoutePlaquetteControl ExternalWilsonPlaquetteMoments

def blockWalk (P : Patch) (i : Axis) : Walk := List.replicate P.L.val (posDir i)

def blockDisplacement (P : Patch) (i : Axis) : Cover := P.L.val • step i

theorem blockWalk_stop (P : Patch) (i : Axis) (x : Cover) :
    stop x (blockWalk P i) = x+blockDisplacement P i := by
  have hh := straight_stop x i (P.L.val : ℤ)
  have hn : ¬ (P.L.val : ℤ) < 0 := by omega
  simpa [straight, blockWalk, blockDisplacement, posDir, hn, Nat.cast_smul_eq_nsmul] using hh

def connectorLoop (P : Patch) (l : Lattice.Order) (i : Axis) (x : P.Points) : Walk :=
  route P.center.val x.val l ++ blockWalk P i ++
    reverse (route P.center.val x.val l) ++ reverse (blockWalk P i)

theorem connectorLoop_closed (P : Patch) (l : Lattice.Order) (i : Axis) (x : P.Points) :
    stop P.center.val (connectorLoop P l i x) = P.center.val := by
  have ha : stop x.val (reverse (route P.center.val x.val l)) = P.center.val := by
    simpa only [route_end] using reverse_stop (route P.center.val x.val l) P.center.val
  have hw := reverse_stop (blockWalk P i) P.center.val
  rw [blockWalk_stop] at hw
  simpa only [connectorLoop, stop_append, route_end, blockWalk_stop, stop_shift, ha] using hw

theorem blockLength_le_radius (P : Patch) : P.L.val ≤ P.radius := by
  unfold Patch.radius
  nlinarith

theorem connectorLoop_length (P : Patch) (l : Lattice.Order) (i : Axis) (x : P.Points) :
    (connectorLoop P l i x).length ≤ 18*P.radius := by
  have ha := patch_route_length P P.center x l
  have hb := blockLength_le_radius P
  simp only [connectorLoop, List.length_append, reverse, List.length_map,
    List.length_reverse, blockWalk, List.length_replicate]
  omega

variable (G : Gauge) {c f : Side} (S : StepData c f)

omit G in
theorem embed_blockDisplacement (e : Edge (Site c)) :
    S.ratio.embed (e.1+step e.2) = S.ratio.embed e.1+wrap f (blockDisplacement S.patch e.2) := by
  change S.ratio.root (e.1+step e.2) = _
  rw [map_add, Ratio.root_embed, Ratio.root_embed, ← wrap_step c e.2, Ratio.embed_wrap]
  rfl

theorem travel_neighbor (U : Config G f) (e : Edge (Site c)) (x : Cover) (w : Walk) :
    travel (expandAt (S.ratio.embed (e.1+step e.2)) U) x w =
      travel (expandAt (S.ratio.embed e.1) U) (x+blockDisplacement S.patch e.2) w := by
  rw [travel_at, travel_at, embed_blockDisplacement, map_add]
  congr 1
  abel

/-- A common gauge-covariant reference, with the same endpoints as every
actual connector. It is not asserted to be close to the identity. -/
def centerTransport (U : Config G f) (e : Edge (Site c)) : G.El :=
  travel (expandAt (S.ratio.embed e.1) U) S.patch.center.val (blockWalk S.patch e.2)

theorem axialConnector_loop (U : Config G f) (l : Lattice.Order) (e : Edge (Site c))
    (x : S.patch.Points) :
    distance G (axialConnector G S U l e x) (centerTransport G S U e) =
      G.chord (travel (expandAt (S.ratio.embed e.1) U) S.patch.center.val
        (connectorLoop S.patch l e.2 x)) := by
  let V := expandAt (S.ratio.embed e.1) U
  let a := route S.patch.center.val x.val l
  let w := blockWalk S.patch e.2
  let d := blockDisplacement S.patch e.2
  have ha : stop S.patch.center.val a = x.val := route_end _ _ _
  have ha' : stop (S.patch.center.val+d) a = x.val+d := by rw [stop_shift, ha]
  have har := travel_reverse a V (S.patch.center.val+d)
  rw [ha'] at har
  have has : stop (x.val+d) (reverse a) = S.patch.center.val+d := by
    rw [stop_shift, ← ha, reverse_stop]
  have hw : stop S.patch.center.val w = S.patch.center.val+d := blockWalk_stop _ _ _
  have hwx : stop x.val w = x.val+d := blockWalk_stop _ _ _
  have hwr := travel_reverse w V S.patch.center.val
  rw [hw] at hwr
  have hloop : travel V S.patch.center.val (connectorLoop S.patch l e.2 x) =
      ((travel V S.patch.center.val a * travel V x.val w) *
        (travel V (S.patch.center.val+d) a)⁻¹) * (travel V S.patch.center.val w)⁻¹ := by
    change travel V S.patch.center.val (a++w++reverse a++reverse w) = _
    simp only [travel_append, stop_append, ha, hwx, has, har, hwr]
  rw [hloop]
  unfold distance axialConnector axial centerTransport
  rw [travel_neighbor G S U e S.patch.center.val a]
  rfl

def axialEnergy (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) : ℝ :=
  ∑ x : S.patch.Points, distance G (axialConnector G S U l e x) (centerTransport G S U e)^2

theorem axialEnergy_nonneg (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    0 ≤ axialEnergy G S U l e := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem axialEnergy_continuous (l : Lattice.Order) (e : Edge (Site c)) :
    Continuous (fun U : Config G f => axialEnergy G S U l e) := by
  unfold axialEnergy distance axialConnector centerTransport axial expandAt
  fun_prop

omit G S in
def connectorGeometry (P : Patch) : ℝ :=
  (Fintype.card P.Points : ℝ)*(18*(P.radius : ℝ))^4

omit G S in
theorem connectorGeometry_nonneg (P : Patch) : 0 ≤ connectorGeometry P := by
  unfold connectorGeometry
  positivity

theorem axialEnergy_moment_bound (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (l : Lattice.Order) (e : Edge (Site c)) :
    (∫ U, axialEnergy G S U l e ∂law G f β) ≤ connectorGeometry S.patch*plaquetteEnvelope G β r := by
  have hi (x : S.patch.Points) : Integrable (fun U : Config G f =>
      distance G (axialConnector G S U l e x) (centerTransport G S U e)^2) (law G f β) := by
    apply YM.Wilson.continuous_integrable β
    unfold distance axialConnector centerTransport axial expandAt
    fun_prop
  unfold axialEnergy
  rw [integral_finsetSum _ (fun x _ => hi x)]
  have hp (x : S.patch.Points) :
      (∫ U, distance G (axialConnector G S U l e x) (centerTransport G S U e)^2 ∂law G f β) ≤
        (18*(S.patch.radius : ℝ))^4*plaquetteEnvelope G β r := by
    simp_rw [axialConnector_loop]
    have hh := closed_loop_moment_bound G f β r hβ hr (S.ratio.embed e.1)
      S.patch.center.val (connectorLoop S.patch l e.2 x) (connectorLoop_closed S.patch l e.2 x)
    have hl : ((connectorLoop S.patch l e.2 x).length : ℝ) ≤ 18*(S.patch.radius : ℝ) := by
      exact_mod_cast connectorLoop_length S.patch l e.2 x
    have hl4 : ((connectorLoop S.patch l e.2 x).length : ℝ)^4 ≤ (18*(S.patch.radius : ℝ))^4 := by
      gcongr
    exact hh.trans (mul_le_mul_of_nonneg_right hl4 (plaquetteEnvelope_nonneg G β r hβ hr))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, connectorGeometry, mul_assoc] using hh

def predictionCost (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) : ℝ :=
  1600*(routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
    routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) + 8*axialEnergy G S U l e

theorem predictionCost_nonneg (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    0 ≤ predictionCost G S U l e := by
  have h1 := routeEnergy_nonneg G S.patch (expandAt (S.ratio.embed e.1) U) l
  have h2 := routeEnergy_nonneg G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  have h3 := axialEnergy_nonneg G S U l e
  unfold predictionCost
  exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg h1 h2)) (mul_nonneg (by norm_num) h3)

theorem predictionCost_continuous (l : Lattice.Order) (e : Edge (Site c)) :
    Continuous (fun U : Config G f => predictionCost G S U l e) := by
  have h (b : Site f) : Continuous (fun U : Config G f => routeEnergy G S.patch (expandAt b U) l) :=
    (routeEnergy_continuous G S.patch l).comp (by unfold expandAt; fun_prop)
  exact ((h (S.ratio.embed e.1)).add (h (S.ratio.embed (e.1+step e.2)))).const_mul 1600 |>.add
    ((axialEnergy_continuous G S l e).const_mul 8)

omit S in
/-- A pointwise second-moment radius controls every predictor tag, including
fallback tags that may have zero probability under the weighted kernel. -/
theorem predict_squared_bound (P : Patch) (C : KernelChoices) (Y : P.Connector G) (u : G.El)
    (B : ℝ) (hB : 0 ≤ B) (hY : ∀ x, distance G (Y x) u^2 ≤ B) (t : P.Points) :
    distance G (P.predict C Y t) u^2 ≤ 4*B := by
  by_cases hb : P.usesBest C Y
  · simp only [predict, if_pos hb]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (hY x) (P.weight_nonneg x))
    rw [← Finset.sum_mul, P.weight_sum, one_mul] at hh
    exact (best_squared_bound G P Y u).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  · simp only [predict, if_neg hb]
    exact (hY t).trans (by linarith)

theorem prediction_squared_le_cost (U : Config G f) (l : Lattice.Order)
    (e : Edge (Site c)) (t : S.Choices) :
    distance G (S.prediction U t e) (centerTransport G S U e)^2 ≤ predictionCost G S U l e := by
  let R := routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
    routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  let B := 400*R+2*axialEnergy G S U l e
  have hR : 0 ≤ R := add_nonneg (routeEnergy_nonneg G S.patch _ l) (routeEnergy_nonneg G S.patch _ l)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) hR)
    (mul_nonneg (by norm_num) (axialEnergy_nonneg G S U l e))
  have hY (x : S.patch.Points) : distance G (S.connector U t.1 e x) (centerTransport G S U e)^2 ≤ B := by
    have ha : distance G (axialConnector G S U l e x) (centerTransport G S U e)^2 ≤ axialEnergy G S U l e := by
      unfold axialEnergy
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun y : S.patch.Points => distance G (axialConnector G S U l e y) (centerTransport G S U e)^2)
        (fun y _ => sq_nonneg (distance G (axialConnector G S U l e y) (centerTransport G S U e)))
        (Finset.mem_univ x)
    have hc := connector_transport_squared G S U t.1 e l x
    have ht := distance_sq_triangle G (S.connector U t.1 e x) (axialConnector G S U l e x)
      (centerTransport G S U e)
    change _ ≤ 200*R at hc
    dsimp only [B]
    linarith
  have hp := predict_squared_bound G S.patch S.kernel (S.connector U t.1 e)
    (centerTransport G S U e) B hB hY (t.2 e)
  change distance G (S.prediction U t e) (centerTransport G S U e)^2 ≤ 4*B at hp
  change _ ≤ 1600*R+8*axialEnergy G S U l e
  dsimp only [B] at hp
  linarith

omit G S in
def predictionGeometry (P : Patch) (l : Lattice.Order) : ℝ :=
  3200*routeGeometry P l+8*connectorGeometry P

omit G S in
theorem predictionGeometry_nonneg (P : Patch) (l : Lattice.Order) : 0 ≤ predictionGeometry P l :=
  add_nonneg (mul_nonneg (by norm_num) (routeGeometry_nonneg P l))
    (mul_nonneg (by norm_num) (connectorGeometry_nonneg P))

theorem predictionCost_moment_bound (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (l : Lattice.Order) (e : Edge (Site c)) :
    (∫ U, predictionCost G S U l e ∂law G f β) ≤ predictionGeometry S.patch l*plaquetteEnvelope G β r := by
  have hi (b : Site f) : Integrable (fun U : Config G f => routeEnergy G S.patch (expandAt b U) l)
      (law G f β) := YM.Wilson.continuous_integrable β
        ((routeEnergy_continuous G S.patch l).comp (by unfold expandAt; fun_prop))
  have ha := YM.Wilson.continuous_integrable β (axialEnergy_continuous G S l e)
  have hiR : Integrable (fun U : Config G f =>
      routeEnergy G S.patch (expandAt (S.ratio.embed e.1) U) l +
      routeEnergy G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) (law G f β) :=
    (hi (S.ratio.embed e.1)).add (hi (S.ratio.embed (e.1+step e.2)))
  unfold predictionCost
  rw [integral_add (hiR.const_mul 1600) (ha.const_mul 8), integral_const_mul, integral_const_mul,
    integral_add (hi (S.ratio.embed e.1)) (hi (S.ratio.embed (e.1+step e.2)))]
  have h1 := route_energy_moment_bound G S.patch f β r hβ hr (S.ratio.embed e.1) l
  have h2 := route_energy_moment_bound G S.patch f β r hβ hr (S.ratio.embed (e.1+step e.2)) l
  have h3 := axialEnergy_moment_bound G S β r hβ hr l e
  unfold predictionGeometry
  nlinarith

/-- Uniform over all site and bond choices for one physical coarse bond.
No measurability or uniqueness of the chosen minimizing frames is assumed. -/
theorem prediction_tail_bound (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (l : Lattice.Order)
    (e : Edge (Site c)) (s : ℝ) (hs : 0 < s) :
    (law G f β).real {U | ∃ t : S.Choices, s ≤ distance G (S.prediction U t e) (centerTransport G S U e)} ≤
      (predictionGeometry S.patch l/s^2)*plaquetteEnvelope G β r := by
  have hi := YM.Wilson.continuous_integrable β (predictionCost_continuous G S l e)
  have hsub : {U : Config G f | ∃ t : S.Choices,
      s ≤ distance G (S.prediction U t e) (centerTransport G S U e)} ⊆
      {U | s^2 ≤ predictionCost G S U l e} := by
    rintro U ⟨t,ht⟩
    have hh := prediction_squared_le_cost G S U l e t
    dsimp only [Set.mem_setOf_eq]
    nlinarith
  have hm := measureReal_mono (μ := law G f β) hsub
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun U => predictionCost_nonneg G S U l e)) hi (s^2)
  have hb : (law G f β).real {U | s^2 ≤ predictionCost G S U l e} ≤
      (∫ U, predictionCost G S U l e ∂law G f β)/s^2 :=
    (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith)
  have hc := div_le_div_of_nonneg_right (predictionCost_moment_bound G S β r hβ hr l e) (sq_nonneg s)
  exact hm.trans (hb.trans (hc.trans_eq (by ring)))

omit S in
/-- With patch geometry fixed, the actual blocking prediction approaches its
center path in outer probability, uniformly over fine/coarse volume, bonds,
kernel choices, and all tags. This does not bound correlations or RG noise. -/
theorem prediction_tail_uniform_small (P : Patch) (l : Lattice.Order) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (c f : Side) (T : StepData c f), T.patch = P →
      ∀ e : Edge (Site c), (law G f β).real {U | ∃ t : T.Choices,
        s ≤ distance G (T.prediction U t e) (centerTransport G T U e)} < ε := by
  have hK : 0 ≤ predictionGeometry P l/s^2 := div_nonneg (predictionGeometry_nonneg P l) (sq_nonneg s)
  obtain ⟨r,hr,B,hB,hsmall⟩ := scaledEnvelope_uniform_small G (predictionGeometry P l/s^2) hK ε hε
  refine ⟨B,hB,?_⟩
  intro β hβ c f T hP e
  have hh := prediction_tail_bound G T β r (hB.trans_le hβ) hr l e s hs
  rw [hP] at hh
  exact hh.trans_lt (hsmall β hβ)

end UnifiedTheory.Clay.YangMills.ExternalWilsonConnectorMoments
