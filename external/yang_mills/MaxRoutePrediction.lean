import CappedTransportAlignment

/- Replace route and axial sums by finite maxima before estimating the
actual frame and prediction. Multiplicity alone cannot enlarge these costs.
No uniform exponential-moment bound is asserted. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalMaxRoutePrediction
open YM YM.RG YM.RG.Patch YM.Wilson YM.Lattice Finset MeasureTheory
open ExternalFrameAlignment ExternalPredictorAlignment ExternalFrameTransportControl
open ExternalWilsonConnectorMoments ExternalCappedTransportAlignment
open ExternalTransportGaugeAlignment

section Maximum
variable {ι X : Type*} [Fintype ι] [Nonempty ι]

def finiteMaximum (f : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

theorem le_finiteMaximum (f : ι → ℝ) (i : ι) : f i ≤ finiteMaximum f :=
  Finset.le_sup' f (Finset.mem_univ i)

theorem finiteMaximum_le (f : ι → ℝ) (b : ℝ) (h : ∀ i, f i ≤ b) :
    finiteMaximum f ≤ b := Finset.sup'_le _ _ (fun i _ => h i)

theorem finiteMaximum_nonneg (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finiteMaximum f := (h (Classical.choice inferInstance)).trans (le_finiteMaximum f _)

theorem finiteMaximum_le_sum (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    finiteMaximum f ≤ ∑ i, f i :=
  finiteMaximum_le f _ (fun i => Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))

theorem finiteMaximum_continuous [TopologicalSpace X] (f : ι → X → ℝ)
    (h : ∀ i, Continuous (f i)) : Continuous (fun x => finiteMaximum (fun i => f i x)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => h i)
end Maximum

variable (G : Gauge) (P : Patch)
local instance : Nonempty P.Points := ⟨P.center⟩

def routeMaximum (U : CoverConfig G) (l : Lattice.Order) : ℝ :=
  finiteMaximum (fun p : P.Points × P.Points × Lattice.Order =>
    G.chord (P.via (P.axial U (P.center,l)) U p.1 p.2.1 p.2.2)^2)

theorem routeMaximum_nonneg (U : CoverConfig G) (l : Lattice.Order) :
    0 ≤ routeMaximum G P U l := finiteMaximum_nonneg _ (fun _ => sq_nonneg _)

theorem routeMaximum_le_sum (U : CoverConfig G) (l : Lattice.Order) :
    routeMaximum G P U l ≤ routeEnergy G P U l :=
  finiteMaximum_le _ _ (fun p => transport_sq_le_energy G P U l p.1 p.2.1 p.2.2)

theorem routeMaximum_le_four (U : CoverConfig G) (l : Lattice.Order) :
    routeMaximum G P U l ≤ 4 := by
  apply finiteMaximum_le
  intro p
  have hn := G.chord_nonneg (P.via (P.axial U (P.center,l)) U p.1 p.2.1 p.2.2)
  have hh := G.chord_le_two (P.via (P.axial U (P.center,l)) U p.1 p.2.1 p.2.2)
  nlinarith

theorem routeMaximum_continuous (l : Lattice.Order) :
    Continuous (fun U : CoverConfig G => routeMaximum G P U l) := by
  apply finiteMaximum_continuous
  intro p
  unfold via axial
  fun_prop

theorem routeMaximum_gauge (U : CoverConfig G) (g : Cover → G.El) (l : Lattice.Order) :
    routeMaximum G P (gauge g U) l=routeMaximum G P U l := by
  simp only [routeMaximum,axial_via_gauge,G.chord_conj]

theorem transport_sq_le_maximum (U : CoverConfig G) (l : Lattice.Order)
    (x y : P.Points) (k : Lattice.Order) :
    G.chord (P.via (P.axial U (P.center,l)) U x y k)^2 ≤ routeMaximum G P U l := by
  unfold routeMaximum
  exact le_finiteMaximum (fun p : P.Points × P.Points × Lattice.Order =>
    G.chord (P.via (P.axial U (P.center,l)) U p.1 p.2.1 p.2.2)^2) (x,y,k)

theorem transport_le_max_radius (U : CoverConfig G) (l : Lattice.Order)
    (x y : P.Points) (k : Lattice.Order) :
    G.chord (P.via (P.axial U (P.center,l)) U x y k) ≤ Real.sqrt (routeMaximum G P U l) := by
  apply (sq_le_sq₀ (G.chord_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (routeMaximum_nonneg G P U l)]
  exact transport_sq_le_maximum G P U l x y k

theorem frame_max_transport_bound (C : KernelChoices) (U : CoverConfig G)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) :
    distance G (P.frame C U t x) (P.axial U (P.center,l) x) ≤
      10*Real.sqrt (routeMaximum G P U l) :=
  frame_reference_bound G P C U (P.axial U (P.center,l))
    (by simp [axial, route_same, travel]) _ (Real.sqrt_nonneg _)
    (transport_le_max_radius G P U l) t x

theorem frame_max_transport_squared (C : KernelChoices) (U : CoverConfig G)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) :
    distance G (P.frame C U t x) (P.axial U (P.center,l) x)^2 ≤
      100*routeMaximum G P U l := by
  have hh := (sq_le_sq₀ (distance_nonneg G _ _) (by positivity)).mpr
    (frame_max_transport_bound G P C U t l x)
  nlinarith [Real.sq_sqrt (routeMaximum_nonneg G P U l)]

section Block
variable {c f : Side} (S : StepData c f) (U : Config G f)
omit P in
theorem connector_max_transport_squared (t : S.SitesChoice) (e : Edge (Site c))
    (l : Lattice.Order) (x : S.patch.Points) :
    distance G (S.connector U t e x) (axialConnector G S U l e x)^2 ≤
      200*(routeMaximum G S.patch (expandAt (S.ratio.embed e.1) U) l +
        routeMaximum G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) := by
  have h1 := frame_max_transport_squared G S.patch S.kernel (expandAt (S.ratio.embed e.1) U) (t e.1) l x
  have h2 := frame_max_transport_squared G S.patch S.kernel (expandAt (S.ratio.embed (e.1+step e.2)) U)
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

end Block

variable {c f : Side} (S : StepData c f)

omit P in
def axialMaximum (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) : ℝ :=
  finiteMaximum (fun x : S.patch.Points => distance G (axialConnector G S U l e x) (centerTransport G S U e)^2)

omit P in
theorem axialMaximum_nonneg (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    0 ≤ axialMaximum G S U l e := finiteMaximum_nonneg _ (fun _ => sq_nonneg _)

omit P in
theorem axialMaximum_le_sum (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    axialMaximum G S U l e ≤ axialEnergy G S U l e := finiteMaximum_le_sum _ (fun _ => sq_nonneg _)

omit P in
theorem axialMaximum_le_four (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    axialMaximum G S U l e ≤ 4 := finiteMaximum_le _ _ (fun _ => distance_square_le_four G _ _)

omit P in
theorem axialMaximum_continuous (l : Lattice.Order) (e : Edge (Site c)) :
    Continuous (fun U : Config G f => axialMaximum G S U l e) := by
  apply finiteMaximum_continuous
  intro x
  unfold distance axialConnector centerTransport axial expandAt
  fun_prop

omit P in
def maxPredictionCost (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) : ℝ :=
  1600*(routeMaximum G S.patch (expandAt (S.ratio.embed e.1) U) l +
    routeMaximum G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l) + 8*axialMaximum G S U l e

omit P in
theorem maxPredictionCost_nonneg (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    0 ≤ maxPredictionCost G S U l e := by
  have h1 := routeMaximum_nonneg G S.patch (expandAt (S.ratio.embed e.1) U) l
  have h2 := routeMaximum_nonneg G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  have h3 := axialMaximum_nonneg G S U l e
  unfold maxPredictionCost
  exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg h1 h2)) (mul_nonneg (by norm_num) h3)

omit P in
theorem maxPredictionCost_continuous (l : Lattice.Order) (e : Edge (Site c)) :
    Continuous (fun U : Config G f => maxPredictionCost G S U l e) := by
  have h (b : Site f) : Continuous (fun U : Config G f => routeMaximum G S.patch (expandAt b U) l) :=
    (routeMaximum_continuous G S.patch l).comp (by unfold expandAt; fun_prop)
  exact ((h (S.ratio.embed e.1)).add (h (S.ratio.embed (e.1+step e.2)))).const_mul 1600 |>.add
    ((axialMaximum_continuous G S l e).const_mul 8)

omit P in
theorem maxPredictionCost_le_sum (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    maxPredictionCost G S U l e ≤ predictionCost G S U l e := by
  have h1 := routeMaximum_le_sum G S.patch (expandAt (S.ratio.embed e.1) U) l
  have h2 := routeMaximum_le_sum G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  have h3 := axialMaximum_le_sum G S U l e
  unfold maxPredictionCost predictionCost
  linarith

omit P in
theorem maxPredictionCost_le_constant (U : Config G f) (l : Lattice.Order) (e : Edge (Site c)) :
    maxPredictionCost G S U l e ≤ 12832 := by
  have h1 := routeMaximum_le_four G S.patch (expandAt (S.ratio.embed e.1) U) l
  have h2 := routeMaximum_le_four G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  have h3 := axialMaximum_le_four G S U l e
  unfold maxPredictionCost
  linarith

omit P in
theorem prediction_squared_le_max_cost (U : Config G f) (l : Lattice.Order)
    (e : Edge (Site c)) (t : S.Choices) :
    distance G (S.prediction U t e) (centerTransport G S U e)^2 ≤ maxPredictionCost G S U l e := by
  let R := routeMaximum G S.patch (expandAt (S.ratio.embed e.1) U) l +
    routeMaximum G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U) l
  let B := 400*R+2*axialMaximum G S U l e
  have hR : 0 ≤ R := add_nonneg (routeMaximum_nonneg G S.patch _ l) (routeMaximum_nonneg G S.patch _ l)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) hR)
    (mul_nonneg (by norm_num) (axialMaximum_nonneg G S U l e))
  have hY (x : S.patch.Points) : distance G (S.connector U t.1 e x) (centerTransport G S U e)^2 ≤ B := by
    have ha : distance G (axialConnector G S U l e x) (centerTransport G S U e)^2 ≤ axialMaximum G S U l e := by
      unfold axialMaximum
      exact le_finiteMaximum (fun y : S.patch.Points =>
        distance G (axialConnector G S U l e y) (centerTransport G S U e)^2) x
    have hc := connector_max_transport_squared G S U t.1 e l x
    have ht := distance_sq_triangle G (S.connector U t.1 e x) (axialConnector G S U l e x)
      (centerTransport G S U e)
    change _ ≤ 200*R at hc
    dsimp only [B]
    linarith
  have hp := predict_squared_bound G S.patch S.kernel (S.connector U t.1 e)
    (centerTransport G S U e) B hB hY (t.2 e)
  change distance G (S.prediction U t e) (centerTransport G S U e)^2 ≤ 4*B at hp
  change _ ≤ 1600*R+8*axialMaximum G S U l e
  dsimp only [B] at hp
  linarith

omit P in
theorem max_prediction_flat_bound (a : Config G f → (Site f → G.El))
    (U : Config G f) (l : Lattice.Order) (t : S.Choices) (e : Edge (Site c)) :
    distance G (S.prediction U t e) (flatReference G S a U e)^2 ≤
      2*maxPredictionCost G S U l e+2*(G.chord (loopResidual G S a U e))^2 := by
  have hh := distance_sq_triangle G (S.prediction U t e) (centerTransport G S U e) (flatReference G S a U e)
  rw [center_flat_distance] at hh
  have hp := prediction_squared_le_max_cost G S U l e t
  linarith

end UnifiedTheory.Clay.YangMills.ExternalMaxRoutePrediction
