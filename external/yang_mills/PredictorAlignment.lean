import FrameAlignment
import YM.RG.Block

/- Deterministic bounds for the actual connector and prediction. These do not
estimate the probability of the small branch or prove covariance contraction. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictorAlignment
open YM YM.RG YM.RG.Patch YM.Wilson YM.Lattice Finset
open ExternalFrameAlignment

variable (G : Gauge)

theorem distance_right (a b t : G.El) : distance G (a*t) (b*t) = distance G a b := by
  unfold distance
  rw [show (a*t)*(b*t)⁻¹ = a*b⁻¹ by group]

theorem distance_left (a b t : G.El) : distance G (t*a) (t*b) = distance G a b := by
  unfold distance
  rw [show (t*a)*(t*b)⁻¹ = t*(a*b⁻¹)*t⁻¹ by group, G.chord_conj]

theorem distance_inverse (a b : G.El) : distance G a⁻¹ b⁻¹ = distance G a b := by
  unfold distance
  rw [show a⁻¹*(b⁻¹)⁻¹ = a⁻¹*(b*a⁻¹)*(a⁻¹)⁻¹ by group, G.chord_conj]
  exact distance_symm G b a

theorem connector_perturbation (a b a' b' t : G.El) :
    distance G (a*t*b⁻¹) (a'*t*(b')⁻¹) ≤ distance G a a' + distance G b b' := by
  have hh := distance_triangle G (a*t*b⁻¹) (a'*t*b⁻¹) (a'*t*(b')⁻¹)
  have h1 : distance G (a*t*b⁻¹) (a'*t*b⁻¹) = distance G a a' := by
    simpa only [mul_assoc] using distance_right G a a' (t*b⁻¹)
  rw [h1, distance_left, distance_inverse] at hh
  exact hh

section Predictor
variable (P : Patch)

theorem squared_bond_energy (Y : P.Connector G) (v : G.El) :
    (∑ x, P.weight x * distance G (Y x) v^2) = 2*P.bondCost Y v := by
  unfold bondCost distance
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [G.chord_price]
  ring

/-- Weighted control needs no uniform pointwise radius. -/
theorem best_squared_bound (Y : P.Connector G) (u : G.El) :
    distance G (P.best Y) u^2 ≤ 4*(∑ x, P.weight x * distance G (Y x) u^2) := by
  have hm : (∑ x, P.weight x * distance G (Y x) (P.best Y)^2) ≤
      ∑ x, P.weight x * distance G (Y x) u^2 := by
    rw [squared_bond_energy, squared_bond_energy]
    exact mul_le_mul_of_nonneg_left ((P.bond_min Y).choose_spec u) (by norm_num)
  have ht (x : P.Points) : P.weight x * distance G (P.best Y) u^2 ≤
      2*(P.weight x * distance G (Y x) (P.best Y)^2) +
      2*(P.weight x * distance G (Y x) u^2) := by
    have hh := mul_le_mul_of_nonneg_left
      (distance_sq_triangle G (P.best Y) (Y x) u) (P.weight_nonneg x)
    rw [distance_symm G (P.best Y) (Y x)] at hh
    nlinarith
  have hs := sum_le_sum (s := univ) (fun x _ => ht x)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, P.weight_sum, one_mul] at hs
  linarith

/-- A minimizing weighted chord center stays within twice the input radius.
The upstream weights are used with their proved positivity and total mass. -/
theorem best_bound (Y : P.Connector G) (u : G.El) (η : ℝ) (hη : 0 ≤ η)
    (hY : ∀ x, distance G (Y x) u ≤ η) : distance G (P.best Y) u ≤ 2*η := by
  have hr : (∑ x, P.weight x * distance G (Y x) u^2) ≤ η^2 := by
    have hh := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (distance_nonneg G (Y x) u) hη).mpr (hY x)) (P.weight_nonneg x))
    simpa only [← sum_mul, P.weight_sum, one_mul] using hh
  have hs := best_squared_bound G P Y u
  nlinarith [distance_nonneg G (P.best Y) u]

/-- Averaging over the actual bond-tag mass controls both predictor branches,
including fallback points that have large individual errors. -/
theorem predict_weighted_squared_bound (C : KernelChoices) (Y : P.Connector G) (u : G.El) :
    (∑ r, P.predictorMass C Y r * distance G (P.predict C Y r) u^2) ≤
      4*(∑ x, P.weight x * distance G (Y x) u^2) := by
  by_cases hb : P.usesBest C Y
  · simp only [predictorMass, predict, if_pos hb]
    rw [← mul_sum]
    change average (fun _ : P.Points => distance G (P.best Y) u^2) ≤ _
    rw [average_const]
    exact best_squared_bound G P Y u
  · simp only [predictorMass, predict, if_neg hb]
    have hn := sum_nonneg (s := univ) (fun x _ =>
      mul_nonneg (P.weight_nonneg x) (sq_nonneg (distance G (Y x) u)))
    linarith

/-- Both actual predictor branches satisfy the same radius bound. -/
theorem predict_bound (C : KernelChoices) (Y : P.Connector G) (u : G.El)
    (η : ℝ) (hη : 0 ≤ η) (hY : ∀ x, distance G (Y x) u ≤ η) (r : P.Points) :
    distance G (P.predict C Y r) u ≤ 2*η := by
  unfold predict
  split
  · exact best_bound G P Y u η hη hY
  · exact (hY r).trans (by linarith)
end Predictor

section Block
variable {c f : Side} (S : StepData c f) (U : Config G f)

/-- The actual connector with each minimizing frame replaced by the chosen
center-rooted axial frame. This is a reference, not a new blocking kernel. -/
def axialConnector (l : Lattice.Order) (e : Edge (Site c)) (x : S.patch.Points) : G.El :=
  S.patch.axial (expandAt (S.ratio.embed e.1) U) (S.patch.center,l) x *
    travel (expandAt (S.ratio.embed e.1) U) x.val (List.replicate S.patch.L.val (posDir e.2)) *
    (S.patch.axial (expandAt (S.ratio.embed (e.1+step e.2)) U) (S.patch.center,l) x)⁻¹

theorem connector_axial_bound (t : S.SitesChoice) (e : Edge (Site c))
    (hs : S.patch.usesMin S.kernel (expandAt (S.ratio.embed e.1) U))
    (ht : S.patch.usesMin S.kernel (expandAt (S.ratio.embed (e.1+step e.2)) U))
    (l : Lattice.Order) (x : S.patch.Points) :
    distance G (S.connector U t e x) (axialConnector G S U l e x) ≤ 20*S.kernel.frame_cut := by
  have h1 := frame_axial_bound G S.patch (expandAt (S.ratio.embed e.1) U) S.kernel hs (t e.1) l x
  have h2 := frame_axial_bound G S.patch (expandAt (S.ratio.embed (e.1+step e.2)) U)
    S.kernel ht (t (e.1+step e.2)) l x
  have hh := connector_perturbation G (S.frames U t e.1 x) (S.frames U t (e.1+step e.2) x)
    (S.patch.axial (expandAt (S.ratio.embed e.1) U) (S.patch.center,l) x)
    (S.patch.axial (expandAt (S.ratio.embed (e.1+step e.2)) U) (S.patch.center,l) x)
    (travel (expandAt (S.ratio.embed e.1) U) x.val (List.replicate S.patch.L.val (posDir e.2)))
  change distance G (S.connector U t e x) (axialConnector G S U l e x) ≤ _ at hh
  dsimp only [distance, StepData.frames] at hh ⊢
  linarith

/-- Deterministic propagation through the actual predictor. Axial connector
concentration is an explicit hypothesis; it is not inferred from frame control. -/
theorem prediction_axial_bound (t : S.Choices) (e : Edge (Site c))
    (hs : S.patch.usesMin S.kernel (expandAt (S.ratio.embed e.1) U))
    (ht : S.patch.usesMin S.kernel (expandAt (S.ratio.embed (e.1+step e.2)) U))
    (l : Lattice.Order) (u : G.El) (η : ℝ) (hη : 0 ≤ η)
    (haxial : ∀ x, distance G (axialConnector G S U l e x) u ≤ η) :
    distance G (S.prediction U t e) u ≤ 40*S.kernel.frame_cut+2*η := by
  have hY (x : S.patch.Points) : distance G (S.connector U t.1 e x) u ≤
      20*S.kernel.frame_cut+η := by
    have hh := distance_triangle G (S.connector U t.1 e x) (axialConnector G S U l e x) u
    have hb := connector_axial_bound G S U t.1 e hs ht l x
    linarith [haxial x]
  have hh := predict_bound G S.patch S.kernel (S.connector U t.1 e) u
    (20*S.kernel.frame_cut+η) (by linarith [S.kernel.frame_cut_pos]) hY (t.2 e)
  change distance G (S.prediction U t e) u ≤ _ at hh
  linarith

/-- Actual bond-tag mean squared prediction error. The axial hypothesis is
now a weighted second moment, so no worst-point concentration is needed. -/
theorem prediction_weighted_squared_bound (t : S.SitesChoice) (e : Edge (Site c))
    (hs : S.patch.usesMin S.kernel (expandAt (S.ratio.embed e.1) U))
    (ht : S.patch.usesMin S.kernel (expandAt (S.ratio.embed (e.1+step e.2)) U))
    (l : Lattice.Order) (u : G.El) :
    (∑ r, S.patch.predictorMass S.kernel (S.connector U t e) r *
      distance G (S.patch.predict S.kernel (S.connector U t e) r) u^2) ≤
      3200*S.kernel.frame_cut^2 +
        8*(∑ x, S.patch.weight x * distance G (axialConnector G S U l e x) u^2) := by
  have hp (x : S.patch.Points) :
      S.patch.weight x * distance G (S.connector U t e x) u^2 ≤
        (800*S.kernel.frame_cut^2)*S.patch.weight x +
          2*(S.patch.weight x * distance G (axialConnector G S U l e x) u^2) := by
    have hc := connector_axial_bound G S U t e hs ht l x
    have hn := distance_nonneg G (S.connector U t e x) (axialConnector G S U l e x)
    have hc2 : distance G (S.connector U t e x) (axialConnector G S U l e x)^2 ≤
        (20*S.kernel.frame_cut)^2 :=
      (sq_le_sq₀ hn (by linarith [S.kernel.frame_cut_pos])).mpr hc
    have hh := distance_sq_triangle G (S.connector U t e x) (axialConnector G S U l e x) u
    have hb : distance G (S.connector U t e x) u^2 ≤
        800*S.kernel.frame_cut^2 + 2*distance G (axialConnector G S U l e x) u^2 := by
      nlinarith
    have hw := mul_le_mul_of_nonneg_left hb (S.patch.weight_nonneg x)
    nlinarith
  have hb := sum_le_sum (s := univ) (fun x _ => hp x)
  simp only [sum_add_distrib, ← mul_sum, S.patch.weight_sum, mul_one] at hb
  have hh := predict_weighted_squared_bound G S.patch S.kernel (S.connector U t e) u
  linarith

end Block
end UnifiedTheory.Clay.YangMills.ExternalPredictorAlignment
