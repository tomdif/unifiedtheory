import SU2ConstantField

/- Exact counting of repeated nontrivial route holonomies in the current
unnormalized curvature majorant. The bound concerns that majorant, not the
actual chi-square cost or physical correlations. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSU2RouteCostGrowth
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalSU2ConstantField ExternalFrameTransportControl ExternalWilsonConnectorMoments
open ExternalTransportGaugeAlignment ExternalWilsonPlaquetteMoments ExternalWilsonExponentialObstruction

variable (P : Patch)

theorem radius_pos : 0 < P.radius := by
  unfold Patch.radius
  have h := P.coarse
  have hj := P.order_cut
  positivity

abbrev Witness := Fin (P.radius/2+1) × (Fin 4 → Fin (P.radius+1))

def pointX (w : Witness P) : P.Points := ⟨![2*(w.1.val : ℤ),1,(w.2 0).val,(w.2 1).val],by
  have hr := radius_pos P
  have hk := w.1.isLt
  have h0 := (w.2 0).isLt
  have h1 := (w.2 1).isLt
  apply box_test.mpr
  constructor <;> intro i <;> fin_cases i <;> simp <;> omega⟩

def pointY (w : Witness P) : P.Points := ⟨![1,0,(w.2 2).val,(w.2 3).val],by
  have hr := radius_pos P
  have h2 := (w.2 2).isLt
  have h3 := (w.2 3).isLt
  apply box_test.mpr
  constructor <;> intro i <;> fin_cases i <;> simp <;> omega⟩

theorem selected_pair_injective : Function.Injective (fun w : Witness P => (pointX P w,pointY P w)) := by
  intro u v huv
  have hx := congrArg Prod.fst huv
  have hy := congrArg Prod.snd huv
  have hk := congrArg (fun p : P.Points => p.val 0) hx
  have h0 := congrArg (fun p : P.Points => p.val 2) hx
  have h1 := congrArg (fun p : P.Points => p.val 3) hx
  have h2 := congrArg (fun p : P.Points => p.val 2) hy
  have h3 := congrArg (fun p : P.Points => p.val 3) hy
  change 2*(u.1.val : ℤ)=2*(v.1.val : ℤ) at hk
  change ((u.2 0).val : ℤ)=(v.2 0).val at h0
  change ((u.2 1).val : ℤ)=(v.2 1).val at h1
  change ((u.2 2).val : ℤ)=(v.2 2).val at h2
  change ((u.2 3).val : ℤ)=(v.2 3).val at h3
  apply Prod.ext
  · apply Fin.ext
    omega
  funext i
  apply Fin.ext
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

theorem selected_route_cost (w : Witness P) :
    SU2.chord (P.via (P.axial coverField (P.center,1)) coverField (pointX P w) (pointY P w) 1)^2=4 := by
  rw [via_selected P (pointX P w) (pointY P w) w.1.val rfl rfl rfl rfl,chord_z_square]

theorem routeEnergy_lower :
    4*((P.radius/2+1 : ℕ) : ℝ)*((P.radius+1 : ℕ) : ℝ)^4 ≤ routeEnergy SU2 P coverField 1 := by
  classical
  let f := fun w : Witness P => (pointX P w,pointY P w)
  let v := fun p : P.Points × P.Points =>
    SU2.chord (P.via (P.axial coverField (P.center,1)) coverField p.1 p.2 1)^2
  have hi : Function.Injective f := selected_pair_injective P
  have he : (∑ p ∈ Finset.univ.image f, v p)=∑ w : Witness P, (4 : ℝ) := by
    rw [Finset.sum_image (fun u _ v _ huv => hi huv)]
    apply Finset.sum_congr rfl
    intro w _
    exact selected_route_cost P w
  have hs : (∑ p ∈ Finset.univ.image f, v p) ≤ ∑ p, v p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have ht : (∑ p, v p) ≤ routeEnergy SU2 P coverField 1 := by
    rw [Fintype.sum_prod_type]
    unfold routeEnergy
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Lattice.Order => SU2.chord (P.via (P.axial coverField (P.center,1)) coverField x y k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ (1 : Lattice.Order))
  rw [he] at hs
  have hc : (∑ w : Witness P, (4 : ℝ))=4*((P.radius/2+1 : ℕ) : ℝ)*((P.radius+1 : ℕ) : ℝ)^4 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Witness,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [hc] at hs
  exact hs.trans ht

variable {c f : Side} (S : StepData c f)

theorem predictionCost_lower (e : Edge (Site c)) :
    3200*routeEnergy SU2 S.patch coverField 1 ≤ predictionCost SU2 S (field f) 1 e := by
  unfold predictionCost
  rw [expand_field,expand_field]
  have hn := axialEnergy_nonneg SU2 S (field f) 1 e
  linarith

theorem alignmentEnergy_lower (A : Finset (Edge (Site c))) (e : Edge (Site c)) (he : e ∈ A)
    (a : Config SU2 f → (Site f → SU2.El)) :
    51200*((S.patch.radius/2+1 : ℕ) : ℝ)*((S.patch.radius+1 : ℕ) : ℝ)^4 ≤
      alignmentEnergy SU2 S A 1 a (field f) := by
  have hs := Finset.single_le_sum (s := A)
    (f := fun e => predictionCost SU2 S (field f) 1 e+(SU2.chord (loopResidual SU2 S a (field f) e))^2)
    (fun e _ => add_nonneg (predictionCost_nonneg SU2 S (field f) 1 e) (sq_nonneg _)) he
  have hp := predictionCost_lower S e
  have hr := routeEnergy_lower S.patch
  unfold alignmentEnergy
  nlinarith [sq_nonneg (SU2.chord (loopResidual SU2 S a (field f) e))]

omit S in
theorem energy_upper (n : Side) (U : Config SU2 n) : energy U ≤ 12*(n.val : ℝ)^4 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (p : Face (Per n)) _ => (SU2.price_range (faceValue U p)).2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, face_card, site_card] at hh
  change energy U ≤ _ at hh
  push_cast at hh
  nlinarith

theorem majorant_excess (A : Finset (Edge (Site c))) (e : Edge (Site c)) (he : e ∈ A)
    (a : Config SU2 f → (Site f → SU2.El))
    (hsize : 12*(f.val : ℝ)^4 < S.kernel.penalty*
      (51200*((S.patch.radius/2+1 : ℕ) : ℝ)*((S.patch.radius+1 : ℕ) : ℝ)^4)) :
    energy (field f) < S.kernel.penalty*alignmentEnergy SU2 S A 1 a (field f) :=
  (energy_upper f (field f)).trans_lt (hsize.trans_le
    (mul_le_mul_of_nonneg_left (alignmentEnergy_lower S A e he a) S.kernel.penalty_pos.le))

end UnifiedTheory.Clay.YangMills.ExternalSU2RouteCostGrowth
