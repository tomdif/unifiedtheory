import ConnectorGradient

/- Translation averaging controls the exact strip term in the connector
gradient. Endpoint frame terms remain explicit. No uniform frame fourth
moment, weighted Poincare estimate, or evolved-law bound is asserted. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWeightedConnectorGradient
open YM YM.Lattice YM.Wilson YM.RG
open ExternalConnectorGradient ExternalCoarsePlaquetteGeometry ExternalSmoothedRectangleAction
open ExternalEligibleFrameEnergy

theorem weight_square_bound_of_max (P : Patch) (W : ℝ) (hmax : ∀ x,P.weight x ≤ W) :
    (∑ x,P.weight x^2) ≤ W := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (hmax x) (P.weight_nonneg x))
  simpa only [← pow_two,← Finset.sum_mul,P.weight_sum,one_mul] using hh

theorem weight_square_bound (P : Patch) :
    (∑ x,P.weight x^2) ≤ ((P.L.val : ℝ)^4)⁻¹ :=
  weight_square_bound_of_max P _ (weight_le_block_inverse P)

theorem weighted_square_fourth_bound_of_max (P : Patch) (W : ℝ) (hmax : ∀ x,P.weight x ≤ W)
    (a : P.Points → ℝ) :
    (∑ x,P.weight x*a x^2)^2 ≤ W*(∑ x,a x^4) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P.weight (fun x => a x^2)
  simp only [← pow_mul] at hh
  norm_num only [show 2*2=4 by norm_num] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (weight_square_bound_of_max P W hmax)
    (Finset.sum_nonneg (fun _ _ => by positivity)))

theorem weighted_square_fourth_bound (P : Patch) (a : P.Points → ℝ) :
    (∑ x,P.weight x*a x^2)^2 ≤ ((P.L.val : ℝ)^4)⁻¹*(∑ x,a x^4) :=
  weighted_square_fourth_bound_of_max P _ (weight_le_block_inverse P) a

private theorem weighted_double_sum {I K : Type*} [Fintype I] (s : Finset K)
    (w : I → ℝ) (F : I → K → ℝ) (a : ℝ) :
    (∑ i,w i*(a*(∑ k ∈ s,F i k)))=a*(∑ k ∈ s,∑ i,w i*F i k) := by
  calc
    _ = a*(∑ i,∑ k ∈ s,w i*F i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [Finset.sum_comm]

private theorem weighted_double_bound {I K : Type*} [Fintype I] (s : Finset K)
    (w : I → ℝ) (F : I → K → ℝ) (a B : ℝ) (ha : 0 ≤ a)
    (h : ∀ k ∈ s,(∑ i,w i*F i k) ≤ B) :
    (∑ i,w i*(a*(∑ k ∈ s,F i k))) ≤ a*((s.card : ℝ)*B) := by
  rw [weighted_double_sum]
  apply mul_le_mul_of_nonneg_left _ ha
  have hh := Finset.sum_le_sum h
  simpa only [Finset.sum_const,nsmul_eq_mul] using hh

private theorem weighted_three_sum {I : Type*} [Fintype I]
    (w A B C : I → ℝ) (a : ℝ) :
    (∑ i,w i*(a*(A i+B i+C i)))=
      a*((∑ i,w i*A i)+(∑ i,w i*B i))+a*(∑ i,w i*C i) := by
  calc
    _ = ∑ i,(a*(w i*A i+w i*B i)+a*(w i*C i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]

variable (G : Gauge) (n : Side)

theorem tile_translate_action (U : Config G n) (x : Cover) (i j : Axis) :
    (∑ b : Site n,G.chord (tile G (expandAt b U) x i j)^2) ≤ 2*energy U := by
  rcases lt_trichotomy i j with h|h|h
  · simp_rw [tile_face G _ _ _ _ h]
    exact face_translate_action G n U (x,⟨(i,j),h⟩)
  · subst j
    simp only [tile_self,G.chord_one,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (energy_nonneg U)
  · simp_rw [tile_swap G _ _ j i,G.chord_inv,tile_face G _ _ _ _ h]
    exact face_translate_action G n U (x,⟨(j,i),h⟩)

theorem tile_shift_at (U : Config G n) (b : Site n) (x y : Cover) (i j : Axis) :
    tile G (expandAt b U) (x+y) i j=tile G (expandAt (wrap n x+b) U) y i j := by
  simp [tile,expandAt,map_add,add_comm,add_left_comm]

theorem weighted_tile_action_of_max (P : Patch) (hsize : 2*P.radius<n.val) (W : ℝ) (hmax : ∀ x,P.weight x ≤ W)
    (U : Config G n) (b : Site n) (z : Cover) (i j : Axis) :
    (∑ x : P.Points,P.weight x*G.chord (tile G (expandAt b U) (x.val+z) i j)^2) ≤
      2*W*energy U := by
  have hW : 0 ≤ W := (P.weight_nonneg P.center).trans (hmax P.center)
  let g : Site n → ℝ := fun a => G.chord (tile G (expandAt a U) z i j)^2
  have hi : Function.Injective (fun x : P.Points => wrap n x.val+b) := by
    intro x y h
    exact patch_wrap_injective n P hsize (add_right_cancel h)
  have hs : (∑ x : P.Points,g (wrap n x.val+b)) ≤ ∑ a : Site n,g a := by
    rw [← Finset.sum_image (fun x _ y _ h => hi h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hw : (∑ x : P.Points,P.weight x*G.chord (tile G (expandAt b U) (x.val+z) i j)^2) ≤
      W*(∑ x : P.Points,g (wrap n x.val+b)) := by
    calc
      _ ≤ ∑ x : P.Points,W*G.chord (tile G (expandAt b U) (x.val+z) i j)^2 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hmax x) (sq_nonneg _))
      _ = _ := by simp_rw [tile_shift_at G n U b]; rw [← Finset.mul_sum]
  have ht := tile_translate_action G n U z i j
  calc
    _ ≤ W*(∑ x : P.Points,g (wrap n x.val+b)) := hw
    _ ≤ W*(∑ a : Site n,g a) := mul_le_mul_of_nonneg_left hs hW
    _ ≤ W*(2*energy U) := mul_le_mul_of_nonneg_left ht hW
    _ = _ := by ring

theorem weighted_tile_action (P : Patch) (hsize : 2*P.radius<n.val)
    (U : Config G n) (b : Site n) (z : Cover) (i j : Axis) :
    (∑ x : P.Points,P.weight x*G.chord (tile G (expandAt b U) (x.val+z) i j)^2) ≤
      2/((P.L.val : ℝ)^4)*energy U := by
  simpa only [div_eq_mul_inv] using weighted_tile_action_of_max G n P hsize _
    (weight_le_block_inverse P) U b z i j

theorem weighted_strip_energy_of_max (P : Patch) (hsize : 2*P.radius<n.val) (W : ℝ) (hmax : ∀ x,P.weight x ≤ W)
    (U : Config G n) (b : Site n) (i j : Axis) :
    (∑ x : P.Points,P.weight x*((P.L.val : ℝ)*(∑ k ∈ Finset.range P.L.val,
      G.chord (tile G (expandAt b U) (x.val+k • step j) i j)^2))) ≤
      2*(P.L.val : ℝ)^2*W*energy U := by
  have hh := weighted_double_bound (Finset.range P.L.val) P.weight
    (fun x k => G.chord (tile G (expandAt b U) (x.val+k • step j) i j)^2)
    (P.L.val : ℝ) (2*W*energy U) (by positivity)
    (fun k _ => weighted_tile_action_of_max G n P hsize W hmax U b (k • step j) i j)
  apply hh.trans_eq
  rw [Finset.card_range]
  ring

theorem weighted_strip_energy (P : Patch) (hsize : 2*P.radius<n.val)
    (U : Config G n) (b : Site n) (i j : Axis) :
    (∑ x : P.Points,P.weight x*((P.L.val : ℝ)*(∑ k ∈ Finset.range P.L.val,
      G.chord (tile G (expandAt b U) (x.val+k • step j) i j)^2))) ≤
      2/((P.L.val : ℝ)^2)*energy U := by
  have hh := weighted_strip_energy_of_max G n P hsize _ (weight_le_block_inverse P) U b i j
  apply hh.trans_eq
  have hL : (P.L.val : ℝ)≠0 := by exact_mod_cast P.L.property.ne'
  field_simp [hL]

theorem weighted_strip_chord (P : Patch) (hsize : 2*P.radius<n.val)
    (U : Config G n) (b : Site n) (i j : Axis) :
    (∑ x : P.Points,P.weight x*G.chord (strip G (expandAt b U) x.val i j P.L.val)^2) ≤
      2/((P.L.val : ℝ)^2)*energy U := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (x : P.Points) _ =>
    mul_le_mul_of_nonneg_left (strip_chord_squared G (expandAt b U) x.val i j P.L.val) (P.weight_nonneg x))
  exact hh.trans (weighted_strip_energy G n P hsize U b i j)

variable {c f : Side} (S : StepData c f)

omit n in
def connectorGradient (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c)) (i : Axis) : ℝ := by
  classical
  exact ∑ x : S.patch.Points,S.patch.weight x*
    if hx : x.val+step i ∈ S.patch.sites then
      ExternalFrameAlignment.distance G (S.connector U r e ⟨x.val+step i,hx⟩) (S.connector U r e x)^2 else 0

omit n in
def frameGradient (U : Config G f) (r : S.SitesChoice) (z : Site c) (i : Axis) : ℝ := by
  classical
  exact ∑ x : S.patch.Points,S.patch.weight x*
    if hx : x.val+step i ∈ S.patch.sites then
      G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^2 else 0

omit n in
def frameFourth (U : Config G f) (r : S.SitesChoice) (z : Site c) (i : Axis) : ℝ := by
  classical
  exact ∑ x : S.patch.Points,
    if hx : x.val+step i ∈ S.patch.sites then
      G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^4 else 0

omit n in
theorem frameGradient_nonneg (U : Config G f) (r : S.SitesChoice) (z : Site c) (i : Axis) :
    0 ≤ frameGradient G S U r z i := by
  unfold frameGradient
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (S.patch.weight_nonneg x)
  split_ifs <;> positivity

omit n in
theorem frameGradient_fourth_bound (U : Config G f) (r : S.SitesChoice) (z : Site c) (i : Axis) :
    (frameGradient G S U r z i)^2 ≤ ((S.patch.L.val : ℝ)^4)⁻¹*frameFourth G S U r z i := by
  classical
  let a (x : S.patch.Points) : ℝ := if hx : x.val+step i ∈ S.patch.sites then
    G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i) else 0
  have h2 (x : S.patch.Points) : a x^2=
      if hx : x.val+step i ∈ S.patch.sites then
        G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^2 else 0 := by
    unfold a; split_ifs <;> simp
  have h4 (x : S.patch.Points) : a x^4=
      if hx : x.val+step i ∈ S.patch.sites then
        G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^4 else 0 := by
    unfold a; split_ifs <;> simp
  simpa only [h2,h4,frameGradient,frameFourth] using weighted_square_fourth_bound S.patch a

omit n in
theorem connectorGradient_bound (hsize : 2*S.patch.radius<f.val)
    (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c)) (i : Axis) :
    connectorGradient G S U r e i ≤
      3*(frameGradient G S U r e.1 i+frameGradient G S U r (e.1+step e.2) i)+
      6/((S.patch.L.val : ℝ)^2)*energy U := by
  classical
  let F (z : Site c) (x : S.patch.Points) : ℝ :=
    if hx : x.val+step i ∈ S.patch.sites then G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^2 else 0
  let R (x : S.patch.Points) : ℝ := (S.patch.L.val : ℝ)*
    (∑ k ∈ Finset.range S.patch.L.val,
      G.chord (tile G (expandAt (S.ratio.embed e.1) U) (x.val+k • step e.2) i e.2)^2)
  have hR (x : S.patch.Points) : 0 ≤ R x := by unfold R; positivity
  have hpoint (x : S.patch.Points) :
      (if hx : x.val+step i ∈ S.patch.sites then
        ExternalFrameAlignment.distance G (S.connector U r e ⟨x.val+step i,hx⟩) (S.connector U r e x)^2 else 0) ≤
        3*(F e.1 x+F (e.1+step e.2) x+R x) := by
    by_cases hx : x.val+step i ∈ S.patch.sites
    · simp only [dif_pos hx,F]
      exact connector_difference_squared G S U r e x ⟨x.val+step i,hx⟩ i rfl
    · simp only [dif_neg hx,F,zero_add]
      exact mul_nonneg (by norm_num) (hR x)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (x : S.patch.Points) _ =>
    mul_le_mul_of_nonneg_left (hpoint x) (S.patch.weight_nonneg x))
  have he : (∑ x : S.patch.Points,S.patch.weight x*(3*(F e.1 x+F (e.1+step e.2) x+R x)))=
      3*(frameGradient G S U r e.1 i+frameGradient G S U r (e.1+step e.2) i)+
      3*(∑ x : S.patch.Points,S.patch.weight x*R x) :=
    weighted_three_sum S.patch.weight (F e.1) (F (e.1+step e.2)) R 3
  rw [he] at hh
  have hs := weighted_strip_energy G f S.patch hsize U (S.ratio.embed e.1) i e.2
  change (∑ x : S.patch.Points,S.patch.weight x*R x) ≤ _ at hs
  change connectorGradient G S U r e i ≤ _ at hh
  calc
    _ ≤ 3*(frameGradient G S U r e.1 i+frameGradient G S U r (e.1+step e.2) i)+
      3*(∑ x : S.patch.Points,S.patch.weight x*R x) := hh
    _ ≤ 3*(frameGradient G S U r e.1 i+frameGradient G S U r (e.1+step e.2) i)+
      3*(2/(S.patch.L.val : ℝ)^2*energy U) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _
    _ = _ := by ring

omit n in
theorem frameFourth_le_square (U : Config G f) (r : S.SitesChoice) (z : Site c) (i : Axis) :
    frameFourth G S U r z i ≤
      4*frameSquare G S.patch (expandAt (S.ratio.embed z) U) (S.frames U r z) := by
  classical
  unfold frameFourth frameSquare
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x.val+step i ∈ S.patch.sites
  · simp only [dif_pos hx]
    have hs := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j : Axis => if hj : x.val+step j ∈ S.patch.sites then
        G.chord (S.frames U r z x*expandAt (S.ratio.embed z) U (x.val,j)*
          (S.frames U r z ⟨x.val+step j,hj⟩)⁻¹)^2 else 0)
      (by intro j _; split_ifs <;> positivity) (Finset.mem_univ i)
    simp only [dif_pos hx] at hs
    have hq := G.chord_le_two (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)
    have hn := G.chord_nonneg (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)
    have h2 : G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^2 ≤ 4 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2
      (sq_nonneg (G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)))
    change G.chord (framedLink G S U r z x ⟨x.val+step i,hx⟩ i)^2 ≤ _ at hs
    nlinarith
  · simp only [dif_neg hx]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity

omit n in
theorem likelihood_fallback_fourth (U : Config G f) (t : S.Choices)
    (ht : S.likelihood U t≠0) (z : Site c) (i : Axis)
    (hb : ¬ S.patch.usesMin S.kernel (expandAt (S.ratio.embed z) U)) :
    frameFourth G S U t.1 z i ≤
      8*(S.kernel.axial_factor*(2*S.patch.radius+1)*S.patch.facesum (expandAt (S.ratio.embed z) U)) := by
  have hh := frameFourth_le_square G S U t.1 z i
  have hs := likelihood_fallback_square G S U t ht z hb
  linarith

end UnifiedTheory.Clay.YangMills.ExternalWeightedConnectorGradient
