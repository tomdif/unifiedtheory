import WeightedLoopMoment

/- Normalized translation averaging removes the block-size factor from the
raw rectangle's deterministic action bound. This does not control connector
dispersion or prove a volume-uniform exponential moment. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSmoothedRectangleAction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalConnectorLoopGeometry ExternalRoutePlaquetteControl ExternalWilsonPlaquetteMoments
open ExternalCoarsePlaquetteGeometry
open scoped Classical

theorem weight_le_small_inverse (P : Patch) (x : P.Points) :
    P.weight x ≤ (Fintype.card P.Small : ℝ)⁻¹ := by
  let a : Fin P.J := ⟨0, by have := P.order_cut; omega⟩
  let T := {i : Fin P.J // i ≠ a} → P.Small
  let F := {r : P.Rolls // P.addRoll r = x}
  let forget : F → T := fun r i => r.val i.val
  have hi : Function.Injective forget := by
    intro r s h
    apply Subtype.ext
    have hs : ∑ i, (r.val i).val = ∑ i, (s.val i).val :=
      congrArg Subtype.val (r.property.trans s.property.symm)
    have hr (i : Fin P.J) (ha : i ≠ a) : r.val i = s.val i := congrFun h ⟨i,ha⟩
    have he : ∑ i ∈ Finset.univ.erase a, (r.val i).val =
        ∑ i ∈ Finset.univ.erase a, (s.val i).val := by
      apply Finset.sum_congr rfl
      intro i ha
      rw [hr i (Finset.mem_erase.mp ha).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),he] at hs
    funext i
    by_cases ha : i = a
    · subst i; exact Subtype.ext (add_right_cancel hs)
    · exact hr i ha
  have hc : Fintype.card F ≤ Fintype.card T := Fintype.card_le_of_injective forget hi
  have ht : Fintype.card P.Rolls = Fintype.card P.Small * Fintype.card T := by
    exact (Fintype.card_congr (Equiv.funSplitAt a P.Small)).trans (Fintype.card_prod _ _)
  have hw : P.weight x = (Fintype.card F : ℝ) * (Fintype.card P.Rolls : ℝ)⁻¹ := by
    unfold Patch.weight
    rw [← Finset.sum_filter]
    simp [F,Fintype.card_subtype]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hw,ht,Nat.cast_mul,mul_inv_rev]
  calc
    _ ≤ (Fintype.card T : ℝ)*((Fintype.card T : ℝ)⁻¹*(Fintype.card P.Small : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by field_simp

theorem small_card (P : Patch) : Fintype.card P.Small = P.L.val^4 := by
  have hn : 2*(P.L.val/2)+1 = P.L.val := by
    obtain ⟨k,hk⟩ := P.odd_side
    omega
  simp only [Patch.Small,Fintype.card_coe,box,Pi.card_Icc,Int.card_Icc]
  have he : (((P.L.val/2 : ℕ) : ℤ)+1-(-((P.L.val/2 : ℕ) : ℤ))).toNat = P.L.val := by
    omega
  simp only [he,Finset.prod_const,Finset.card_univ]
  rfl

theorem weight_le_block_inverse (P : Patch) (x : P.Points) :
    P.weight x ≤ ((P.L.val : ℝ)^4)⁻¹ := by
  simpa only [small_card,Nat.cast_pow] using weight_le_small_inverse P x

variable (G : Gauge) (n : Side)

theorem face_translate_action (U : Config G n) (p : Face ℤ) :
    (∑ b : Site n, G.chord (faceValue (expandAt b U) p)^2) ≤ 2*energy U := by
  have he : (∑ b : Site n, G.price (faceValue U (wrap n p.1+b,p.2))) =
      ∑ b : Site n, G.price (faceValue U (b,p.2)) := by
    exact Fintype.sum_equiv (Equiv.addLeft (wrap n p.1)) _ _ (fun _ => rfl)
  simp only [faceValue,travel_at,G.chord_price,← Finset.mul_sum]
  change 2*(∑ b : Site n, G.price (faceValue U (wrap n p.1+b,p.2))) ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold energy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro b _
  exact Finset.single_le_sum (fun q _ => (G.price_range (faceValue U (b,q))).1) (Finset.mem_univ p.2)

theorem filling_translate_action (U : Config G n) (F : List (Face ℤ)) :
    (∑ b : Site n, squaredFaceCost G (expandAt b U) F) ≤ 2*(F.length : ℝ)*energy U := by
  induction F with
  | nil => simp [squaredFaceCost]
  | cons p F ih =>
    have hp := face_translate_action G n U p
    simp only [squaredFaceCost,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem loop_translate_action (U : Config G n) (w : Walk) (hc : stop (0 : Cover) w = 0) :
    (∑ b : Site n, G.chord (travel (expandAt b U) 0 w)^2) ≤
      2*(w.length : ℝ)^4*energy U := by
  obtain ⟨F,hF,hB⟩ := closed_squared_fill G 0 w hc
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (b : Site n) _ => hB (expandAt b U))
  rw [← Finset.mul_sum] at hs
  have hn : (F.length : ℝ) ≤ (w.length : ℝ)^2 := by exact_mod_cast hF
  calc
    _ ≤ (w.length : ℝ)^2*(∑ b : Site n, squaredFaceCost G (expandAt b U) F) := hs
    _ ≤ (w.length : ℝ)^2*(2*(F.length : ℝ)*energy U) :=
      mul_le_mul_of_nonneg_left (filling_translate_action G n U F) (sq_nonneg _)
    _ ≤ (w.length : ℝ)^2*(2*(w.length : ℝ)^2*energy U) := by
      gcongr
      exact energy_nonneg U
    _ = _ := by ring

omit G in
theorem patch_wrap_injective (P : Patch) (hsize : 2*P.radius < n.val) :
    Function.Injective (fun y : P.Points => wrap n y.val) := by
  have hc (y : P.Points) : ∀ i, -(n.val : ℤ) < 2*y.val i ∧ 2*y.val i ≤ n.val := by
    have hy := box_test.mp y.property
    intro i
    have := hy.1 i
    have := hy.2 i
    exact ⟨by omega,by omega⟩
  intro x y h
  exact Subtype.ext (wrap_injOn n (hc x) (hc y) h)

theorem rectangle_action_bound {c f : Side} (S : StepData c f)
    (hsize : 2*S.patch.radius < f.val) (U : Config G f) (q : Face (Per c)) :
    rectangleEnergy G S U q ≤ 512*energy U := by
  let w := rectangleWalk S.patch q.2
  let b := S.ratio.embed q.1
  let g : Site f → ℝ := fun z => G.chord (travel (expandAt z U) 0 w)^2
  have hi : Function.Injective (fun y : S.patch.Points => wrap f y.val+b) := by
    intro y z h
    exact patch_wrap_injective f S.patch hsize (add_right_cancel h)
  have hr (y : S.patch.Points) : G.chord (faceValue (rawBlockField G S U y) q)^2 =
      g (wrap f y.val+b) := by
    rw [raw_face_rectangle]
    simp only [g,w,b,travel_at,map_zero,zero_add]
  have hs : (∑ y : S.patch.Points, g (wrap f y.val+b)) ≤ ∑ z : Site f, g z := by
    rw [← Finset.sum_image (fun y _ z _ h => hi h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hw : rectangleEnergy G S U q ≤
      ((S.patch.L.val : ℝ)^4)⁻¹*(∑ y : S.patch.Points, g (wrap f y.val+b)) := by
    unfold rectangleEnergy
    calc
      _ ≤ ∑ y : S.patch.Points, ((S.patch.L.val : ℝ)^4)⁻¹*
          G.chord (faceValue (rawBlockField G S U y) q)^2 :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
          (weight_le_block_inverse S.patch y) (sq_nonneg _))
      _ = _ := by simp_rw [hr]; rw [← Finset.mul_sum]
  have hl := loop_translate_action G f U w (rectangle_closed S.patch q.2)
  have hL : (S.patch.L.val : ℝ) ≠ 0 := by exact_mod_cast S.patch.L.property.ne'
  calc
    _ ≤ ((S.patch.L.val : ℝ)^4)⁻¹*(∑ y : S.patch.Points, g (wrap f y.val+b)) := hw
    _ ≤ ((S.patch.L.val : ℝ)^4)⁻¹*(∑ z : Site f, g z) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ ((S.patch.L.val : ℝ)^4)⁻¹*(2*(w.length : ℝ)^4*energy U) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by
      dsimp only [w]
      rw [rectangle_length]
      push_cast
      field_simp [hL]
      ring

open ExternalPredictionLoopBound ExternalWeightedLoopMoment ExternalNoiseObservableComparison

theorem loopControl_ge_rectangle {c f : Side} (S : StepData c f)
    (U : Config G f) (r : S.SitesChoice) (q : Face (Per c)) :
    2*rectangleEnergy G S U q ≤ loopControl G S U r q := by
  have hK : 0 ≤ dispersionFactor S.kernel := (by norm_num : (0 : ℝ) ≤ 16).trans
    (dispersionFactor_ge_sixteen S.kernel)
  exact le_add_of_nonneg_right (mul_nonneg hK (faceDispersion_nonneg G S U r q))

theorem loopWeight_rectangle_lower {c f : Side} (S : StepData c f)
    (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G)
    (U : Config G f) :
    Real.exp ((4*β*S.kernel.penalty)*rectangleEnergy G S U q) ≤ loopWeight G S q β U := by
  have hp : 0 ≤ 2*β*S.kernel.penalty :=
    mul_nonneg (mul_nonneg (by norm_num) hβ) S.kernel.penalty_pos.le
  have he (t : S.Choices) : Real.exp ((4*β*S.kernel.penalty)*rectangleEnergy G S U q) ≤
      Real.exp ((2*β*S.kernel.penalty)*loopControl G S U t.1 q) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (loopControl_ge_rectangle G S U t.1 q) hp
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (he t) (S.likelihood_pos U t))
  simpa only [← Finset.sum_mul,S.chosen h,one_mul,loopWeight] using hs

theorem loopMoment_rectangle_lower {c f : Side} (S : StepData c f)
    (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (q : Face (Per c)) (β : ℝ) (hβ : 0 ≤ β) (h : S.patch.Branches S.kernel G) :
    Real.exp ((4*β*S.kernel.penalty)*(∫ U, rectangleEnergy G S U q ∂μ)) ≤
      loopMoment G S μ q β := by
  letI : IsFiniteMeasure μ := ⟨by simp⟩
  have hr : Continuous (fun U : Config G f => (4*β*S.kernel.penalty)*rectangleEnergy G S U q) :=
    (rectangleEnergy_continuous G S q).const_mul _
  have he : Continuous (fun U : Config G f => Real.exp ((4*β*S.kernel.penalty)*rectangleEnergy G S U q)) :=
    Real.continuous_exp.comp hr
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ : Config G f => Set.mem_univ _))
    ((continuous_envelope _ hr).integrable μ) ((continuous_envelope _ he).integrable μ)
  rw [integral_const_mul] at hj
  exact hj.trans (integral_mono ((continuous_envelope _ he).integrable μ)
    ((loopWeight_envelope G S q β hβ h).integrable μ)
    (loopWeight_rectangle_lower G S q β hβ h))

end UnifiedTheory.Clay.YangMills.ExternalSmoothedRectangleAction
