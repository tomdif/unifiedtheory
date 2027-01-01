import FrameTransportControl

/- A finite noncommutative filling estimate for actual cover-lattice walks.
The filling is chosen from the walk, before the gauge configuration. This is
geometric control of loop errors; no correlation decay is inferred. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalRoutePlaquetteControl
open YM YM.Lattice YM.Wilson
open ExternalFrameAlignment ExternalPredictorAlignment

def projection (a : Step) (x : Cover) : ℤ := if a.neg then -(x a.dir) else x a.dir

theorem projection_add (a : Step) (x y : Cover) :
    projection a (x+y) = projection a x + projection a y := by
  cases h : a.neg <;> simp [projection, h, add_comm]

theorem projection_vec (a : Step) : projection a a.vec = 1 := by
  cases h : a.neg <;> simp [projection, Step.vec, h]

theorem projection_nonneg (a b : Step) (h : b ≠ a.rev) : 0 ≤ projection a b.vec := by
  by_cases hd : b.dir = a.dir
  · have hb : b = a := by
      rcases a with ⟨i,an⟩
      rcases b with ⟨j,bn⟩
      dsimp only at hd
      subst j
      cases an <;> cases bn <;> simp_all [Step.rev]
    rw [hb, projection_vec]
    norm_num
  · have hv : (b.vec : Cover) a.dir = 0 := by
      cases hneg : b.neg <;> simp [Step.vec, hneg, step_apply, Ne.symm hd]
    simp [projection, hv]

theorem stop_projection (a : Step) (w : Walk) (h : a.rev ∉ w) (x : Cover) :
    projection a x ≤ projection a (stop x w) := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons b w ih =>
    have hb : b ≠ a.rev := by intro he; apply h; simp [he]
    have hw : a.rev ∉ w := by intro hm; apply h; exact List.mem_cons_of_mem b hm
    have hm : projection a x ≤ projection a (x+b.vec) := by
      rw [projection_add]
      linarith [projection_nonneg a b hb]
    exact hm.trans (ih hw (x+b.vec))

/-- A nonempty closed walk contains the inverse of its first step. -/
theorem opposite_mem (a : Step) (w : Walk) (x : Cover) (hc : stop x (a::w) = x) :
    a.rev ∈ w := by
  by_contra hn
  have hm := stop_projection a w hn (x+a.vec)
  change projection a (x+a.vec) ≤ projection a (stop x (a::w)) at hm
  rw [hc, projection_add, projection_vec] at hm
  linarith

theorem stop_shift (x y : Cover) (w : Walk) : stop (x+y) w = stop x w+y := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [stop]
    rw [show x+y+a.vec = (x+a.vec)+y by abel, ih]

theorem stop_cancel_across (x : Cover) (a : Step) (p q : Walk) :
    stop x (a::(p++a.rev::q)) = stop x (p++q) := by
  simp only [stop, stop_append, stop_shift, Step.vec_rev, add_neg_cancel_right]

variable (G : Gauge)

def faceCost (U : CoverConfig G) (F : List (Face ℤ)) : ℝ :=
  (F.map (fun p => G.chord (faceValue U p))).sum

theorem faceCost_nonneg (U : CoverConfig G) (F : List (Face ℤ)) : 0 ≤ faceCost G U F := by
  induction F with
  | nil => simp [faceCost]
  | cons p F ih =>
    simpa only [faceCost, List.map_cons, List.sum_cons] using
      (add_nonneg (G.chord_nonneg (faceValue U p)) ih)

theorem swap_distance (U : CoverConfig G) (x : Cover) (a b : Step) :
    distance G (travel U x [a,b]) (travel U x [b,a]) =
      G.chord (travel U x (oriented a b)) := by
  have hs : stop x [a,b] = stop x [b,a] := by simp only [stop]; abel
  have hw : oriented a b = [a,b] ++ reverse [b,a] := by simp [oriented, reverse]
  rw [hw, travel_append, hs, travel_reverse]
  rfl

theorem swap_tail_distance (U : CoverConfig G) (x : Cover) (a b : Step) (q : Walk) :
    distance G (travel U x (a::b::q)) (travel U x (b::a::q)) =
      G.chord (travel U x (oriented a b)) := by
  have hs : stop x [a,b] = stop x [b,a] := by simp only [stop]; abel
  change distance G (travel U x ([a,b]++q)) (travel U x ([b,a]++q)) = _
  rw [travel_append, travel_append, hs, distance_right, swap_distance]

theorem oriented_self (U : CoverConfig G) (x : Cover) (a : Step) :
    travel U x (oriented a a) = 1 := by
  have hw : oriented a a = [a,a] ++ reverse [a,a] := by simp [oriented, reverse]
  rw [hw, travel_append, travel_reverse, mul_inv_cancel]

/-- One swap costs at most one genuine positive-axis plaquette. Degenerate
same-axis squares cost zero. The chosen face is independent of U. -/
theorem swap_fill (x : Cover) (a b : Step) :
    ∃ F : List (Face ℤ), F.length ≤ 1 ∧ ∀ U : CoverConfig G,
      G.chord (travel U x (oriented a b)) ≤ faceCost G U F := by
  have hshift (U : CoverConfig G) := price_shift_pos G.chord U G.chord_inv
    (fun k g => G.chord_conj g k) a b x
  by_cases hd : a.dir = b.dir
  · refine ⟨[], by simp, fun U => ?_⟩
    rw [hshift U, hd]
    change G.chord (travel U (atFace x a b) (oriented (posDir b.dir) (posDir b.dir))) ≤ _
    rw [oriented_self, G.chord_one]
    simp [faceCost]
  · rcases lt_or_gt_of_ne hd with hab | hba
    · let p : Face ℤ := (atFace x a b, ⟨(a.dir,b.dir),hab⟩)
      refine ⟨[p], by simp, fun U => ?_⟩
      simpa only [faceCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, faceValue, p] using (hshift U).le
    · let p : Face ℤ := (atFace x a b, ⟨(b.dir,a.dir),hba⟩)
      refine ⟨[p], by simp, fun U => ?_⟩
      rw [hshift U]
      change G.chord (travel U (atFace x a b) (oriented (posDir a.dir) (posDir b.dir))) ≤ _
      rw [oriented_swap, G.chord_inv]
      simp only [faceCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, faceValue, p]
      rfl

/-- Move one step across a prefix, retaining a configuration-independent list
of at most one plaquette per swap. -/
theorem move_fill (x : Cover) (a : Step) (p q : Walk) :
    ∃ F : List (Face ℤ), F.length ≤ p.length ∧ ∀ U : CoverConfig G,
      distance G (travel U x (a::(p++q))) (travel U x (p++a::q)) ≤ faceCost G U F := by
  induction p generalizing x with
  | nil =>
    refine ⟨[], by simp, fun U => ?_⟩
    simp [distance, faceCost]
  | cons b p ih =>
    obtain ⟨F,hF,hcost⟩ := swap_fill G x a b
    obtain ⟨H,hH,hrest⟩ := ih (x+b.vec)
    refine ⟨F++H, by simp only [List.length_append, List.length_cons]; omega, fun U => ?_⟩
    have h1 := hcost U
    rw [← swap_tail_distance G U x a b (p++q)] at h1
    have h2 : distance G (travel U x (b::a::(p++q))) (travel U x (b::(p++a::q))) ≤
        faceCost G U H := by
      simp only [travel, distance_left]
      exact hrest U
    have ht := distance_triangle G (travel U x (a::b::(p++q)))
      (travel U x (b::a::(p++q))) (travel U x (b::(p++a::q)))
    simp only [List.cons_append, faceCost, List.map_append, List.sum_append] at *
    linarith

theorem travel_cancel (U : CoverConfig G) (x : Cover) (a : Step) (p q : Walk) :
    travel U x (p++a::a.rev::q) = travel U x (p++q) := by
  rw [travel_append, travel_append]
  simp only [travel, Step.read_rev, Step.vec_rev, add_neg_cancel_right]
  group

/-- Every closed cover walk admits a filling with at most length squared
plaquettes. The same filling bounds every configuration, including every
periodic pullback of every lattice size. -/
theorem closed_fill (x : Cover) (w : Walk) (hc : stop x w = x) :
    ∃ F : List (Face ℤ), F.length ≤ w.length^2 ∧ ∀ U : CoverConfig G,
      G.chord (travel U x w) ≤ faceCost G U F := by
  have main : ∀ n : ℕ, ∀ w : Walk, w.length ≤ n → ∀ x : Cover, stop x w = x →
      ∃ F : List (Face ℤ), F.length ≤ w.length^2 ∧ ∀ U : CoverConfig G,
        G.chord (travel U x w) ≤ faceCost G U F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn x hclosed
      cases w with
      | nil => exact ⟨[], by simp, fun U => by simp [travel, faceCost]⟩
      | cons a w =>
        obtain ⟨p,q,hpq⟩ := List.mem_iff_append.mp (opposite_mem a w x hclosed)
        subst w
        have hshort : (p++q).length < n := by
          simp only [List.length_cons, List.length_append] at hn ⊢
          omega
        have hclosed' : stop x (p++q) = x := by
          rw [← stop_cancel_across x a p q]
          exact hclosed
        obtain ⟨F,hF,hcost⟩ := move_fill G x a p (a.rev::q)
        obtain ⟨H,hH,hrest⟩ := ih (p++q).length hshort (p++q) le_rfl x hclosed'
        refine ⟨F++H, ?_, fun U => ?_⟩
        · simp only [List.length_append, List.length_cons] at hH ⊢
          have he : (p.length+(q.length+1)+1)^2 =
              (p.length+q.length)^2+4*(p.length+q.length)+4 := by ring
          rw [he]
          omega
        · have h1 := hcost U
          rw [travel_cancel] at h1
          have h2 := hrest U
          have ht := distance_triangle G (travel U x (a::(p++a.rev::q)))
            (travel U x (p++q)) 1
          simp only [distance, inv_one, mul_one] at ht
          change G.chord (travel U x (a::(p++a.rev::q)) * (travel U x (p++q))⁻¹) ≤ _ at h1
          simp only [faceCost, List.map_append, List.sum_append]
          change G.chord (travel U x (a::(p++a.rev::q))) ≤ faceCost G U F + faceCost G U H
          exact ht.trans (add_le_add h1 h2)
  exact main w.length w le_rfl x hc

def squaredFaceCost (U : CoverConfig G) (F : List (Face ℤ)) : ℝ :=
  (F.map (fun p => G.chord (faceValue U p)^2)).sum

omit G in
private theorem list_sum_as_fin {A : Type*} (L : List A) (f : A → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.val] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

theorem squaredFaceCost_nonneg (U : CoverConfig G) (F : List (Face ℤ)) :
    0 ≤ squaredFaceCost G U F := by
  rw [squaredFaceCost, list_sum_as_fin]
  positivity

@[fun_prop] theorem squaredFaceCost_continuous (F : List (Face ℤ)) :
    Continuous (fun U : CoverConfig G => squaredFaceCost G U F) := by
  simp only [squaredFaceCost, list_sum_as_fin, faceValue]
  fun_prop

theorem faceCost_squared_le (U : CoverConfig G) (F : List (Face ℤ)) :
    faceCost G U F^2 ≤ (F.length : ℝ)*squaredFaceCost G U F := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin F.length => (1 : ℝ))
    (fun i => G.chord (faceValue U F[i.val]))
  simpa only [faceCost, squaredFaceCost, list_sum_as_fin, one_mul, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hh

theorem closed_squared_fill (x : Cover) (w : Walk) (hc : stop x w = x) :
    ∃ F : List (Face ℤ), F.length ≤ w.length^2 ∧ ∀ U : CoverConfig G,
      G.chord (travel U x w)^2 ≤ (w.length : ℝ)^2*squaredFaceCost G U F := by
  obtain ⟨F,hF,hcost⟩ := closed_fill G x w hc
  refine ⟨F,hF,fun U => ?_⟩
  have hsq := (sq_le_sq₀ (G.chord_nonneg _) (faceCost_nonneg G U F)).mpr (hcost U)
  have hn : (F.length : ℝ) ≤ (w.length : ℝ)^2 := by exact_mod_cast hF
  exact hsq.trans ((faceCost_squared_le G U F).trans
    (mul_le_mul_of_nonneg_right hn (squaredFaceCost_nonneg G U F)))

section Moments
open MeasureTheory
variable (n : Side) (β : ℝ) (b : Site n)

theorem squaredFaceCost_torus_integrable (F : List (Face ℤ)) :
    Integrable (fun U : Config G n => squaredFaceCost G (expandAt b U) F) (law G n β) := by
  apply YM.Wilson.continuous_integrable β
  apply (squaredFaceCost_continuous G F).comp
  unfold expandAt
  fun_prop

/-- The cover filling is pushed to the actual torus. Its list may revisit a
plaquette; multiplicities are retained. -/
theorem squaredFaceCost_moment (F : List (Face ℤ)) (M : ℝ)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂law G n β) ≤ M) :
    (∫ U, squaredFaceCost G (expandAt b U) F ∂law G n β) ≤ (F.length : ℝ)*M := by
  induction F with
  | nil => simp [squaredFaceCost]
  | cons p F ih =>
    have hi : Integrable (fun U : Config G n => G.chord (faceValue (expandAt b U) p)^2)
        (law G n β) := by
      apply YM.Wilson.continuous_integrable β
      unfold faceValue expandAt
      fun_prop
    have hp : (∫ U : Config G n, G.chord (faceValue (expandAt b U) p)^2 ∂law G n β) ≤ M := by
      simpa only [faceValue, travel_at] using hM (wrap n p.1+b,p.2)
    change (∫ U : Config G n, G.chord (faceValue (expandAt b U) p)^2 +
      squaredFaceCost G (expandAt b U) F ∂law G n β) ≤ ((F.length+1 : ℕ) : ℝ)*M
    rw [integral_add hi (squaredFaceCost_torus_integrable G n β b F)]
    push_cast
    linarith

/-- A finite loop's second moment is bounded by length to the fourth power
times a common plaquette second-moment bound. The filling is uniform in the
lattice period and coupling; the moment premise must still be established. -/
theorem wilson_closed_loop_moment (x : Cover) (w : Walk) (hc : stop x w = x)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂law G n β) ≤ M) :
    (∫ U, G.chord (travel (expandAt b U) x w)^2 ∂law G n β) ≤ (w.length : ℝ)^4*M := by
  obtain ⟨F,hF,hbound⟩ := closed_squared_fill G x w hc
  have hi : Integrable (fun U : Config G n => G.chord (travel (expandAt b U) x w)^2)
      (law G n β) := by
    apply YM.Wilson.continuous_integrable β
    unfold expandAt
    fun_prop
  have hh := integral_mono hi ((squaredFaceCost_torus_integrable G n β b F).const_mul
    ((w.length : ℝ)^2)) (fun U => hbound (expandAt b U))
  rw [integral_const_mul] at hh
  have hm := squaredFaceCost_moment G n β b F M hM
  have hn : (F.length : ℝ) ≤ (w.length : ℝ)^2 := by exact_mod_cast hF
  calc
    _ ≤ (w.length : ℝ)^2*(∫ U, squaredFaceCost G (expandAt b U) F ∂law G n β) := hh
    _ ≤ (w.length : ℝ)^2*((F.length : ℝ)*M) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ ≤ (w.length : ℝ)^2*((w.length : ℝ)^2*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hM0) (sq_nonneg _)
    _ = _ := by ring
end Moments

section Routes
open YM.RG YM.RG.Patch ExternalFrameTransportControl MeasureTheory
variable (P : Patch)

omit G in
def routeLoop (l k : Lattice.Order) (x y : P.Points) : Walk :=
  route P.center.val x.val l ++ route x.val y.val k ++ reverse (route P.center.val y.val l)

omit G in
theorem routeLoop_closed (l k : Lattice.Order) (x y : P.Points) :
    stop P.center.val (routeLoop P l k x y) = P.center.val := by
  simp only [routeLoop, stop_append, route_end]
  simpa only [route_end] using reverse_stop (route P.center.val y.val l) P.center.val

theorem routeLoop_value (U : CoverConfig G) (l k : Lattice.Order) (x y : P.Points) :
    travel U P.center.val (routeLoop P l k x y) =
      P.via (P.axial U (P.center,l)) U x y k := by
  have hr := travel_reverse (route P.center.val y.val l) U P.center.val
  simp only [route_end] at hr
  simp only [routeLoop, travel_append, stop_append, route_end, hr, via, axial, mul_assoc]

omit G in
theorem axisRoute_length_le (x y : Cover) (L : List Axis) (B : ℕ)
    (hb : ∀ i, (y i-x i).natAbs ≤ B) : (axisRoute x y L).length ≤ L.length*B := by
  induction L with
  | nil => simp [axisRoute]
  | cons a L ih =>
    change (straight a (y a-x a) ++ axisRoute x y L).length ≤ (L.length+1)*B
    simp only [List.length_append, straight, List.length_replicate]
    nlinarith [hb a]

omit G in
theorem patch_route_length (x y : P.Points) (l : Lattice.Order) :
    (route x.val y.val l).length ≤ 8*P.radius := by
  have hx := box_test.mp x.property
  have hy := box_test.mp y.property
  have hb (i : Axis) : (y.val i-x.val i).natAbs ≤ 2*P.radius := by
    have hx1 := hx.1 i
    have hx2 := hx.2 i
    have hy1 := hy.1 i
    have hy2 := hy.2 i
    omega
  have hh := axisRoute_length_le x.val y.val (allAxes l) (2*P.radius) hb
  simpa only [route, allAxes, List.length_map, List.length_finRange, show 4*(2*P.radius) =
    8*P.radius by omega] using hh

omit G in
theorem routeLoop_length (l k : Lattice.Order) (x y : P.Points) :
    (routeLoop P l k x y).length ≤ 24*P.radius := by
  have h1 := patch_route_length P P.center x l
  have h2 := patch_route_length P x y k
  have h3 := patch_route_length P P.center y l
  simp only [routeLoop, List.length_append, reverse, List.length_map, List.length_reverse]
  omega

omit G in
def routeGeometry (l : Lattice.Order) : ℝ :=
  ∑ x : P.Points, ∑ y : P.Points, ∑ k : Lattice.Order, ((routeLoop P l k x y).length : ℝ)^4

omit G in
theorem routeGeometry_nonneg (l : Lattice.Order) : 0 ≤ routeGeometry P l := by
  unfold routeGeometry
  positivity

omit G in
/-- Explicit patch-size cost. It does not depend on the fine lattice period. -/
theorem routeGeometry_le (l : Lattice.Order) :
    routeGeometry P l ≤ 24*(Fintype.card P.Points : ℝ)^2*(24*(P.radius : ℝ))^4 := by
  have horder : Fintype.card Lattice.Order = 24 := by
    norm_num [Lattice.Order, Axis, Fintype.card_perm]
  have hp (x y : P.Points) (k : Lattice.Order) :
      ((routeLoop P l k x y).length : ℝ)^4 ≤ (24*(P.radius : ℝ))^4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast routeLoop_length P l k x y
  calc
    _ ≤ ∑ _x : P.Points, ∑ _y : P.Points, ∑ _k : Lattice.Order, (24*(P.radius : ℝ))^4 :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => Finset.sum_le_sum
        (fun k _ => hp x y k)))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, horder, Nat.cast_ofNat]
      ring

theorem wilson_route_energy_moment (n : Side) (β : ℝ) (b : Site n) (l : Lattice.Order)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂law G n β) ≤ M) :
    (∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) ≤ routeGeometry P l*M := by
  let f := fun (x y : P.Points) (k : Lattice.Order) (U : Config G n) =>
    G.chord (P.via (P.axial (expandAt b U) (P.center,l)) (expandAt b U) x y k)^2
  have hi (x y : P.Points) (k : Lattice.Order) : Integrable (f x y k) (law G n β) := by
    apply YM.Wilson.continuous_integrable β
    unfold f via axial expandAt
    fun_prop
  have he : (∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) =
      ∑ x : P.Points, ∑ y : P.Points, ∑ k : Lattice.Order, ∫ U, f x y k U ∂law G n β := by
    change (∫ U, ∑ x, ∑ y, ∑ k, f x y k U ∂law G n β) = _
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
  have hh := wilson_closed_loop_moment G n β b P.center.val (routeLoop P l k x y)
    (routeLoop_closed P l k x y) M hM0 hM
  simpa only [routeLoop_value, f] using hh

/-- All actual frame tags and points are controlled by plaquette moments,
with the geometry factor displayed rather than hidden in a constant. -/
theorem wilson_frame_tail_of_plaquettes (n : Side) (β : ℝ) (b : Site n) (C : KernelChoices)
    (l : Lattice.Order) (r : ℝ) (hr : 0 < r) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per n), (∫ U, G.chord (faceValue U p)^2 ∂law G n β) ≤ M) :
    (law G n β).real {U | ∃ t : P.FrameTag, ∃ x : P.Points, r ≤ distance G
      (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} ≤
        (100/(r^2))*routeGeometry P l*M := by
  have hh := wilson_uniform_frame_tail G P n β b C l r hr
  have hm := mul_le_mul_of_nonneg_left (wilson_route_energy_moment G P n β b l M hM0 hM)
    (by positivity : 0 ≤ 100/(r^2))
  exact hh.trans (hm.trans_eq (by ring))

end Routes
end UnifiedTheory.Clay.YangMills.ExternalRoutePlaquetteControl
