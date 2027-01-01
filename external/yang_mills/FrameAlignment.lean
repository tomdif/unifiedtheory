import YM.RG.Patch
import FiniteFrameAlignment

/- Quantitative control of the actual minimizing frame in the pinned patch
construction. This file is checked in the separate Lean 4.32 environment.
It supplies no fine-law probability estimate or correlation decay. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalFrameAlignment
open YM YM.RG YM.RG.Patch YM.Wilson Finset

variable (G : Gauge)

def distance (a b : G.El) : ℝ := G.chord (a*b⁻¹)

theorem distance_nonneg (a b : G.El) : 0 ≤ distance G a b := G.chord_nonneg _

theorem distance_symm (a b : G.El) : distance G a b = distance G b a := by
  unfold distance
  rw [show b*a⁻¹ = (a*b⁻¹)⁻¹ by group, G.chord_inv]

theorem distance_triangle (a b c : G.El) :
    distance G a c ≤ distance G a b + distance G b c := by
  unfold distance
  have he : (a*b⁻¹)*(b*c⁻¹) = a*c⁻¹ := by group
  simpa only [he] using G.chord_triangle (a*b⁻¹) (b*c⁻¹)

theorem distance_sq_triangle (a b c : G.El) :
    distance G a c^2 ≤ 2*distance G a b^2 + 2*distance G b c^2 := by
  have h := distance_triangle G a b c
  have ha := distance_nonneg G a c
  have hb := distance_nonneg G a b
  have hc := distance_nonneg G b c
  nlinarith [sq_nonneg (distance G a b-distance G b c)]

theorem transport_compare (a b t : G.El) (δ : ℝ) (hδ : 0 ≤ δ) (ht : G.chord t ≤ δ) :
    distance G (a*t) b^2 ≤ 2*distance G a b^2 + 2*δ^2 ∧
    distance G a b^2 ≤ 2*distance G (a*t) b^2 + 2*δ^2 := by
  have h1 : distance G (a*t) b ≤ G.chord t + distance G a b := by
    have h := G.chord_triangle (a*t*a⁻¹) (a*b⁻¹)
    rw [G.chord_conj] at h
    have he : (a*t*a⁻¹)*(a*b⁻¹) = a*t*b⁻¹ := by group
    simpa only [distance, he] using h
  have h2 : distance G a b ≤ distance G (a*t) b + G.chord t := by
    have h := G.chord_triangle (a*t*b⁻¹) (b*t⁻¹*b⁻¹)
    rw [G.chord_conj, G.chord_inv] at h
    have he : (a*t*b⁻¹)*(b*t⁻¹*b⁻¹) = a*b⁻¹ := by group
    rw [he] at h
    exact h
  have hn := G.chord_nonneg t
  have ha := distance_nonneg G a b
  have hb := distance_nonneg G (a*t) b
  constructor
  · nlinarith [sq_nonneg (distance G a b-δ)]
  · nlinarith [sq_nonneg (distance G (a*t) b-δ)]

section Average
variable {K : Type*} [Fintype K] [Nonempty K]

theorem average_const (c : ℝ) : average (fun _ : K => c) = c := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  simp [average, hn]

theorem average_mono {f g : K → ℝ} (h : ∀ k, f k ≤ g k) : average f ≤ average g := by
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => h k)) (by positivity)

omit [Nonempty K] in
theorem average_add (f g : K → ℝ) :
    average (fun k => f k+g k) = average f+average g := by simp [average, sum_add_distrib, mul_add]

omit [Nonempty K] in
theorem average_mul (c : ℝ) (f : K → ℝ) :
    average (fun k => c*f k) = c*average f := by simp [average, ← mul_sum]; ring
end Average

section FiniteEnergy
variable {I K : Type*} [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

def pairEnergy (T : I → I → K → G.El) (h : I → G.El) (x y : I) : ℝ :=
  average (fun k => distance G (h x*T x y k) (h y)^2)

def energy (T : I → I → K → G.El) (h : I → G.El) : ℝ := ∑ x, ∑ y, pairEnergy G T h x y

omit [Fintype I] [Nonempty I] in
theorem pairEnergy_nonneg (T : I → I → K → G.El) (h : I → G.El) (x y : I) :
    0 ≤ pairEnergy G T h x y := by
  unfold pairEnergy average
  positivity

omit [Fintype I] [Nonempty I] [Nonempty K] in
theorem pairEnergy_diag (T : I → I → K → G.El) (hT : ∀ x k, T x x k=1)
    (h : I → G.El) (x : I) : pairEnergy G T h x x = 0 := by
  simp [pairEnergy, distance, hT, average]

omit [Fintype I] [Nonempty I] in
theorem pair_compare (T : I → I → K → G.El) (h : I → G.El)
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ∀ x y k, G.chord (T x y k) ≤ δ) (x y : I) :
    pairEnergy G T h x y ≤ 2*distance G (h x) (h y)^2+2*δ^2 ∧
    distance G (h x) (h y)^2 ≤ 2*pairEnergy G T h x y+2*δ^2 := by
  constructor
  · have h := average_mono (fun k => (transport_compare G (h x) (h y) (T x y k) δ hδ (hT x y k)).1)
    simpa only [pairEnergy, average_const] using h
  · have h := average_mono (fun k => (transport_compare G (h x) (h y) (T x y k) δ hδ (hT x y k)).2)
    simpa only [pairEnergy, average_const, average_add, average_mul] using h

omit G [Nonempty I] [Fintype K] [Nonempty K] in
theorem array_row_change (A B : I → I → ℝ) (x : I)
    (hoff : ∀ i j, i ≠ x → j ≠ x → B i j=A i j) (hdiag : B x x=A x x) :
    (∑ i, ∑ j, B i j) + (∑ j, (A x j+A j x)) =
      (∑ i, ∑ j, A i j) + (∑ j, (B x j+B j x)) := by
  classical
  have hid (i j : I) : B i j-A i j =
      (if i=x then B x j-A x j else 0) + (if j=x then B i x-A i x else 0) := by
    by_cases hi : i=x <;> by_cases hj : j=x <;> simp [hi,hj,hdiag,hoff]
  have hs : (∑ i, ∑ j, (B i j-A i j)) =
      (∑ j, (B x j-A x j))+(∑ j, (B j x-A j x)) := by
    calc
      _ = ∑ i, ∑ j, ((if i=x then B x j-A x j else 0) +
          (if j=x then B i x-A i x else 0)) :=
        sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hid i j))
      _ = _ := by simp [sum_add_distrib]
  simp only [sum_sub_distrib, sum_add_distrib] at hs ⊢
  linarith

omit [Nonempty I] in
theorem local_comparison (T : I → I → K → G.El) (h : I → G.El)
    (hdiag : ∀ x k, T x x k=1) (hmin : ∀ v, energy G T h ≤ energy G T v)
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ∀ x y k, G.chord (T x y k) ≤ δ) (x z : I) :
    (∑ y, (pairEnergy G T h x y+pairEnergy G T h y x)) ≤
      4*(∑ y, distance G (h z) (h y)^2)+4*(Fintype.card I : ℝ)*δ^2 := by
  classical
  let v := Function.update h x (h z)
  have he := array_row_change (pairEnergy G T h) (pairEnergy G T v) x
    (by intro i j hi hj; simp only [pairEnergy, v, Function.update_of_ne hi, Function.update_of_ne hj])
    (by simp only [pairEnergy_diag G T hdiag])
  have hm := hmin v
  unfold energy at hm
  have hrow : (∑ y, (pairEnergy G T h x y+pairEnergy G T h y x)) ≤
      ∑ y, (pairEnergy G T v x y+pairEnergy G T v y x) := by linarith
  have hp (y : I) : pairEnergy G T v x y+pairEnergy G T v y x ≤
      4*distance G (h z) (h y)^2+4*δ^2 := by
    by_cases hy : y=x
    · subst y
      simp only [pairEnergy_diag G T hdiag, zero_add]
      positivity
    have h1 := (pair_compare G T v δ hδ hT x y).1
    have h2 := (pair_compare G T v δ hδ hT y x).1
    simp only [v, Function.update_self, Function.update_of_ne hy] at h1 h2
    rw [distance_symm G (h y) (h z)] at h2
    linarith
  apply hrow.trans
  have hs := sum_le_sum (s := univ) (fun y _ => hp y)
  simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_assoc] using hs

/-- Global minimizing frames are uniformly close to each other point in the
reference gauge. All constants are independent of both finite cardinalities. -/
theorem minimizing_diameter (T : I → I → K → G.El) (h : I → G.El)
    (hdiag : ∀ x k, T x x k=1) (hmin : ∀ v, energy G T h ≤ energy G T v)
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ∀ x y k, G.chord (T x y k) ≤ δ) (x z : I) :
    distance G (h x) (h z) ≤ 10*δ := by
  have he : energy G T h ≤ (Fintype.card I : ℝ)^2*δ^2 := by
    apply (hmin (fun _ => 1)).trans
    have hp (i j : I) : pairEnergy G T (fun _ => 1) i j ≤ δ^2 := by
      have hh := average_mono (fun k => sq_le_sq₀ (G.chord_nonneg _) hδ |>.mpr (hT i j k))
      simpa only [pairEnergy, distance, one_mul, inv_one, mul_one, average_const] using hh
    have hs := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hp i j))
    simpa only [energy, sum_const, card_univ, nsmul_eq_mul, pow_two, mul_assoc] using hs
  have hh := FiniteFrameAlignment.diameter_bound (pairEnergy G T h)
    (fun i j => distance G (h i) (h j)^2) (δ^2)
    (fun i j => congrArg (fun t : ℝ => t^2) (distance_symm G (h i) (h j)))
    (fun i j k => distance_sq_triangle G (h i) (h j) (h k))
    (fun i j => (pair_compare G T h δ hδ hT i j).2) he
    (local_comparison G T h hdiag hmin δ hδ hT) x z
  nlinarith [distance_nonneg G (h x) (h z), sq_nonneg δ]

end FiniteEnergy
section PatchApplication
variable (P : Patch) (U : CoverConfig G)

/-- Constant left translation only conjugates each transport. -/
theorem score_left (h : P.Frame G) (s : G.El) :
    P.score U (fun x => s*h x) = P.score U h := by
  unfold score
  apply congrArg average
  funext x
  apply congrArg average
  funext y
  apply congrArg average
  funext l
  unfold via
  rw [show s*h x*Lattice.travel U x.val (Lattice.route x.val y.val l)*(s*h y)⁻¹ =
    s*(h x*Lattice.travel U x.val (Lattice.route x.val y.val l)*(h y)⁻¹)*s⁻¹ by group]
  exact G.price_conj s _

/-- The center constraint does not restrict the minimum value. -/
theorem minimizing_global (h : P.Frame G) (hm : P.minimizing U h) (v : P.Frame G) :
    P.score U h ≤ P.score U v := by
  have hh := hm.2 (fun x => (v P.center)⁻¹*v x) (by simp)
  simpa only [score_left] using hh

/-- Recentered squared-chord energy is the original price score times a
strictly positive normalization. -/
theorem energy_score (a v : P.Frame G) :
    energy G (P.via a U) v =
      2*(Fintype.card P.Points : ℝ)^2 * P.score U (fun x => v x*a x) := by
  have hp (x y : P.Points) : pairEnergy G (P.via a U) v x y =
      2*average (fun l => G.price (P.via (fun x => v x*a x) U x y l)) := by
    unfold pairEnergy
    rw [← average_mul]
    congr 1
    funext l
    unfold distance via
    rw [show v x*(a x*Lattice.travel U x.val (Lattice.route x.val y.val l)*(a y)⁻¹)*(v y)⁻¹ =
      (v x*a x)*Lattice.travel U x.val (Lattice.route x.val y.val l)*(v y*a y)⁻¹ by group]
    exact G.chord_price _
  unfold energy
  simp_rw [hp]
  let b (x y : P.Points) := average (fun l => G.price (P.via (fun x => v x*a x) U x y l))
  let N : ℝ := Fintype.card P.Points
  have hn : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast Fintype.card_ne_zero (α := P.Points)
  change (∑ x, ∑ y, 2*b x y) = 2*N^2*(N⁻¹*∑ x, N⁻¹*∑ y, b x y)
  simp only [← mul_sum]
  field_simp [hn]

/-- Every actual minimizing frame is uniformly close to any center-rooted
axial frame on the upstream small branch. No branch uniqueness is assumed. -/
theorem minimizing_axial_bound (C : KernelChoices) (h : P.Frame G)
    (hm : P.minimizing U h) (hsmall : P.usesMin C U)
    (l : Lattice.Order) (x : P.Points) :
    G.chord (h x*(P.axial U (P.center,l) x)⁻¹) ≤ 10*C.frame_cut := by
  let a : P.Frame G := P.axial U (P.center,l)
  let v : P.Frame G := fun y => h y*(a y)⁻¹
  have ha : a P.center = 1 := by
    simp [a, axial, Lattice.route_same, Lattice.travel]
  have hv : v P.center = 1 := by simp [v, hm.1, ha]
  have hdiag (y : P.Points) (k : Lattice.Order) : P.via a U y y k = 1 := by
    simp [via, Lattice.route_same, Lattice.travel]
  have hmin (w : P.Frame G) : energy G (P.via a U) v ≤ energy G (P.via a U) w := by
    rw [energy_score, energy_score]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [v, inv_mul_cancel_right] using
      minimizing_global G P U h hm (fun y => w y*a y)
  have hh := minimizing_diameter G (P.via a U) v hdiag hmin C.frame_cut
    C.frame_cut_pos.le (fun y z k => (hsmall l k y z).le) x P.center
  simpa only [distance, hv, inv_one, mul_one, v] using hh

/-- The classically selected frame inherits the uniform quantitative bound. -/
theorem selected_axial_bound (C : KernelChoices) (hsmall : P.usesMin C U)
    (l : Lattice.Order) (x : P.Points) :
    G.chord (P.selected U x*(P.axial U (P.center,l) x)⁻¹) ≤ 10*C.frame_cut :=
  minimizing_axial_bound G P U C (P.selected U) (P.min_exists U).choose_spec hsmall l x

/-- The bound applies to the actual frame branch, independently of its tag. -/
theorem frame_axial_bound (C : KernelChoices) (hsmall : P.usesMin C U)
    (t : P.FrameTag) (l : Lattice.Order) (x : P.Points) :
    G.chord (P.frame C U t x*(P.axial U (P.center,l) x)⁻¹) ≤ 10*C.frame_cut := by
  simpa only [frame, if_pos hsmall] using selected_axial_bound G P U C hsmall l x

end PatchApplication
end UnifiedTheory.Clay.YangMills.ExternalFrameAlignment
