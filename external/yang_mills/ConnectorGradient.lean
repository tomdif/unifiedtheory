import RefinedLoopMoment

/- Exact local variation of the original connector: endpoint framed links
and the intervening one-cell-wide curvature strip. This is deterministic;
no Poincare, gauge regularity, or probability bound is assumed or proved. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalConnectorGradient
open YM YM.Lattice YM.Wilson YM.RG
open ExternalFrameAlignment ExternalPredictorAlignment ExternalWilsonConnectorMoments
open ExternalCoarsePlaquetteGeometry ExternalSmoothedRectangleAction

variable (G : Gauge)

def segment (U : CoverConfig G) (x : Cover) (i : Axis) (n : ℕ) : G.El :=
  travel U x (List.replicate n (posDir i))

theorem segment_zero (U : CoverConfig G) (x : Cover) (i : Axis) : segment G U x i 0=1 := rfl

theorem segment_succ (U : CoverConfig G) (x : Cover) (i : Axis) (n : ℕ) :
    segment G U x i (n+1)=U (x,i)*segment G U (x+step i) i n := by
  simp only [segment,List.replicate_succ,travel,Step.pos_read]
  rfl

def tile (U : CoverConfig G) (x : Cover) (i j : Axis) : G.El :=
  U (x,i)*U (x+step i,j)*(U (x+step j,i))⁻¹*(U (x,j))⁻¹

theorem tile_self (U : CoverConfig G) (x : Cover) (i : Axis) : tile G U x i i=1 := by
  unfold tile; group

theorem tile_swap (U : CoverConfig G) (x : Cover) (i j : Axis) :
    tile G U x j i=(tile G U x i j)⁻¹ := by unfold tile; group

theorem tile_face (U : CoverConfig G) (x : Cover) (i j : Axis) (h : i<j) :
    tile G U x i j=faceValue U (x,⟨(i,j),h⟩) :=
  (face_product (R:=ℤ) (K:=G.El) U (x,⟨(i,j),h⟩)).symm

def strip (U : CoverConfig G) (x : Cover) (i j : Axis) (n : ℕ) : G.El :=
  U (x,i)*segment G U (x+step i) j n*(U (x+n • step j,i))⁻¹*(segment G U x j n)⁻¹

theorem strip_zero (U : CoverConfig G) (x : Cover) (i j : Axis) : strip G U x i j 0=1 := by
  simp [strip,segment_zero]

theorem strip_succ (U : CoverConfig G) (x : Cover) (i j : Axis) (n : ℕ) :
    strip G U x i j (n+1)=tile G U x i j*
      (U (x,j)*strip G U (x+step j) i j n*(U (x,j))⁻¹) := by
  have he : x+(n+1) • step j=x+step j+n • step j := by rw [add_nsmul,one_nsmul]; abel_nf
  have hx : x+step i+step j=x+step j+step i := by abel_nf
  simp only [strip,segment_succ,tile,he,hx]
  group

theorem strip_chord (U : CoverConfig G) (x : Cover) (i j : Axis) (n : ℕ) :
    G.chord (strip G U x i j n) ≤
      ∑ k ∈ Finset.range n,G.chord (tile G U (x+k • step j) i j) := by
  induction n generalizing x with
  | zero => simp [strip_zero]
  | succ n ih =>
    have hh := G.chord_triangle (tile G U x i j)
      (U (x,j)*strip G U (x+step j) i j n*(U (x,j))⁻¹)
    rw [← strip_succ,G.chord_conj] at hh
    refine (hh.trans (add_le_add_right (ih (x+step j)) _)).trans_eq ?_
    rw [Finset.sum_range_succ']
    simp only [zero_nsmul,add_zero,add_nsmul,one_nsmul]
    rw [add_comm (G.chord (tile G U x i j))]
    apply congrArg (fun a : ℝ => a+G.chord (tile G U x i j))
    apply Finset.sum_congr rfl
    intro k _
    rw [show x+step j+k • step j=x+(k • step j+step j) by abel_nf]

theorem strip_chord_squared (U : CoverConfig G) (x : Cover) (i j : Axis) (n : ℕ) :
    G.chord (strip G U x i j n)^2 ≤
      (n : ℝ)*(∑ k ∈ Finset.range n,G.chord (tile G U (x+k • step j) i j)^2) := by
  have hh := strip_chord G U x i j n
  have hn : 0 ≤ ∑ k ∈ Finset.range n,G.chord (tile G U (x+k • step j) i j) :=
    Finset.sum_nonneg (fun _ _ => G.chord_nonneg _)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
    (fun k => G.chord (tile G U (x+k • step j) i j))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
  exact ((sq_le_sq₀ (G.chord_nonneg _) hn).mpr hh).trans hs

theorem framed_pair_exact (a a' b b' u v p p' : G.El) :
    distance G ((a*u*(a')⁻¹)*(a'*p'*(b')⁻¹)*(b*v*(b')⁻¹)⁻¹) (a*p*b⁻¹)=
      G.chord (u*p'*v⁻¹*p⁻¹) := by
  unfold distance
  rw [show ((a*u*(a')⁻¹)*(a'*p'*(b')⁻¹)*(b*v*(b')⁻¹)⁻¹)*(a*p*b⁻¹)⁻¹=
    a*(u*p'*v⁻¹*p⁻¹)*a⁻¹ by group,G.chord_conj]

theorem two_sided_change (A B X Y : G.El) :
    distance G X Y ≤ G.chord A+G.chord B+distance G (A*X*B⁻¹) Y := by
  have ht := distance_triangle G X (A*X) (A*X*B⁻¹)
  have hu := distance_triangle G X (A*X*B⁻¹) Y
  have hA : distance G X (A*X)=G.chord A := by
    unfold distance
    rw [show X*(A*X)⁻¹=A⁻¹ by group,G.chord_inv]
  have hB : distance G (A*X) (A*X*B⁻¹)=G.chord B := by
    unfold distance
    rw [show (A*X)*(A*X*B⁻¹)⁻¹=(A*X)*B*(A*X)⁻¹ by group,G.chord_conj]
  rw [hA,hB] at ht
  linarith

theorem framed_pair_bound (a a' b b' u v p p' : G.El) :
    distance G (a'*p'*(b')⁻¹) (a*p*b⁻¹) ≤
      G.chord (a*u*(a')⁻¹)+G.chord (b*v*(b')⁻¹)+G.chord (u*p'*v⁻¹*p⁻¹) := by
  have h := two_sided_change G (a*u*(a')⁻¹) (b*v*(b')⁻¹) (a'*p'*(b')⁻¹) (a*p*b⁻¹)
  rwa [framed_pair_exact] at h

variable {c f : Side} (S : StepData c f)

theorem neighbor_link (U : Config G f) (e : Edge (Site c)) (x : Cover) (i : Axis) :
    expandAt (S.ratio.embed (e.1+step e.2)) U (x,i)=
      expandAt (S.ratio.embed e.1) U (x+S.patch.L.val • step e.2,i) := by
  simp only [expandAt,embed_blockDisplacement,blockDisplacement,map_add]
  congr 1
  abel_nf

def framedLink (U : Config G f) (r : S.SitesChoice) (z : Site c)
    (x y : S.patch.Points) (i : Axis) : G.El :=
  S.frames U r z x*expandAt (S.ratio.embed z) U (x.val,i)*(S.frames U r z y)⁻¹

theorem connector_difference_exact (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c))
    (x y : S.patch.Points) (i : Axis) (hy : y.val=x.val+step i) :
    distance G (framedLink G S U r e.1 x y i*S.connector U r e y*
      (framedLink G S U r (e.1+step e.2) x y i)⁻¹) (S.connector U r e x)=
      G.chord (strip G (expandAt (S.ratio.embed e.1) U) x.val i e.2 S.patch.L.val) := by
  simp only [framedLink,StepData.connector]
  rw [framed_pair_exact,neighbor_link,hy]
  rfl

theorem connector_difference_bound (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c))
    (x y : S.patch.Points) (i : Axis) (hy : y.val=x.val+step i) :
    distance G (S.connector U r e y) (S.connector U r e x) ≤
      G.chord (framedLink G S U r e.1 x y i)+G.chord (framedLink G S U r (e.1+step e.2) x y i)+
      ∑ k ∈ Finset.range S.patch.L.val,
        G.chord (tile G (expandAt (S.ratio.embed e.1) U) (x.val+k • step e.2) i e.2) := by
  have hh := two_sided_change G (framedLink G S U r e.1 x y i)
    (framedLink G S U r (e.1+step e.2) x y i) (S.connector U r e y) (S.connector U r e x)
  rw [connector_difference_exact G S U r e x y i hy] at hh
  exact hh.trans (add_le_add_right (strip_chord G _ _ _ _ _) _)

theorem connector_difference_squared (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c))
    (x y : S.patch.Points) (i : Axis) (hy : y.val=x.val+step i) :
    distance G (S.connector U r e y) (S.connector U r e x)^2 ≤
      3*(G.chord (framedLink G S U r e.1 x y i)^2+
         G.chord (framedLink G S U r (e.1+step e.2) x y i)^2+
         (S.patch.L.val : ℝ)*(∑ k ∈ Finset.range S.patch.L.val,
           G.chord (tile G (expandAt (S.ratio.embed e.1) U) (x.val+k • step e.2) i e.2)^2)) := by
  let A := G.chord (framedLink G S U r e.1 x y i)
  let B := G.chord (framedLink G S U r (e.1+step e.2) x y i)
  let C := G.chord (strip G (expandAt (S.ratio.embed e.1) U) x.val i e.2 S.patch.L.val)
  have hh := two_sided_change G (framedLink G S U r e.1 x y i)
    (framedLink G S U r (e.1+step e.2) x y i) (S.connector U r e y) (S.connector U r e x)
  rw [connector_difference_exact G S U r e x y i hy] at hh
  change _ ≤ A+B+C at hh
  have ha : 0 ≤ A := G.chord_nonneg _
  have hb : 0 ≤ B := G.chord_nonneg _
  have hc : 0 ≤ C := G.chord_nonneg _
  have hs := (sq_le_sq₀ (distance_nonneg G _ _) (by linarith : 0 ≤ A+B+C)).mpr hh
  have ht := strip_chord_squared G (expandAt (S.ratio.embed e.1) U) x.val i e.2 S.patch.L.val
  change C^2 ≤ _ at ht
  change _ ≤ 3*(A^2+B^2+_)
  nlinarith [sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]

end UnifiedTheory.Clay.YangMills.ExternalConnectorGradient
