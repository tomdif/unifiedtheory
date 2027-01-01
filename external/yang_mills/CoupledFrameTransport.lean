import MinimizingFrameRows

/- Coupled transport identities for neighboring minimizing frames. These
remove both reference frames from the transport discrepancy. The scalar
stability closure below states its analytic coercivity/row hypotheses
explicitly; it is not an unconditional mass-gap or input-law estimate. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCoupledFrameTransport
open YM YM.Lattice YM.Wilson YM.RG
open ExternalFrameAlignment ExternalPredictorAlignment ExternalSU2ConstantField
open ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean ExternalQuaternionLoopCancellation
open ExternalExceptionalConnectorSamples ExternalMinimizingFrameRows
open scoped Quaternion RealInnerProductSpace

section Group
variable (G : Gauge)

theorem transported_connector (a b p a' b' p' A : G.El) :
    (a*p*b⁻¹)*((b*p⁻¹)*A*(b'*(p')⁻¹)⁻¹)*(a'*p'*(b')⁻¹)⁻¹=
      a*A*(a')⁻¹ := by group

theorem ribbon_distance (b b' p p' A B : G.El) :
    distance G ((b*p⁻¹)*A*(b'*(p')⁻¹)⁻¹) (b*B*(b')⁻¹)=
      G.chord (A*p'*B⁻¹*p⁻¹) := by
  unfold distance
  rw [show ((b*p⁻¹)*A*(b'*(p')⁻¹)⁻¹)*(b*B*(b')⁻¹)⁻¹=
    (b*p⁻¹)*(A*p'*B⁻¹*p⁻¹)*(b*p⁻¹)⁻¹ by group,G.chord_conj]

theorem via_change_bound (a b a' b' A : G.El) :
    G.chord (a*A*(a')⁻¹) ≤
      G.chord (a*b⁻¹)+G.chord (b*A*(b')⁻¹)+G.chord (a'*(b')⁻¹) := by
  have h1 := G.chord_triangle (a*b⁻¹) (b*A*(b')⁻¹)
  have h2 := G.chord_triangle ((a*b⁻¹)*(b*A*(b')⁻¹)) (a'*(b')⁻¹)⁻¹
  rw [G.chord_inv,show ((a*b⁻¹)*(b*A*(b')⁻¹))*(a'*(b')⁻¹)⁻¹=a*A*(a')⁻¹ by group] at h2
  linarith

end Group

section Patch
variable (P : Patch) (U W : CoverConfig SU2)

def connectorFrame (h g : P.Frame SU2) (p : P.Points → SU2.El) : P.Frame SU2 :=
  fun x => h x*p x*(g x)⁻¹

def transportedReference (g : P.Frame SU2) (p : P.Points → SU2.El) : P.Frame SU2 :=
  fun x => g x*(p x)⁻¹

def ribbon (p : P.Points → SU2.El) (x y : P.Points) (k : Lattice.Order) : SU2.El :=
  travel U x.val (route x.val y.val k)*p y*
    (travel W x.val (route x.val y.val k))⁻¹*(p x)⁻¹

theorem connector_as_relative (h g : P.Frame SU2) (p : P.Points → SU2.El) :
    connectorFrame P h g p=(fun x => h x*(transportedReference P g p x)⁻¹) := by
  funext x
  unfold connectorFrame transportedReference
  group

theorem coupled_via_exact (h g : P.Frame SU2) (p : P.Points → SU2.El)
    (x y : P.Points) (k : Lattice.Order) :
    connectorFrame P h g p x*P.via (transportedReference P g p) U x y k*
      (connectorFrame P h g p y)⁻¹=P.via h U x y k := by
  exact transported_connector SU2 _ _ _ _ _ _ _

theorem coupled_ribbon_exact (g : P.Frame SU2) (p : P.Points → SU2.El)
    (x y : P.Points) (k : Lattice.Order) :
    distance SU2 (P.via (transportedReference P g p) U x y k) (P.via g W x y k)=
      SU2.chord (ribbon P U W p x y k) := by
  exact ribbon_distance SU2 _ _ _ _ _ _

theorem connector_minimizer (h g : P.Frame SU2) (p : P.Points → SU2.El)
    (hh : P.minimizing U h) :
    ∀ v,totalCost (P.via (transportedReference P g p) U) (connectorFrame P h g p) ≤
      totalCost (P.via (transportedReference P g p) U) v := by
  rw [connector_as_relative]
  exact relative_minimizer P U _ h hh

theorem target_constant_minimizer (g : P.Frame SU2) (hg : P.minimizing W g) :
    ∀ v,totalCost (P.via g W) (fun _ => 1) ≤ totalCost (P.via g W) v := by
  simpa only [mul_inv_cancel] using relative_minimizer P W g g hg

theorem selected_via_small (C : KernelChoices) (hs : P.usesMin C W)
    (l : Lattice.Order) (x y : P.Points) (k : Lattice.Order) :
    SU2.chord (P.via (P.selected W) W x y k) ≤ 21*C.frame_cut := by
  have ht := via_change_bound SU2 (P.selected W x) (P.axial W (P.center,l) x)
    (P.selected W y) (P.axial W (P.center,l) y) (travel W x.val (route x.val y.val k))
  have hx := selected_axial_bound SU2 P W C hs l x
  have hy := selected_axial_bound SU2 P W C hs l y
  have hp := (hs l k x y).le
  change SU2.chord (P.via (P.selected W) W x y k) ≤ _ at ht
  change SU2.chord (P.via (P.axial W (P.center,l)) W x y k) ≤ _ at hp
  dsimp only [Patch.via] at ht hp ⊢
  linarith

theorem actual_via_small (C : KernelChoices) (hs : P.usesMin C W)
    (t : P.FrameTag) (l : Lattice.Order) (x y : P.Points) (k : Lattice.Order) :
    SU2.chord (P.via (P.frame C W t) W x y k) ≤ 21*C.frame_cut := by
  simpa only [Patch.frame,if_pos hs] using selected_via_small P W C hs l x y k

theorem actual_coupled_minimizers (C : KernelChoices)
    (hs : P.usesMin C U) (ht : P.usesMin C W)
    (s t : P.FrameTag) (p : P.Points → SU2.El) :
    (∀ v,totalCost (P.via (transportedReference P (P.frame C W t) p) U)
      (connectorFrame P (P.frame C U s) (P.frame C W t) p) ≤
      totalCost (P.via (transportedReference P (P.frame C W t) p) U) v) ∧
    (∀ v,totalCost (P.via (P.frame C W t) W) (fun _ => 1) ≤
      totalCost (P.via (P.frame C W t) W) v) := by
  simp only [Patch.frame,if_pos hs,if_pos ht]
  exact ⟨connector_minimizer P U _ _ _ (P.min_exists U).choose_spec,
    target_constant_minimizer P W _ (P.min_exists W).choose_spec⟩

end Patch

section ActualConnector
variable {c f : Side} (S : StepData c f) (U : Config SU2 f)
  (t : S.SitesChoice) (e : Edge (Site c))

theorem actual_connector_frame :
    S.connector U t e=connectorFrame S.patch (S.frames U t e.1)
      (S.frames U t (e.1+step e.2))
      (fun x => travel (expandAt (S.ratio.embed e.1) U) x.val
        (List.replicate S.patch.L.val (posDir e.2))) := rfl

theorem actual_connector_minimizer
    (hs : S.patch.usesMin S.kernel (expandAt (S.ratio.embed e.1) U)) :
    ∀ v,totalCost (S.patch.via (transportedReference S.patch (S.frames U t (e.1+step e.2))
      (fun x => travel (expandAt (S.ratio.embed e.1) U) x.val
        (List.replicate S.patch.L.val (posDir e.2)))) (expandAt (S.ratio.embed e.1) U))
      (S.connector U t e) ≤
    totalCost (S.patch.via (transportedReference S.patch (S.frames U t (e.1+step e.2))
      (fun x => travel (expandAt (S.ratio.embed e.1) U) x.val
        (List.replicate S.patch.L.val (posDir e.2)))) (expandAt (S.ratio.embed e.1) U)) v := by
  rw [actual_connector_frame]
  apply connector_minimizer
  simpa only [StepData.frames,Patch.frame,if_pos hs,Patch.selected] using
    (S.patch.min_exists (expandAt (S.ratio.embed e.1) U)).choose_spec

end ActualConnector

theorem viable_coupled_cut (κ : ℝ) (hκ : 0<κ) :
    ∃ C : KernelChoices,C.penalty=κ ∧ C.frame_cut ≤ 1/168 ∧
      ∀ P : Patch,P.Branches C SU2 := by
  obtain ⟨C,hC,hB⟩ := YM.Axial.viable SU2 κ hκ
  let D : KernelChoices := ⟨C.penalty,min C.frame_cut (1/168),C.predictor_cut,C.axial_factor,
    C.penalty_pos,lt_min C.frame_cut_pos (by norm_num),C.predictor_cut_pos,C.axial_factor_pos⟩
  refine ⟨D,hC,min_le_right _ _,?_⟩
  intro P
  refine ⟨?_,(hB P).predictor_unique,(hB P).axial_exists⟩
  intro U hs
  apply (hB P).frame_unique U
  intro l k x y
  exact (hs l k x y).trans_le (min_le_left _ _)

/- The gain from subtracting the constant-frame transport perturbation.
The right side vanishes for a constant frame even when T and K differ. -/
theorem re_mul_cyclic (a b : ℍ) : (a*b).re=(b*a).re := by
  simp only [Quaternion.re_mul]
  ring

theorem abs_re_le_norm (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have hh := abs_real_inner_le_norm q (1 : ℍ)
  simpa only [Quaternion.inner_def,star_one,mul_one,norm_one,mul_one] using hh

theorem centered_price_perturbation (a b t k : SU2.El) :
    |(SU2.price (a*t*b⁻¹)-SU2.price (a*k*b⁻¹))-(SU2.price t-SU2.price k)| ≤
      distance SU2 t k*distance SU2 a b := by
  have he : (SU2.price (a*t*b⁻¹)-SU2.price (a*k*b⁻¹))-(SU2.price t-SU2.price k)=
      -((encode t-encode k)*(encode b⁻¹*encode a-1)).re := by
    simp only [price_encode,encode_mul,encode_inv,mul_sub,sub_mul,mul_one,Quaternion.re_sub]
    rw [mul_assoc (encode a) (encode t),re_mul_cyclic (encode a),
      mul_assoc (encode a) (encode k),re_mul_cyclic (encode a)]
    simp only [mul_assoc]
    ring
  rw [he,abs_neg]
  have hh := abs_re_le_norm ((encode t-encode k)*(encode b⁻¹*encode a-1))
  rw [norm_mul,encode_distance,← encode_mul,← chord_encode] at hh
  have hd : SU2.chord (b⁻¹*a)=distance SU2 a b := by
    unfold distance
    rw [show b⁻¹*a=b⁻¹*(a*b⁻¹)*(b⁻¹)⁻¹ by group,SU2.chord_conj]
  rw [hd] at hh
  simpa only [encode_mul] using hh

section Rows
variable {I K : Type*} [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

def rowDifference (T B : I → I → K → SU2.El) (x : I) : ℝ :=
  (1/2 : ℝ)*Patch.average (fun y => Patch.average (fun k =>
    distance SU2 (T x y k) (B x y k)+distance SU2 (T y x k) (B y x k)))

omit [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] in
theorem target_difference_bound (T B : I → I → K → SU2.El) (h : I → SU2.El)
    (x y : I) (k : K) :
    ‖target T h x y k-target B h x y k‖ ≤
      distance SU2 (T x y k) (B x y k)+distance SU2 (T y x k) (B y x k) := by
  have he (a b : SU2.El) : ‖encode (h y*a)-encode (h y*b)‖=distance SU2 a b := by
    rw [encode_distance,distance_left]
  have hh := norm_add_le (encode (h y*(T x y k)⁻¹)-encode (h y*(B x y k)⁻¹))
    (encode (h y*T y x k)-encode (h y*B y x k))
  rw [he,he,distance_inverse] at hh
  convert hh using 1
  dsimp only [target]
  congr 1
  abel

theorem fullMean_difference_bound (T B : I → I → K → SU2.El) (h : I → SU2.El)
    (x : I) : ‖fullMean T h x-fullMean B h x‖ ≤ rowDifference T B x := by
  rw [fullMean_average,fullMean_average,← smul_sub,← vectorAverage_sub]
  simp only [← vectorAverage_sub]
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤1/2)
  refine (vectorAverage_norm _).trans (average_mono (fun y => ?_))
  exact (vectorAverage_norm _).trans (average_mono (fun k => target_difference_bound T B h x y k))

omit [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] in
theorem centered_target_exact (B : I → I → K → SU2.El) (h : I → SU2.El)
    (x y : I) (k : K) :
    (target B h x y k-(encode (h y)+encode (h y)))-
      (target B (fun _ => 1) x y k-(1+1))=
    (encode (h y)-1)*(encode (B x y k)⁻¹-1)+
      (encode (h y)-1)*(encode (B y x k)-1) := by
  simp only [target,one_mul,encode_mul,mul_sub,sub_mul,mul_one,one_mul]
  abel

omit [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] in
theorem centered_target_bound (B : I → I → K → SU2.El) (h : I → SU2.El)
    (δ : ℝ) (hB : ∀ x y k,SU2.chord (B x y k) ≤ δ)
    (x y : I) (k : K) :
    ‖(target B h x y k-(encode (h y)+encode (h y)))-
      (target B (fun _ => 1) x y k-(1+1))‖ ≤ 2*δ*‖encode (h y)-1‖ := by
  rw [centered_target_exact]
  have hh := norm_add_le ((encode (h y)-1)*(encode (B x y k)⁻¹-1))
    ((encode (h y)-1)*(encode (B y x k)-1))
  simp only [norm_mul,← chord_encode,SU2.chord_inv] at hh
  rw [chord_encode (h y)] at hh
  have h1 := mul_le_mul_of_nonneg_left (hB x y k) (norm_nonneg (encode (h y)-1))
  have h2 := mul_le_mul_of_nonneg_left (hB y x k) (norm_nonneg (encode (h y)-1))
  linarith

theorem centered_row_exact (B : I → I → K → SU2.El) (h : I → SU2.El) (x : I) :
    (fullMean B h x-frameMean h)-(fullMean B (fun _ => 1) x-1)=
      (1/2 : ℝ) • vectorAverage (fun y => vectorAverage (fun k =>
        (target B h x y k-(encode (h y)+encode (h y)))-
          (target B (fun _ => 1) x y k-(1+1)))) := by
  have he : frameMean (fun _ : I => (1 : SU2.El))=1 := by
    simp only [frameMean,encode_one,vectorAverage_const]
  have hb := fullMean_error_identity B (fun _ => 1) x
  simp only [he,encode_one] at hb
  rw [fullMean_error_identity,hb]
  simp only [vectorAverage_sub]
  module

theorem centered_row_bound (B : I → I → K → SU2.El) (h : I → SU2.El)
    (δ : ℝ) (hB : ∀ x y k,SU2.chord (B x y k) ≤ δ) (x : I) :
    ‖(fullMean B h x-frameMean h)-(fullMean B (fun _ => 1) x-1)‖ ≤
      δ*Patch.average (fun y => ‖encode (h y)-1‖) := by
  rw [centered_row_exact,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  have hh := (vectorAverage_norm (fun y => vectorAverage (fun k =>
    (target B h x y k-(encode (h y)+encode (h y)))-
      (target B (fun _ => 1) x y k-(1+1))))).trans
    (average_mono (fun y => (vectorAverage_norm _).trans (average_mono
      (fun k => centered_target_bound B h δ hB x y k))))
  simp only [average_const,average_mul] at hh
  norm_num only [show (1 : ℍ)+1=2 by norm_num] at hh
  linarith

theorem coupled_row_error_bound (T B : I → I → K → SU2.El) (h : I → SU2.El)
    (δ : ℝ) (hB : ∀ x y k,SU2.chord (B x y k) ≤ δ) (x : I) :
    ‖(fullMean T h x-frameMean h)-(fullMean B (fun _ => 1) x-1)‖ ≤
      rowDifference T B x+δ*Patch.average (fun y => ‖encode (h y)-1‖) := by
  have he : (fullMean T h x-frameMean h)-(fullMean B (fun _ => 1) x-1)=
      (fullMean T h x-fullMean B h x)+
      ((fullMean B h x-frameMean h)-(fullMean B (fun _ => 1) x-1)) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (fullMean_difference_bound T B h x)
    (centered_row_bound B h δ hB x))

theorem minimizing_coupled_row (T B : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1) (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (δ r lam : ℝ) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1/8)
    (hB : ∀ x y k,SU2.chord (B x y k) ≤ δ)
    (hr : 3/4 ≤ r) (hmean : frameMean h=r • (1 : ℍ)) (x : I)
    (hlam : 1-δ^2/2 ≤ lam) (hbase : fullMean B (fun _ => 1) x=lam • (1 : ℍ)) :
    ‖encode (h x)-1‖ ≤
      4*(rowDifference T B x+δ*Patch.average (fun y => ‖encode (h y)-1‖)) := by
  have hc : 1/2 ≤ r+lam-1 := by nlinarith
  have hcp : 0 < r+lam-1 := by linarith
  have hnorm : ‖(r+lam-1) • (1 : ℍ)‖=r+lam-1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcp,norm_one,mul_one]
  have hunit : ‖(r+lam-1) • (1 : ℍ)‖⁻¹ • ((r+lam-1) • (1 : ℍ))=1 := by
    rw [hnorm,smul_smul,inv_mul_cancel₀ hcp.ne',one_smul]
  obtain ⟨a,ha,he⟩ := fullMean_positive_multiple T h hd hm x
  have hh := radial_alignment_bound (fullMean T h x) ((r+lam-1) • (1 : ℍ))
    (encode (h x)) a ha (encode_norm _) he (by
      intro hz
      have hn := congrArg norm hz
      rw [hnorm,norm_zero] at hn
      linarith)
  rw [hunit,hnorm] at hh
  have heq : fullMean T h x-(r+lam-1) • (1 : ℍ)=
      (fullMean T h x-frameMean h)-(fullMean B (fun _ => 1) x-1) := by
    rw [hmean,hbase]
    module
  rw [heq] at hh
  have hb := coupled_row_error_bound T B h δ hB x
  nlinarith [norm_nonneg (encode (h x)-1)]

end Rows

/- Scalar closure of the two analytic estimates. Coercivity and the
centered perturbation bound give V<=8E. The local row argument then gives
the weighted estimate for E<=1/32; D<=1 handles its complement. -/
theorem coercivity_variance_bound (V E gain : ℝ) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hc : V/2 ≤ gain) (hp : gain ≤ Real.sqrt (2*E*V)) : V ≤ 8*E := by
  have hn : 0 ≤ gain := le_trans (by positivity) hc
  have hs : gain^2 ≤ 2*E*V := by
    have hsq := (sq_le_sq₀ hn (Real.sqrt_nonneg _)).mpr hp
    rwa [Real.sq_sqrt (by positivity)] at hsq
  nlinarith [sq_nonneg (gain-V/2)]

theorem weighted_stability_closure (D E Ew : ℝ) (hD : D ≤ 1) (hE0 : 0 ≤ E)
    (hEw : 0 ≤ Ew) (hsmall : E ≤ 1/32 → D ≤ 8*E+32*Ew) :
    D ≤ 32*(E+Ew) := by
  by_cases hE : E ≤ 1/32
  · have hh := hsmall hE
    linarith
  · linarith

theorem small_energy_pointwise_closure (η δ A E Ex : ℝ)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1/8) (hA : 0 ≤ A)
    (hEx : 0 ≤ Ex) (hA2 : A^2 ≤ 16*E)
    (hrow : η ≤ 4*(δ*A+Real.sqrt Ex)) : η^2 ≤ 8*E+32*Ex := by
  have hs := (sq_le_sq₀ hη (by positivity : 0 ≤ 4*(δ*A+Real.sqrt Ex))).mpr hrow
  have hr := Real.sq_sqrt hEx
  have hδ2 : δ^2 ≤ 1/64 := by nlinarith
  have hprod := mul_le_mul hδ2 hA2 (sq_nonneg A) (by norm_num : (0 : ℝ)≤1/64)
  nlinarith [sq_nonneg (δ*A-Real.sqrt Ex)]

section Weighted
variable {I : Type*} [Fintype I]

theorem weighted_dispersion_reference (w : I → ℝ) (hw : ∑ x,w x=1)
    (h : I → SU2.El) (u : ℍ) (hu : ‖u‖=1) :
    1-‖mean w (fun x => encode (h x))‖^2 ≤ ∑ x,w x*‖encode (h x)-u‖^2 := by
  have he : (∑ x,w x*‖encode (h x)-u‖^2)=
      2-2*inner ℝ (mean w (fun x => encode (h x))) u := by
    simp_rw [norm_sub_sq_real,encode_norm,hu]
    norm_num only [one_pow]
    simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,hw]
    rw [show (∑ x,w x*(2*inner ℝ (encode (h x)) u))=
      2*inner ℝ (mean w (fun x => encode (h x))) u by
        rw [mean_inner_left,Finset.mul_sum]
        congr 1; funext x; ring]
    ring
  rw [he]
  have hh := sq_nonneg ‖mean w (fun x => encode (h x))-u‖
  rw [norm_sub_sq_real,hu] at hh
  nlinarith

theorem weighted_dispersion_of_pointwise (w : I → ℝ) (hw : ∀ x,0 ≤ w x)
    (hs : ∑ x,w x=1) (h : I → SU2.El) (E : ℝ) (hE : 0 ≤ E)
    (Ex : I → ℝ) (hEx : ∀ x,0 ≤ Ex x)
    (hsmall : E ≤ 1/32 → ∃ u : ℍ,‖u‖=1 ∧
      ∀ x,‖encode (h x)-u‖^2 ≤ 8*E+32*Ex x) :
    1-‖mean w (fun x => encode (h x))‖^2 ≤ 32*(E+∑ x,w x*Ex x) := by
  apply weighted_stability_closure _ E _ (by nlinarith [sq_nonneg ‖mean w (fun x => encode (h x))‖])
    hE (Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (hEx x)))
  intro hcut
  obtain ⟨u,hu,hpoint⟩ := hsmall hcut
  refine (weighted_dispersion_reference w hs h u hu).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x))
  have he : (∑ x,w x*(8*E+32*Ex x))=8*E+32*∑ x,w x*Ex x := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  rwa [he] at hh

end Weighted

end UnifiedTheory.Clay.YangMills.ExternalCoupledFrameTransport
