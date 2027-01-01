import ConnectorFirstMoment

/- Exact row optimality for the actual SU2 minimizing-frame score.
Incoming and outgoing transports are both retained; no reciprocity or
input-law hypothesis is hidden in the row equation. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalMinimizingFrameRows
open YM YM.Lattice YM.Wilson YM.RG
open ExternalFrameAlignment ExternalPredictorAlignment ExternalSU2ConstantField
open ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean ExternalQuaternionLoopCancellation
open ExternalExceptionalConnectorSamples
open scoped Quaternion RealInnerProductSpace

variable {I K : Type*} [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
local instance : DecidableEq I := Classical.decEq I

def uniform (_ : I) : ℝ := (Fintype.card I : ℝ)⁻¹

theorem uniform_nonneg (i : I) : 0 ≤ uniform i := by unfold uniform; positivity

theorem uniform_sum : ∑ i : I,uniform i=1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  simp [uniform,hn]

def vectorAverage (v : I → ℍ) : ℍ := mean uniform v

omit [Nonempty I] in
theorem vectorAverage_inner (v : I → ℍ) (u : ℍ) :
    inner ℝ (vectorAverage v) u=Patch.average (fun i => inner ℝ (v i) u) := by
  rw [vectorAverage,mean_inner_left]
  simp [uniform,Patch.average,Finset.mul_sum]

theorem vectorAverage_const (u : ℍ) : vectorAverage (fun _ : I => u)=u :=
  mean_const uniform uniform_sum u

omit [Nonempty I] in
theorem vectorAverage_add (v w : I → ℍ) :
    vectorAverage (fun i => v i+w i)=vectorAverage v+vectorAverage w := mean_add _ _ _

omit [Nonempty I] in
theorem vectorAverage_sub (v w : I → ℍ) :
    vectorAverage (fun i => v i-w i)=vectorAverage v-vectorAverage w := mean_sub _ _ _

theorem vectorAverage_norm (v : I → ℍ) :
    ‖vectorAverage v‖ ≤ Patch.average (fun i => ‖v i‖) := by
  have hh := norm_mean_le uniform uniform_nonneg v
  simpa only [vectorAverage,uniform,Patch.average,Finset.mul_sum] using hh

def pairCost (T : I → I → K → SU2.El) (h : I → SU2.El) (x y : I) : ℝ :=
  Patch.average (fun k => SU2.price (h x*T x y k*(h y)⁻¹))

def totalCost (T : I → I → K → SU2.El) (h : I → SU2.El) : ℝ :=
  ∑ x,∑ y,pairCost T h x y

def target (T : I → I → K → SU2.El) (h : I → SU2.El) (x y : I) (k : K) : ℍ :=
  encode (h y*(T x y k)⁻¹)+encode (h y*T y x k)

def offTarget (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) : ℍ :=
  ∑ y,if y=x then 0 else vectorAverage (target T h x y)

def rowCost (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) (u : SU2.El) : ℝ :=
  ∑ y,if y=x then 0 else Patch.average (fun k =>
    SU2.price (u*T x y k*(h y)⁻¹)+SU2.price (h y*T y x k*u⁻¹))

omit [Fintype I] [Nonempty I] [Nonempty K] in
theorem pairCost_diag (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1) (x : I) : pairCost T h x x=0 := by
  simp [pairCost,hd,Patch.average]

omit [Nonempty I] [Nonempty K] in
theorem rowCost_current (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1) (x : I) :
    rowCost T h x (h x)=∑ y,(pairCost T h x y+pairCost T h y x) := by
  classical
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y=x
  · subst y; simp [pairCost_diag T h hd]
  · simp only [if_neg hy,pairCost,average_add]

omit [Nonempty I] [Nonempty K] in
theorem rowCost_update (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1) (x : I) (u : SU2.El) :
    rowCost T h x u=∑ y,(pairCost T (Function.update h x u) x y+
      pairCost T (Function.update h x u) y x) := by
  classical
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y=x
  · subst y; simp [pairCost_diag T (Function.update h x u) hd]
  · simp only [if_neg hy,pairCost,Function.update_self,Function.update_of_ne hy,average_add]

omit [Nonempty I] [Nonempty K] in
theorem rowCost_min (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v) (x : I) (u : SU2.El) :
    rowCost T h x (h x) ≤ rowCost T h x u := by
  classical
  have he := array_row_change (pairCost T h) (pairCost T (Function.update h x u)) x
    (by intro i j hi hj; simp only [pairCost,Function.update_of_ne hi,Function.update_of_ne hj])
    (by rw [pairCost_diag T _ hd,pairCost_diag T _ hd])
  have hmin := hm (Function.update h x u)
  unfold totalCost at hmin
  rw [rowCost_current T h hd,rowCost_update T h hd]
  linarith

omit [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] in
theorem pair_row_inner (T : I → I → K → SU2.El) (h : I → SU2.El)
    (x y : I) (k : K) (u : SU2.El) :
    SU2.price (u*T x y k*(h y)⁻¹)+SU2.price (h y*T y x k*u⁻¹)=
      2-inner ℝ (target T h x y k) (encode u) := by
  rw [show u*T x y k*(h y)⁻¹=u*(h y*(T x y k)⁻¹)⁻¹ by group,pair_price,pair_price]
  simp only [target,inner_add_left]
  rw [real_inner_comm (encode u) (encode (h y*(T x y k)⁻¹))]
  ring

omit [Nonempty I] in
theorem rowCost_inner (T : I → I → K → SU2.El) (h : I → SU2.El)
    (x : I) (u : SU2.El) :
    rowCost T h x u=(∑ y : I,if y=x then (0 : ℝ) else 2)-
      inner ℝ (offTarget T h x) (encode u) := by
  classical
  unfold rowCost offTarget
  rw [sum_inner,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y=x
  · simp [hy]
  · simp only [if_neg hy,pair_row_inner,vectorAverage_inner]
    simp [Patch.average,Finset.sum_sub_distrib,mul_sub,
      show (Fintype.card K : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero (α := K)]

omit [Nonempty I] in
theorem offTarget_aligned (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v) (x : I) :
    offTarget T h x=‖offTarget T h x‖ • encode (h x) := by
  apply unit_maximizer _ _ (encode_norm _)
  intro v hv
  have hh := rowCost_min T h hd hm x (decode v hv)
  rw [rowCost_inner,rowCost_inner,encode_decode] at hh
  linarith

def fullMean (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) : ℍ :=
  (2*(Fintype.card I : ℝ))⁻¹ • ∑ y,vectorAverage (target T h x y)

def frameMean (h : I → SU2.El) : ℍ := vectorAverage (fun x => encode (h x))

omit [Nonempty I] [Nonempty K] in
theorem fullMean_average (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) :
    fullMean T h x=(1/2 : ℝ) • vectorAverage (fun y => vectorAverage (target T h x y)) := by
  unfold fullMean
  change _=(1/2 : ℝ) • mean uniform (fun y => vectorAverage (target T h x y))
  simp only [mean,uniform,← Finset.smul_sum,smul_smul]
  congr 1
  simp only [mul_inv_rev]
  ring

omit [Nonempty I] in
theorem fullMean_error_identity (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) :
    fullMean T h x-frameMean h=(1/2 : ℝ) • vectorAverage (fun y => vectorAverage
      (fun k => target T h x y k-(encode (h y)+encode (h y)))) := by
  simp only [fullMean_average,vectorAverage_sub,vectorAverage_const,vectorAverage_add,frameMean]
  module

omit [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] in
theorem target_sub_bound (T : I → I → K → SU2.El) (h : I → SU2.El)
    (x y : I) (k : K) :
    ‖target T h x y k-(encode (h y)+encode (h y))‖ ≤
      SU2.chord (T x y k)+SU2.chord (T y x k) := by
  have he (g : SU2.El) : ‖encode (h y*g)-encode (h y)‖=SU2.chord g := by
    calc
      _ = ‖encode (h y)*(encode g-1)‖ := by rw [encode_mul,mul_sub,mul_one]
      _ = _ := by rw [norm_mul,encode_norm,one_mul,chord_encode]
  have hh := norm_add_le (encode (h y*(T x y k)⁻¹)-encode (h y))
    (encode (h y*T y x k)-encode (h y))
  rw [he,he,SU2.chord_inv] at hh
  convert hh using 1
  dsimp only [target]
  congr 1
  abel

def rowChord (T : I → I → K → SU2.El) (x : I) : ℝ :=
  (1/2 : ℝ)*Patch.average (fun y => Patch.average
    (fun k => SU2.chord (T x y k)+SU2.chord (T y x k)))

theorem fullMean_error_bound (T : I → I → K → SU2.El) (h : I → SU2.El) (x : I) :
    ‖fullMean T h x-frameMean h‖ ≤ rowChord T x := by
  rw [fullMean_error_identity,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤1/2)
  refine (vectorAverage_norm _).trans (average_mono (fun y => ?_))
  exact (vectorAverage_norm _).trans (average_mono (fun k => target_sub_bound T h x y k))

omit [Nonempty I] in
theorem fullMean_split (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1) (x : I) :
    fullMean T h x=(2*(Fintype.card I : ℝ))⁻¹ •
      (offTarget T h x+(2 : ℝ) • encode (h x)) := by
  classical
  have hs : (∑ y,vectorAverage (target T h x y))=
      offTarget T h x+vectorAverage (target T h x x) := by
    unfold offTarget
    calc
      _ = ∑ y,((if y=x then 0 else vectorAverage (target T h x y))+
          (if y=x then vectorAverage (target T h x y) else 0)) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y=x <;> simp [hy]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [fullMean,hs]
  have ht : target T h x x=(fun _ : K => encode (h x)+encode (h x)) := by
    funext k; simp only [target,hd,inv_one,mul_one]
  rw [ht,vectorAverage_const,two_smul]

theorem fullMean_positive_multiple (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v) (x : I) :
    ∃ r : ℝ,0<r ∧ fullMean T h x=r • encode (h x) := by
  refine ⟨(2*(Fintype.card I : ℝ))⁻¹*(‖offTarget T h x‖+2),?_,?_⟩
  · have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
    positivity
  · rw [fullMean_split T h hd]
    conv_lhs => rw [offTarget_aligned T h hd hm]
    rw [← add_smul,smul_smul]

theorem radial_alignment_bound (m s u : ℍ) (r : ℝ) (hr : 0<r) (hu : ‖u‖=1)
    (hm : m=r • u) (hs : s≠0) :
    ‖s‖*‖u-‖s‖⁻¹ • s‖ ≤ 2*‖m-s‖ := by
  have hn : 0<‖s‖ := norm_pos_iff.mpr hs
  have hmn : ‖m‖=r := by rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  have he : ‖s‖ • (u-‖s‖⁻¹ • s)=(‖s‖-r) • u+(m-s) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,sub_smul,hm]
    abel
  have hh := norm_add_le ((‖s‖-r) • u) (m-s)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hn,norm_smul,Real.norm_eq_abs,hu,mul_one] at hh
  have hd := abs_norm_sub_norm_le s m
  rw [hmn,norm_sub_rev] at hd
  linarith

theorem minimizing_row_bound (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (hs : frameMean h≠0) (x : I) :
    ‖frameMean h‖*‖encode (h x)-‖frameMean h‖⁻¹ • frameMean h‖ ≤
      2*‖fullMean T h x-frameMean h‖ := by
  obtain ⟨r,hr,he⟩ := fullMean_positive_multiple T h hd hm x
  exact radial_alignment_bound _ _ _ r hr (encode_norm _) he hs

theorem minimizing_weighted_row_bound (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (w : I → ℝ) (hw : ∀ x,0 ≤ w x) (hs : frameMean h≠0) :
    ‖frameMean h‖*(∑ x,w x*‖encode (h x)-‖frameMean h‖⁻¹ • frameMean h‖) ≤
      2*(∑ x,w x*‖fullMean T h x-frameMean h‖) := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (minimizing_row_bound T h hd hm hs x) (hw x))
  simpa only [Finset.mul_sum,mul_left_comm] using hh

def normalizedCost (T : I → I → K → SU2.El) (h : I → SU2.El) : ℝ :=
  Patch.average (fun y => Patch.average (fun x => pairCost T h x y))

omit [Nonempty I] [Nonempty K] in
theorem normalizedCost_total (T : I → I → K → SU2.El) (h : I → SU2.El) :
    normalizedCost T h=(Fintype.card I : ℝ)⁻¹^2*totalCost T h := by
  unfold normalizedCost Patch.average totalCost
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem flat_cost_variance (h : I → SU2.El) :
    normalizedCost (fun (_ _ : I) (_ : K) => (1 : SU2.El)) h=1-‖frameMean h‖^2 := by
  have hh := pair_dispersion_identity (uniform : I → ℝ) uniform_sum (fun x => encode (h x))
  change _=1-‖frameMean h‖^2 at hh
  rw [← hh]
  simp only [normalizedCost,pairCost,mul_one,pair_price,average_const]
  simp only [Patch.average,uniform,Finset.mul_sum]

theorem cost_triangle (a b t : SU2.El) :
    SU2.price (a*b⁻¹) ≤ 2*SU2.price (a*t*b⁻¹)+2*SU2.price t := by
  have hh := (transport_compare SU2 a b t (SU2.chord t) (SU2.chord_nonneg t) le_rfl).2
  simp only [distance,SU2.chord_price] at hh
  linarith

theorem frameMean_norm_lower (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hm : ∀ v,totalCost T h ≤ totalCost T v) :
    1-4*normalizedCost T (fun _ => 1) ≤ ‖frameMean h‖^2 := by
  have hp (x y : I) : pairCost (fun (_ _ : I) (_ : K) => (1 : SU2.El)) h x y ≤
      2*pairCost T h x y+2*pairCost T (fun _ => 1) x y := by
    have hh := average_mono (fun k => cost_triangle (h x) (h y) (T x y k))
    simpa only [pairCost,one_mul,mul_one,inv_one,average_const,average_add,average_mul] using hh
  have hh := average_mono (fun y => average_mono (fun x => hp x y))
  simp only [average_add,average_mul] at hh
  change normalizedCost (fun (_ _ : I) (_ : K) => (1 : SU2.El)) h ≤
    2*normalizedCost T h+2*normalizedCost T (fun _ => 1) at hh
  rw [flat_cost_variance] at hh
  have hmin : normalizedCost T h ≤ normalizedCost T (fun _ => 1) := by
    rw [normalizedCost_total,normalizedCost_total]
    exact mul_le_mul_of_nonneg_left (hm _) (sq_nonneg _)
  linarith

theorem frameMean_nonzero (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (he : normalizedCost T (fun _ => 1)<1/4) : frameMean h≠0 := by
  have hh := frameMean_norm_lower T h hm
  intro hz
  rw [hz,norm_zero] at hh
  linarith

theorem minimizing_weighted_small_score (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (he : normalizedCost T (fun _ => 1) ≤ 3/16)
    (w : I → ℝ) (hw : ∀ x,0 ≤ w x) :
    (∑ x,w x*‖encode (h x)-‖frameMean h‖⁻¹ • frameMean h‖) ≤
      4*(∑ x,w x*‖fullMean T h x-frameMean h‖) := by
  have hlow := frameMean_norm_lower T h hm
  have hnorm : 1/2 ≤ ‖frameMean h‖ := by nlinarith [norm_nonneg (frameMean h)]
  have hs : frameMean h≠0 := by intro hh; rw [hh,norm_zero] at hnorm; norm_num at hnorm
  have hh := minimizing_weighted_row_bound T h hd hm w hw hs
  have hnonneg : 0 ≤ ∑ x,w x*‖encode (h x)-‖frameMean h‖⁻¹ • frameMean h‖ :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (norm_nonneg _))
  nlinarith

theorem minimizing_weighted_chord (T : I → I → K → SU2.El) (h : I → SU2.El)
    (hd : ∀ x k,T x x k=1)
    (hm : ∀ v,totalCost T h ≤ totalCost T v)
    (he : normalizedCost T (fun _ => 1) ≤ 3/16)
    (w : I → ℝ) (hw : ∀ x,0 ≤ w x) :
    (∑ x,w x*‖encode (h x)-‖frameMean h‖⁻¹ • frameMean h‖) ≤
      4*(∑ x,w x*rowChord T x) := by
  refine (minimizing_weighted_small_score T h hd hm he w hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤4)
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (fullMean_error_bound T h x) (hw x))

omit [Nonempty I] [Nonempty K] in
theorem energy_twice_cost (T : I → I → K → SU2.El) (h : I → SU2.El) :
    ExternalFrameAlignment.energy SU2 T h=2*totalCost T h := by
  unfold ExternalFrameAlignment.energy pairEnergy totalCost pairCost
  simp only [distance,SU2.chord_price,average_mul,Finset.mul_sum]

section Patch
variable (P : Patch) (U : CoverConfig SU2)

theorem relative_cost (a v : P.Frame SU2) :
    totalCost (P.via a U) v=(Fintype.card P.Points : ℝ)^2*
      P.score U (fun x => v x*a x) := by
  have hh := energy_score SU2 P U a v
  rw [energy_twice_cost] at hh
  linarith

theorem relative_minimizer (a h : P.Frame SU2) (hm : P.minimizing U h) :
    ∀ v,totalCost (P.via a U) (fun x => h x*(a x)⁻¹) ≤ totalCost (P.via a U) v := by
  intro v
  rw [relative_cost,relative_cost]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [inv_mul_cancel_right] using minimizing_global SU2 P U h hm (fun x => v x*a x)

theorem reference_score (a : P.Frame SU2) :
    normalizedCost (P.via a U) (fun _ => 1)=P.score U a := by
  rw [normalizedCost_total,relative_cost]
  simp only [one_mul]
  have hn : (Fintype.card P.Points : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := P.Points)
  field_simp

theorem minimizing_relative_weighted (a h : P.Frame SU2) (hm : P.minimizing U h)
    (he : P.score U a ≤ 3/16) :
    (∑ x,P.weight x*‖encode (h x*(a x)⁻¹)-
      ‖frameMean (fun y => h y*(a y)⁻¹)‖⁻¹ • frameMean (fun y => h y*(a y)⁻¹)‖) ≤
      4*(∑ x,P.weight x*‖fullMean (P.via a U) (fun y => h y*(a y)⁻¹) x-
        frameMean (fun y => h y*(a y)⁻¹)‖) := by
  apply minimizing_weighted_small_score (P.via a U) (fun y => h y*(a y)⁻¹)
  · intro x k; simp [Patch.via,route_same,travel]
  · exact relative_minimizer P U a h hm
  · rwa [reference_score]
  · exact P.weight_nonneg

theorem selected_relative_weighted (a : P.Frame SU2) (he : P.score U a ≤ 3/16) :
    (∑ x,P.weight x*‖encode (P.selected U x*(a x)⁻¹)-
      ‖frameMean (fun y => P.selected U y*(a y)⁻¹)‖⁻¹ •
        frameMean (fun y => P.selected U y*(a y)⁻¹)‖) ≤
      4*(∑ x,P.weight x*‖fullMean (P.via a U) (fun y => P.selected U y*(a y)⁻¹) x-
        frameMean (fun y => P.selected U y*(a y)⁻¹)‖) :=
  minimizing_relative_weighted P U a (P.selected U) (P.min_exists U).choose_spec he

theorem axial_score_bound (C : KernelChoices) (hs : P.usesMin C U) (l : Lattice.Order) :
    P.score U (P.axial U (P.center,l)) ≤ C.frame_cut^2/2 := by
  have hp (x y : P.Points) (k : Lattice.Order) :
      SU2.price (P.via (P.axial U (P.center,l)) U x y k) ≤ C.frame_cut^2/2 := by
    have hsq := (sq_le_sq₀ (SU2.chord_nonneg _) C.frame_cut_pos.le).mpr (hs l k x y).le
    rw [SU2.chord_price] at hsq
    linarith
  have hh := average_mono (fun x => average_mono (fun y => average_mono (fun k => hp x y k)))
  simpa only [Patch.score,average_const] using hh

theorem actual_min_branch_weighted (C : KernelChoices) (hs : P.usesMin C U)
    (hcut : C.frame_cut^2 ≤ 3/8) (l : Lattice.Order) (t : P.FrameTag) :
    let a := P.axial U (P.center,l)
    let h := P.frame C U t
    (∑ x,P.weight x*‖encode (h x*(a x)⁻¹)-
      ‖frameMean (fun y => h y*(a y)⁻¹)‖⁻¹ • frameMean (fun y => h y*(a y)⁻¹)‖) ≤
      4*(∑ x,P.weight x*‖fullMean (P.via a U) (fun y => h y*(a y)⁻¹) x-
        frameMean (fun y => h y*(a y)⁻¹)‖) := by
  dsimp only
  simp only [Patch.frame,if_pos hs]
  apply selected_relative_weighted P U
  have hh := axial_score_bound P U C hs l
  linarith

end Patch

theorem viable_small_frame_cut (κ : ℝ) (hκ : 0<κ) :
    ∃ C : KernelChoices,C.penalty=κ ∧ C.frame_cut^2 ≤ 3/8 ∧
      ∀ P : Patch,P.Branches C SU2 := by
  obtain ⟨C,hC,hB⟩ := YM.Axial.viable SU2 κ hκ
  let D : KernelChoices := ⟨C.penalty,min C.frame_cut (1/2),C.predictor_cut,C.axial_factor,
    C.penalty_pos,lt_min C.frame_cut_pos (by norm_num),C.predictor_cut_pos,C.axial_factor_pos⟩
  refine ⟨D,hC,?_,?_⟩
  · have hp : 0 < D.frame_cut := D.frame_cut_pos
    have hh : D.frame_cut ≤ 1/2 := min_le_right _ _
    nlinarith
  · intro P
    refine ⟨?_,?_,?_⟩
    · intro U hs
      apply (hB P).frame_unique U
      intro l k x y
      exact (hs l k x y).trans_le (min_le_left _ _)
    · exact (hB P).predictor_unique
    · exact (hB P).axial_exists

end UnifiedTheory.Clay.YangMills.ExternalMinimizingFrameRows
