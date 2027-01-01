import WeightedConnectorGradient

/- Weighted exceptional-sample control of the actual SU2 predictor.
The exceptional sets and flat reference are explicit hypotheses. No law
estimate, axial-tag classification, or mass gap is assumed or concluded. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalExceptionalConnectorSamples
open YM YM.Lattice YM.Wilson YM.RG
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean
open ExternalQuaternionLoopCancellation ExternalDirectionalPredictionLoop
open ExternalFrameAlignment ExternalPredictorAlignment ExternalPredictorDispersion
open ExternalLocalKernelNoise
open ExternalPredictionLoopBound ExternalCoarsePlaquetteGeometry ExternalPlaquetteTagGauge
open scoped Quaternion RealInnerProductSpace

def sampleMass (P : Patch) (A : Finset P.Points) : ℝ := ∑ x ∈ A,P.weight x

theorem sampleMass_nonneg (P : Patch) (A : Finset P.Points) : 0 ≤ sampleMass P A :=
  Finset.sum_nonneg (fun x _ => P.weight_nonneg x)

theorem sampleMass_le_one (P : Patch) (A : Finset P.Points) : sampleMass P A ≤ 1 := by
  rw [← P.weight_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun x _ _ => P.weight_nonneg x)

theorem encode_distance (u v : SU2.El) : ‖encode u-encode v‖=distance SU2 u v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (distance_nonneg SU2 u v)).mp
  rw [norm_sub_sq_real,encode_norm,encode_norm,distance,SU2.chord_price,pair_price]
  ring

private theorem exceptional_sum_aux {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (hm : ∑ x,w x=1) (A : Finset I) (a b : ℝ) :
    (∑ x,w x*(a+if x ∈ A then b else 0))=a+b*∑ x ∈ A,w x := by
  classical
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hm,one_mul]
  simp only [mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,← Finset.sum_mul]
  ring

private theorem exceptional_sum (P : Patch) (A : Finset P.Points) (a b : ℝ) :
    (∑ x,P.weight x*(a+if x ∈ A then b else 0))=a+b*sampleMass P A :=
  exceptional_sum_aux P.weight P.weight_sum A a b

theorem mean_reference_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    ‖connectorMean P Y-encode u‖ ≤ ∑ x,P.weight x*distance SU2 (Y x) u := by
  have hh := norm_mean_le P.weight P.weight_nonneg (fun x => encode (Y x)-encode u)
  rw [mean_sub,mean_const P.weight P.weight_sum] at hh
  simpa only [connectorMean,encode_distance] using hh

theorem mean_exceptional_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε) :
    ‖connectorMean P Y-encode u‖ ≤ ε+2*sampleMass P A := by
  classical
  refine (mean_reference_bound P Y u).trans ?_
  have hp (x : P.Points) : distance SU2 (Y x) u ≤ ε+if x ∈ A then 2 else 0 := by
    by_cases hx : x ∈ A
    · rw [if_pos hx]; exact (SU2.chord_le_two _).trans (by linarith)
    · simpa only [if_neg hx,add_zero] using h x hx
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (hp x) (P.weight_nonneg x))
  rwa [exceptional_sum] at hs

theorem bondCost_exceptional_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε) :
    P.bondCost Y u ≤ ε^2/2+2*sampleMass P A := by
  classical
  have hp (x : P.Points) : SU2.price (Y x*u⁻¹) ≤ ε^2/2+if x ∈ A then 2 else 0 := by
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      have := (price_range SU2 (Y x*u⁻¹)).2
      nlinarith [sq_nonneg ε]
    · rw [if_neg hx,add_zero]
      have he : distance SU2 (Y x) u^2=2*SU2.price (Y x*u⁻¹) := SU2.chord_price _
      have hs := (sq_le_sq₀ (distance_nonneg SU2 (Y x) u) hε).mpr (h x hx)
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (hp x) (P.weight_nonneg x))
  rwa [exceptional_sum] at hs

theorem dispersion_reference_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El) :
    dispersion SU2 P Y ≤ 2*P.bondCost Y u := by
  rw [dispersion_mean,bondCost_mean]
  have hh := sq_nonneg ‖connectorMean P Y-encode u‖
  rw [norm_sub_sq_real,encode_norm] at hh
  nlinarith

theorem dispersion_exceptional_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε) :
    dispersion SU2 P Y ≤ ε^2+4*sampleMass P A := by
  have h1 := dispersion_reference_bound P Y u
  have h2 := bondCost_exceptional_bound P Y u A ε hε h
  linarith

theorem usesBest_exceptional (P : Patch) (C : KernelChoices) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε)
    (hcut : ε^2/2+2*sampleMass P A<C.predictor_cut) : P.usesBest C Y :=
  ((P.bond_min Y).choose_spec u).trans_lt ((bondCost_exceptional_bound P Y u A ε hε h).trans_lt hcut)

theorem best_exceptional_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε) :
    distance SU2 (P.best Y) u ≤ 2*(ε+2*sampleMass P A) := by
  have h1 := best_distance P Y u
  rw [norm_sub_rev (encode u) (encode (P.best Y)),encode_distance,
    norm_sub_rev (encode u) (connectorMean P Y)] at h1
  have h2 := mean_exceptional_bound P Y u A ε hε h
  linarith

theorem predict_exceptional_bound (P : Patch) (C : KernelChoices) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x,x ∉ A → distance SU2 (Y x) u ≤ ε)
    (hcut : ε^2/2+2*sampleMass P A<C.predictor_cut) (r : P.Points) :
    distance SU2 (P.predict C Y r) u ≤ 2*(ε+2*sampleMass P A) := by
  rw [Patch.predict,if_pos (usesBest_exceptional P C Y u A ε hε h hcut)]
  exact best_exceptional_bound P Y u A ε hε h

theorem dispersion_sparse_bound (P : Patch) (Y : P.Connector SU2) (u : SU2.El)
    (A : Finset P.Points) (h : ∀ x,x ∉ A → Y x=u) :
    dispersion SU2 P Y ≤ 4*sampleMass P A := by
  have hh := dispersion_exceptional_bound P Y u A 0 le_rfl (fun x hx => by simp [h x hx,distance])
  simpa using hh

variable {c f : Side} (S : StepData c f)

theorem good_prediction_exceptional_loop (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1)
    (A : Edge (Site c) → Finset S.patch.Points) (ε : Edge (Site c) → ℝ)
    (hε : ∀ e,0 ≤ ε e)
    (h : ∀ e ∈ edges q,∀ x,x ∉ A e → distance SU2 (S.connector U t.1 e x) (V e) ≤ ε e)
    (hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      16*faceSum q (fun e => (ε e+2*sampleMass S.patch (A e))^2) := by
  have hp (e : Edge (Site c)) (he : e ∈ edges q) :
      distance SU2 (S.prediction U t e) (V e)^2 ≤
        4*(ε e+2*sampleMass S.patch (A e))^2 := by
    have hh := best_exceptional_bound S.patch (S.connector U t.1 e) (V e) (A e) (ε e) (hε e) (h e he)
    have hm := sampleMass_nonneg S.patch (A e)
    have heps := hε e
    have hn : 0 ≤ 2*(ε e+2*sampleMass S.patch (A e)) := by positivity
    have hs := (sq_le_sq₀ (distance_nonneg SU2 _ _) hn).mpr hh
    change distance SU2 (S.patch.predict S.kernel (S.connector U t.1 e) (t.2 e)) (V e)^2 ≤ _
    rw [Patch.predict,if_pos (hb e he)]
    nlinarith only [hs]
  have hh := face_distance_squared SU2 (S.prediction U t) V q
  rw [hV] at hh
  simp only [distance,inv_one,mul_one] at hh
  have hs := faceSum_mono q _ _ hp
  change faceError SU2 (S.prediction U t) V q ≤ _ at hs
  have he : faceSum q (fun e => 4*(ε e+2*sampleMass S.patch (A e))^2)=
      4*faceSum q (fun e => (ε e+2*sampleMass S.patch (A e))^2) := by simp only [faceSum]; ring
  rw [he] at hs
  linarith

theorem prediction_exceptional_loop (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1)
    (A : Edge (Site c) → Finset S.patch.Points) (ε : Edge (Site c) → ℝ)
    (hε : ∀ e,0 ≤ ε e)
    (h : ∀ e ∈ edges q,∀ x,x ∉ A e → distance SU2 (S.connector U t.1 e x) (V e) ≤ ε e) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      16*faceSum q (fun e => (ε e+2*sampleMass S.patch (A e))^2)+
      (4/S.kernel.predictor_cut^2)*faceSum q (fun e => (ε e^2/2+2*sampleMass S.patch (A e))^2) := by
  classical
  by_cases hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)
  · exact (good_prediction_exceptional_loop S U t q V hV A ε hε h hb).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (faceSum_nonneg q _ (fun _ => sq_nonneg _))))
  · push Not at hb
    obtain ⟨e,he,hb⟩ := hb
    have hcut : S.kernel.predictor_cut ≤ ε e^2/2+2*sampleMass S.patch (A e) := by
      by_contra hn
      exact hb (usesBest_exceptional S.patch S.kernel (S.connector U t.1 e) (V e) (A e) (ε e) (hε e) (h e he) (lt_of_not_ge hn))
    have hm := sampleMass_nonneg S.patch (A e)
    have hn : 0 ≤ ε e^2/2+2*sampleMass S.patch (A e) := by positivity
    have hs := (sq_le_sq₀ S.kernel.predictor_cut_pos.le hn).mpr hcut
    have hsum := faceSum_single_le q (fun e => (ε e^2/2+2*sampleMass S.patch (A e))^2) (fun _ => sq_nonneg _) e he
    have hmul := mul_le_mul_of_nonneg_left (hs.trans hsum) (show 0 ≤ 4/S.kernel.predictor_cut^2 by positivity)
    rw [div_mul_cancel₀ 4 (pow_ne_zero 2 S.kernel.predictor_cut_pos.ne')] at hmul
    have h0 := faceSum_nonneg q (fun e => (ε e+2*sampleMass S.patch (A e))^2) (fun _ => sq_nonneg _)
    have h1 := SU2.chord_nonneg (faceValue (S.prediction U t) q)
    have h2 := SU2.chord_le_two (faceValue (S.prediction U t) q)
    nlinarith

theorem prediction_sparse_loop (U : Config SU2 f) (t : S.Choices)
    (q : Face (Per c)) (V : Config SU2 c) (hV : faceValue V q=1)
    (A : Edge (Site c) → Finset S.patch.Points)
    (h : ∀ e ∈ edges q,∀ x,x ∉ A e → S.connector U t.1 e x=V e) :
    SU2.chord (faceValue (S.prediction U t) q)^2 ≤
      (64+16/S.kernel.predictor_cut^2)*faceSum q (fun e => sampleMass S.patch (A e)^2) := by
  have hh := prediction_exceptional_loop S U t q V hV A (fun _ => 0) (fun _ => le_rfl)
    (fun e he x hx => by simp [h e he x hx,distance])
  apply hh.trans_eq
  simp only [faceSum]
  ring

end UnifiedTheory.Clay.YangMills.ExternalExceptionalConnectorSamples
