import PredictorRadialResponse

/- Retain the signed shared-sample loop mean on every actual predictor
branch. This supplies a remainder interface, not a moment or mass-gap bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictionLoopRemainder
open YM YM.Lattice YM.Wilson YM.RG
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean
open ExternalQuaternionLoopCancellation ExternalPredictorDispersion ExternalPredictionLoopBound
open ExternalConnectorLoopGeometry ExternalCoarsePlaquetteGeometry ExternalPlaquetteTagGauge
open ExternalAveragedPredictionLoop ExternalDirectionalPredictionLoop ExternalPredictorRadialResponse
open scoped Quaternion RealInnerProductSpace

theorem fallback_dispersion_sharp (P : Patch) (C : KernelChoices) (hC : C.predictor_cut≤1)
    (Y : P.Connector SU2) (hb : ¬ P.usesBest C Y) :
    C.predictor_cut*(2-C.predictor_cut) ≤ dispersion SU2 P Y := by
  have hh : C.predictor_cut ≤ P.bondCost Y (P.best Y) := le_of_not_gt hb
  rw [best_bond_radius] at hh
  have hs : ‖connectorMean P Y‖^2 ≤ (1-C.predictor_cut)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith)).mpr (by linarith)
  rw [dispersion_mean]
  nlinarith

theorem conjugation_remainder (a : SU2.El) (h : ℍ) :
    ‖encode a*h*encode a⁻¹-h‖ ≤ 2*‖encode a-1‖*‖h-1‖ := by
  have he : ((encode a-1)*(h-1)-(h-1)*(encode a-1))*encode a⁻¹=
      encode a*h*encode a⁻¹-h := by
    calc
      _ = encode a*h*encode a⁻¹-h*(encode a*encode a⁻¹) := by noncomm_ring
      _ = _ := by rw [← encode_mul,mul_inv_cancel,encode_one,mul_one]
  rw [← he,norm_mul,encode_norm,mul_one]
  have hh := norm_sub_le ((encode a-1)*(h-1)) ((h-1)*(encode a-1))
  simp only [norm_mul] at hh
  nlinarith

theorem connector_mean_norm (P : Patch) (Y : P.Connector SU2) :
    ‖connectorMean P Y‖ ≤ 1 :=
  mean_norm_le_one P.weight P.weight_nonneg P.weight_sum _ (fun _ => (encode_norm _).le)

def defectFactor (C : KernelChoices) : ℝ := max (5/2) (2/C.predictor_cut)

variable {c f : Side} (S : StepData c f)

theorem good_prediction_mean_defect (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)) :
    ‖encode (faceValue (S.prediction U t) q)-connectorMean S.patch (loopSamples S U t.1 q)‖ ≤
      (5/2 : ℝ)*faceDispersion SU2 S U t.1 q := by
  have hp (e : Edge (Site c)) (he : e ∈ edges q) :
      S.prediction U t e=S.patch.best (S.connector U t.1 e) := by
    change S.patch.predict S.kernel (S.connector U t.1 e) (t.2 e)=_
    simp only [Patch.predict,if_pos (hb e he)]
  rw [face_product,hp _ (by simp [edges]),hp _ (by simp [edges]),
    hp _ (by simp [edges]),hp _ (by simp [edges])]
  have hh := best_four_mean_defect S.patch
    (S.connector U t.1 (q.1,q.2.val.1))
    (S.connector U t.1 (q.1+step q.2.val.1,q.2.val.2))
    (S.connector U t.1 (q.1+step q.2.val.2,q.2.val.1))
    (S.connector U t.1 (q.1,q.2.val.2))
  simpa only [connectorMean,loopSamples,face_product,connectorField,faceDispersion,faceSum] using hh

theorem prediction_mean_defect (U : Config SU2 f) (t : S.Choices) (q : Face (Per c)) :
    ‖encode (faceValue (S.prediction U t) q)-connectorMean S.patch (loopSamples S U t.1 q)‖ ≤
      defectFactor S.kernel*faceDispersion SU2 S U t.1 q := by
  classical
  by_cases hb : ∀ e ∈ edges q,S.patch.usesBest S.kernel (S.connector U t.1 e)
  · exact (good_prediction_mean_defect S U t q hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (faceDispersion_nonneg SU2 S U t.1 q))
  · push Not at hb
    obtain ⟨e,he,hb⟩ := hb
    have hd := fallback_dispersion SU2 S.patch S.kernel (S.connector U t.1 e) hb
    have hs := faceSum_single_le q (fun e => dispersion SU2 S.patch (S.connector U t.1 e))
      (fun _ => dispersion_nonneg SU2 S.patch _) e he
    have hcut : S.kernel.predictor_cut ≤ faceDispersion SU2 S U t.1 q := hd.trans hs
    have hm := mul_le_mul_of_nonneg_left hcut (div_nonneg (by norm_num : (0:ℝ)≤2)
      S.kernel.predictor_cut_pos.le)
    rw [div_mul_cancel₀ 2 S.kernel.predictor_cut_pos.ne'] at hm
    have hh := norm_sub_le (encode (faceValue (S.prediction U t) q))
      (connectorMean S.patch (loopSamples S U t.1 q))
    rw [encode_norm] at hh
    have hn := connector_mean_norm S.patch (loopSamples S U t.1 q)
    have hcap : ‖encode (faceValue (S.prediction U t) q)-
        connectorMean S.patch (loopSamples S U t.1 q)‖ ≤ 2 := by linarith
    exact (hcap.trans hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (faceDispersion_nonneg SU2 S U t.1 q))

theorem prediction_remainder_transfer (U : Config SU2 f) (t : S.Choices) (q : Face (Per c))
    (F : ℍ) (E : ℝ)
    (hE : ‖connectorMean S.patch (loopSamples S U t.1 q)-1-F‖ ≤ E) :
    ‖encode (faceValue (S.prediction U t) q)-1-F‖ ≤
      defectFactor S.kernel*faceDispersion SU2 S U t.1 q+E := by
  have hh := norm_add_le
    (encode (faceValue (S.prediction U t) q)-connectorMean S.patch (loopSamples S U t.1 q))
    (connectorMean S.patch (loopSamples S U t.1 q)-1-F)
  have he : (encode (faceValue (S.prediction U t) q)-connectorMean S.patch (loopSamples S U t.1 q))+
      (connectorMean S.patch (loopSamples S U t.1 q)-1-F)=encode (faceValue (S.prediction U t) q)-1-F := by abel
  rw [he] at hh
  exact hh.trans (add_le_add (prediction_mean_defect S U t q) hE)

end UnifiedTheory.Clay.YangMills.ExternalPredictionLoopRemainder
