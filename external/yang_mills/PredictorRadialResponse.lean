import BlockingEnergyMoment

/- Exact radial subtraction for the actual SU2 best predictor. These finite
comparisons retain both mean radii and the original roll weights. They do
not differentiate a frame selection or prove a law-dependent moment. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictorRadialResponse
open YM YM.RG
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalQuaternionWeightedMean
open ExternalQuaternionLoopCancellation ExternalExceptionalConnectorSamples ExternalFrameAlignment
open scoped Quaternion RealInnerProductSpace

theorem radial_difference_identity (a b : ℝ) (u v : ℍ)
    (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖a • u-b • v‖^2=(a-b)^2+a*b*‖u-v‖^2 := by
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,hv,mul_one,
    real_inner_smul_left,real_inner_smul_right]
  rw [sq_abs,sq_abs]
  ring

theorem mean_difference_squared {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1) (Y Z : ι → ℍ) :
    ‖mean w Y-mean w Z‖^2 ≤ ∑ i,w i*‖Y i-Z i‖^2 := by
  have hv := variance_nonneg w hw (fun i => Y i-Z i)
  rw [variance_identity w hm,mean_sub] at hv
  linarith

variable (P : Patch)

theorem best_bond_radius (Y : P.Connector SU2) :
    P.bondCost Y (P.best Y)=1-‖connectorMean P Y‖ := by
  rw [bondCost_mean,best_mean,real_inner_smul_left,real_inner_self_eq_norm_sq,encode_norm]
  simp only [norm_smul,encode_norm,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_one]
  ring

theorem best_branch_radius (C : KernelChoices) (Y : P.Connector SU2)
    (h : P.usesBest C Y) : 1-C.predictor_cut<‖connectorMean P Y‖ := by
  change P.bondCost Y (P.best Y)<C.predictor_cut at h
  rw [best_bond_radius] at h
  linarith

theorem best_radial_identity (Y Z : P.Connector SU2) :
    ‖connectorMean P Y-connectorMean P Z‖^2 =
      (‖connectorMean P Y‖-‖connectorMean P Z‖)^2+
      ‖connectorMean P Y‖*‖connectorMean P Z‖*
        distance SU2 (P.best Y) (P.best Z)^2 := by
  have hh := radial_difference_identity (‖connectorMean P Y‖) (‖connectorMean P Z‖)
    (encode (P.best Y)) (encode (P.best Z)) (encode_norm _) (encode_norm _)
  rw [encode_distance] at hh
  simpa only [← best_mean] using hh

theorem best_radial_weighted (Y Z : P.Connector SU2) :
    (‖connectorMean P Y‖-‖connectorMean P Z‖)^2+
      ‖connectorMean P Y‖*‖connectorMean P Z‖*
        distance SU2 (P.best Y) (P.best Z)^2 ≤
      ∑ i,P.weight i*distance SU2 (Y i) (Z i)^2 := by
  rw [← best_radial_identity]
  have hh := mean_difference_squared P.weight P.weight_nonneg P.weight_sum
    (fun i => encode (Y i)) (fun i => encode (Z i))
  simpa only [connectorMean,encode_distance] using hh

theorem best_radius_lower_comparison (Y Z : P.Connector SU2) (r : ℝ)
    (hr : 0≤r) (hY : r≤‖connectorMean P Y‖) (hZ : r≤‖connectorMean P Z‖) :
    r^2*distance SU2 (P.best Y) (P.best Z)^2 ≤
      ‖connectorMean P Y-connectorMean P Z‖^2 := by
  have hp : r^2≤‖connectorMean P Y‖*‖connectorMean P Z‖ := by
    rw [pow_two]
    exact mul_le_mul hY hZ hr (norm_nonneg _)
  have hs := mul_le_mul_of_nonneg_right hp (sq_nonneg (distance SU2 (P.best Y) (P.best Z)))
  rw [best_radial_identity]
  nlinarith [sq_nonneg (‖connectorMean P Y‖-‖connectorMean P Z‖)]

theorem best_branch_weighted (C : KernelChoices) (hC : C.predictor_cut≤1)
    (Y Z : P.Connector SU2) (hY : P.usesBest C Y) (hZ : P.usesBest C Z) :
    (1-C.predictor_cut)^2*distance SU2 (P.best Y) (P.best Z)^2 ≤
      ∑ i,P.weight i*distance SU2 (Y i) (Z i)^2 := by
  have hh := best_radius_lower_comparison P Y Z (1-C.predictor_cut) (by linarith)
    (best_branch_radius P C Y hY).le (best_branch_radius P C Z hZ).le
  have ht := best_radial_weighted P Y Z
  rw [← best_radial_identity] at ht
  exact hh.trans ht

end UnifiedTheory.Clay.YangMills.ExternalPredictorRadialResponse
