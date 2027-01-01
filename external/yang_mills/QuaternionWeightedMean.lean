import SU2QuaternionBridge

/- Exact means, variances and normalization for the actual SU2 predictor.
No linearization or assumption about the input law is used. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalQuaternionWeightedMean
open YM YM.RG
open ExternalSU2ConstantField ExternalSU2QuaternionBridge ExternalPredictorDispersion
open scoped Quaternion RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

def mean (w : ι → ℝ) (Y : ι → ℍ) : ℍ := ∑ i, w i • Y i
def variance (w : ι → ℝ) (Y : ι → ℍ) : ℝ := ∑ i, w i*‖Y i-mean w Y‖^2

theorem mean_inner_left (w : ι → ℝ) (Y : ι → ℍ) (v : ℍ) :
    inner ℝ (mean w Y) v=∑ i,w i*inner ℝ (Y i) v := by
  simp [mean,sum_inner,real_inner_smul_left]

theorem mean_inner_right (w : ι → ℝ) (Y : ι → ℍ) (v : ℍ) :
    inner ℝ v (mean w Y)=∑ i,w i*inner ℝ v (Y i) := by
  simp [mean,inner_sum,real_inner_smul_right]

theorem mean_centered (w : ι → ℝ) (hw : ∑ i,w i=1) (Y : ι → ℍ) :
    mean w (fun i => Y i-mean w Y)=0 := by
  simp only [mean,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,sub_self]

theorem mean_norm_le_one (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (hm : ∑ i,w i=1)
    (Y : ι → ℍ) (hY : ∀ i,‖Y i‖ ≤ 1) : ‖mean w Y‖ ≤ 1 := by
  calc
    _ ≤ ∑ i,‖w i • Y i‖ := norm_sum_le _ _
    _ = ∑ i,w i*‖Y i‖ := by simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _)]
    _ ≤ ∑ i,w i*1 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hY i) (hw i))
    _ = 1 := by simpa using hm

theorem variance_nonneg (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (Y : ι → ℍ) :
    0 ≤ variance w Y := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem variance_identity (w : ι → ℝ) (hm : ∑ i,w i=1) (Y : ι → ℍ) :
    variance w Y=(∑ i,w i*‖Y i‖^2)-‖mean w Y‖^2 := by
  have hi := mean_inner_left w Y (mean w Y)
  rw [real_inner_self_eq_norm_sq] at hi
  unfold variance
  simp_rw [norm_sub_sq_real,mul_add,mul_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul]
  have hs : (∑ i,w i*(2*inner ℝ (Y i) (mean w Y)))=2*‖mean w Y‖^2 := by
    rw [hi,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hs]; ring

theorem unit_variance (w : ι → ℝ) (hm : ∑ i,w i=1) (Y : ι → ℍ)
    (hY : ∀ i,‖Y i‖=1) : variance w Y=1-‖mean w Y‖^2 := by
  rw [variance_identity w hm]
  simp_rw [hY,one_pow,mul_one]
  rw [hm]

theorem pair_dispersion_identity (w : ι → ℝ) (hm : ∑ i,w i=1) (Y : ι → ℍ) :
    (∑ y,w y*(∑ x,w x*(1-inner ℝ (Y x) (Y y))))=1-‖mean w Y‖^2 := by
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hm,← mean_inner_left]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hm]
  rw [← mean_inner_right,real_inner_self_eq_norm_sq]

theorem unit_maximizer (M u : ℍ) (hu : ‖u‖=1)
    (hmax : ∀ v : ℍ,‖v‖=1 → inner ℝ M v ≤ inner ℝ M u) : M=‖M‖ • u := by
  by_cases hz : M=0
  · simp [hz]
  have hn : 0 < ‖M‖ := norm_pos_iff.mpr hz
  have hv : ‖‖M‖⁻¹ • M‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hl := hmax (‖M‖⁻¹ • M) hv
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hl
  have he : ‖M‖⁻¹*‖M‖^2=‖M‖ := by field_simp
  rw [he] at hl
  have hh := real_inner_le_norm M u
  rw [hu,mul_one] at hh
  have hi : inner ℝ M u=‖M‖ := le_antisymm hh hl
  have hs : ‖M-‖M‖ • u‖^2=0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,hi,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg M),hu,mul_one]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))

variable (P : Patch)

def connectorMean (Y : P.Connector SU2) : ℍ := mean P.weight (fun i => encode (Y i))

theorem bondCost_mean (Y : P.Connector SU2) (u : SU2.El) :
    P.bondCost Y u=1-inner ℝ (connectorMean P Y) (encode u) := by
  unfold Patch.bondCost connectorMean
  simp_rw [pair_price,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,P.weight_sum,mean_inner_left]

theorem dispersion_mean (Y : P.Connector SU2) :
    dispersion SU2 P Y=1-‖connectorMean P Y‖^2 := by
  unfold dispersion Patch.bondCost connectorMean
  simp_rw [pair_price]
  exact pair_dispersion_identity P.weight P.weight_sum _

theorem connector_variance (Y : P.Connector SU2) :
    variance P.weight (fun i => encode (Y i))=dispersion SU2 P Y := by
  rw [unit_variance P.weight P.weight_sum _ (fun i => encode_norm (Y i)),dispersion_mean]
  rfl

theorem best_mean (Y : P.Connector SU2) :
    connectorMean P Y=‖connectorMean P Y‖ • encode (P.best Y) := by
  apply unit_maximizer _ _ (encode_norm _)
  intro v hv
  have hh := (P.bond_min Y).choose_spec (decode v hv)
  change P.bondCost Y (P.best Y) ≤ P.bondCost Y (decode v hv) at hh
  rw [bondCost_mean,bondCost_mean,encode_decode] at hh
  linarith

theorem best_defect (Y : P.Connector SU2) :
    ‖connectorMean P Y-encode (P.best Y)‖=1-‖connectorMean P Y‖ := by
  have hn := mean_norm_le_one P.weight P.weight_nonneg P.weight_sum
    (fun i => encode (Y i)) (fun i => (encode_norm (Y i)).le)
  change ‖connectorMean P Y‖ ≤ 1 at hn
  calc
    _ = ‖(‖connectorMean P Y‖-1) • encode (P.best Y)‖ := by
      congr 1
      rw [sub_smul,one_smul]
      exact congrArg (fun z : ℍ => z-encode (P.best Y)) (best_mean P Y)
    _ = _ := by
      rw [norm_smul,encode_norm,mul_one,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hn)]
      ring

theorem best_defect_le_dispersion (Y : P.Connector SU2) :
    ‖connectorMean P Y-encode (P.best Y)‖ ≤ dispersion SU2 P Y := by
  rw [best_defect,dispersion_mean]
  have hn := mean_norm_le_one P.weight P.weight_nonneg P.weight_sum
    (fun i => encode (Y i)) (fun i => (encode_norm (Y i)).le)
  change ‖connectorMean P Y‖ ≤ 1 at hn
  nlinarith [norm_nonneg (connectorMean P Y)]

end UnifiedTheory.Clay.YangMills.ExternalQuaternionWeightedMean
