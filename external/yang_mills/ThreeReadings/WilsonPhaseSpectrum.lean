import WilsonBand
import YM.Heat.Lift

/-!
We use the chamber's own spectral measure. The Laplace transform
specialization follows YM/EveryPhase/Projection.lean (direct and
boltzmann), using just the semigroup API, without a final almanac.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word YM.Spectral YM.Boundary YM.Boundary.Probe Filter MeasureTheory
open WilsonThreeReadings
open scoped NNReal Topology InnerProductSpace
variable {G : YM.Gauge} {L : YM.Register G} {S S' : YM.Table L}
    {V : Chamber S timeAxis} (P : Spread V)
    (R : P.Resolution) (i : R.X) (Y : Chamber S' timeAxis)

theorem laplace (x : Y.H) (s : ℝ≥0) :
    RCLike.re (inner ℂ x (Y.flow.E s x)) =
      ∫ p, Real.exp (-(s:ℝ) * p timeAxis) ∂Y.flow.ℚmeasure.diagonal x := by
  have he : Y.flow.J 0 x x (Complex.I * ↑(s:ℝ)) = inner ℂ x (Y.flow.E s x) := by
    unfold OS.Semigroup.J Semigroup.ray
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_zero, Y.flow.birth, ContinuousLinearMap.id_apply, Y.flow.unit.origin]
    simp [Complex.mul_im]
  apply congrArg Complex.re (a₂ := ((∫ p, Real.exp (-(s:ℝ) * p timeAxis)
    ∂Y.flow.ℚmeasure.diagonal x : ℝ) : ℂ))
  rw [← he, Y.flow.heat 0 x (by simp [Paley.high]), ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  rw [plane_zero, one_mul, show (((p timeAxis):ℂ)*(Complex.I*↑(s:ℝ)))*Complex.I =
      ↑(-(s:ℝ)*p timeAxis) from by push_cast; ring_nf; simp]
  exact (Complex.ofReal_exp _).symm

theorem energy_gap {m : ℝ} (hm : 0 < m) (hg : OffFixed (step Y) (Real.exp (-m))) :
    Y.flow.ℚmeasure.region (band m) = 0 := by
  apply empty_band
  intro x
  have e₀ : ‖x‖^2 = ∫ _ : E4, (1:ℝ) ∂Y.flow.ℚmeasure.diagonal x := by
    have h := laplace Y x 0
    rw [Y.flow.eZero, ContinuousLinearMap.id_apply, ← norm_sq_eq_re_inner] at h
    simpa using h
  have e₁ : ‖step Y x‖^2 = ∫ p, ratio p ∂Y.flow.ℚmeasure.diagonal x := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), step_symm, full_step, laplace]
    simp [ratio]
  have e₂ : ‖step Y (step Y x)‖^2 = ∫ p, ratio p ^ 2 ∂Y.flow.ℚmeasure.diagonal x := by
    rw [full_step, norm_sq_eq_re_inner (𝕜 := ℂ), Y.flow.swing,
      ← ContinuousLinearMap.comp_apply, ← Y.flow.time, laplace]
    apply integral_congr_ae
    filter_upwards with p
    unfold ratio
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hx := step_of_offFixed (step Y) (step_symm Y) (Real.exp_pos (-m))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm.le)) hg x
  unfold loss at hx
  rw [e₂, e₁, e₀] at hx
  exact hx

theorem selected_spectrum (hom : S.Homogeneous) (hi : R.receives S' i)
    {m : ℝ} (hm : 0 < m)
    (ht : ∀ w, Late (raw (step V) (V.GNS.plant w)) (Real.exp (-m))) :
    Y.flow.ℚmeasure.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < m} = 0 := by
  have hq := Real.exp_pos (-m)
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm)
  exact energy_gap Y hm (phase_gap P R i Y hom hi hq hu
    (loss_step (step V) (step_symm V) (step_le V) V.GNS.plant V.GNS.dense hq ht))

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
