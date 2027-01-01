import WilsonPhaseTransfer
import YM.Spectral.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Excluding an open interval of positive energies using the sign of a
quadratic polynomial on each projected vector. No simplicity hypothesis
on the zero-energy eigenspace is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word YM.Spectral Filter MeasureTheory
open WilsonThreeReadings
open scoped NNReal Topology InnerProductSpace

def band (m : ℝ) := {p : E4 | 0 < p timeAxis ∧ p timeAxis < m}
def ratio (p : E4) := Real.exp (-p timeAxis)

theorem band_m (m : ℝ) : MeasurableSet (band m) := by
  have h : Continuous (fun p : E4 => p timeAxis) := by fun_prop
  exact (isOpen_lt continuous_const h).measurableSet.inter
    (isOpen_lt h continuous_const).measurableSet

/-- On the open band, (1-r)(r-q) is strictly positive. A nonpositive
integral therefore forces the entire spectral weight there to vanish. -/
theorem band_zero {m : ℝ} (μ : Measure E4) [IsFiniteMeasure μ]
    (hs : ∀ᵐ p ∂μ, p ∈ band m)
    (ht : (∫ p, ratio p ∂μ) - (∫ p, ratio p ^ 2 ∂μ) ≤
      Real.exp (-m) * ((∫ _ : E4, (1:ℝ) ∂μ) - (∫ p, ratio p ∂μ))) :
    μ Set.univ = 0 := by
  let q := Real.exp (-m)
  have hr : ∀ᵐ p ∂μ, q < ratio p ∧ ratio p < 1 := by
    filter_upwards [hs] with p hp
    exact ⟨Real.exp_lt_exp.mpr (neg_lt_neg hp.2), Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp.1)⟩
  have hq : 0 < q := Real.exp_pos _
  have hc : Continuous ratio := by unfold ratio; fun_prop
  have h₀ : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have h₁ : Integrable ratio μ := by
    refine h₀.mono' hc.aestronglyMeasurable ?_
    filter_upwards [hr] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (hq.trans hp.1)]
    exact hp.2.le
  have h₂ : Integrable (fun p => ratio p ^ 2) μ := by
    refine h₀.mono' (hc.pow 2).aestronglyMeasurable ?_
    filter_upwards [hr] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff₀ (hq.trans hp.1).le).mpr hp.2.le
  let f := fun p => (ratio p - ratio p ^ 2) - q * (1 - ratio p)
  have hf : Integrable f μ := (h₁.sub h₂).sub ((h₀.sub h₁).const_mul q)
  have hp : ∀ᵐ p ∂μ, 0 < f p := by
    filter_upwards [hr] with p h
    unfold f
    nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  have hn := hp.mono (fun _ h => h.le)
  have hz : ∫ p, f p ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    have ha : Integrable (fun p => ratio p - ratio p ^ 2) μ := h₁.sub h₂
    have hb : Integrable (fun p => q * (1 - ratio p)) μ := (h₀.sub h₁).const_mul q
    unfold f
    rw [integral_sub ha hb, integral_sub h₁ h₂,
      integral_const_mul, integral_sub h₀ h₁]
    exact sub_nonpos.mpr ht
  have ha : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hp, (integral_eq_zero_iff_of_nonneg_ae hn hf).mp hz] with p h e
    exact h.ne' e
  simpa using ae_iff.mp ha

theorem empty_band {H : YM.Hilbert} (M : PVM H E4) {m : ℝ}
    (ht : ∀ x : H, (∫ p, ratio p ∂M.diagonal x) - (∫ p, ratio p ^ 2 ∂M.diagonal x) ≤
      Real.exp (-m) * ((∫ _ : E4, (1:ℝ) ∂M.diagonal x) - (∫ p, ratio p ∂M.diagonal x))) :
    M.region (band m) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  let y := M.region (band m) x
  have hs := band_m m
  have ha : ∀ᵐ p ∂M.diagonal y, p ∈ band m := by
    apply ae_iff.mpr
    change M.diagonal y (band m)ᶜ = 0
    rw [M.null_pair hs.compl]
    unfold y
    rw [← ContinuousLinearMap.comp_apply, M.joins hs.compl hs, Set.compl_inter_self, M.none]
    rfl
  have hy := (M.null_pair MeasurableSet.univ y).mp (band_zero _ ha (ht y))
  rw [M.all] at hy
  exact hy

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
