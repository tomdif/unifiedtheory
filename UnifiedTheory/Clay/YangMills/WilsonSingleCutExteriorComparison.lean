import Mathlib

/-! Likelihood and coupling inequalities for one-cut exterior recovery. -/

open scoped RealInnerProductSpace
open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonSingleCutExteriorComparison

/-- On a typical kinetic output the log-likelihood tilt between
equal-norm configurations has a quadratic displacement cost. -/
theorem kinetic_tilt_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x z y : E) (hn : ‖x‖ = ‖z‖) :
    -‖x-z‖^2/2 - ‖x-z‖*‖y-z‖ ≤ inner ℝ (x-z) y := by
  have hh := neg_le_of_abs_le (abs_real_inner_le_norm (x-z) (y-z))
  rw [inner_sub_right] at hh
  have hd : inner ℝ (x-z) z = -‖x-z‖^2/2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, hn]
    ring
  linarith

/-- The common row mass is at most the sum of the two classification errors. -/
theorem common_density_test {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p q : α → ℝ) (D : Set α) (hD : MeasurableSet D)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    (∫ y, min (p y) (q y) ∂μ) ≤ (∫ y in Dᶜ, p y ∂μ) + ∫ y in D, q y ∂μ := by
  have hm : Integrable (fun y => min (p y) (q y)) μ := hp.inf hq
  rw [← integral_add_compl hD hm]
  have h₁ := integral_mono (μ := μ.restrict D) hm.integrableOn hq.integrableOn
    (fun y => min_le_right (p y) (q y))
  have h₂ := integral_mono (μ := μ.restrict Dᶜ) hm.integrableOn hp.integrableOn
    (fun y => min_le_left (p y) (q y))
  linarith

/-- The matched exteriors either encounter a discarded pair or pay both
rows' crossing probabilities. All probabilities here may be unnormalized. -/
theorem matched_exterior_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (matched good discarded escape : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (hm : Integrable matched μ) (hg : Integrable good μ)
    (hd : Integrable discarded μ) (he : Integrable escape μ)
    (hc : ∀ ω, matched ω ≤ good ω + discarded ω)
    (hr : ∀ ω, p * good ω ≤ escape ω) :
    (∫ ω, matched ω ∂μ) ≤ (∫ ω, discarded ω ∂μ) + (∫ ω, escape ω ∂μ)/p := by
  have h₁ := integral_mono hm (hg.add hd) hc
  have h₂ := integral_mono (hg.const_mul p) he hr
  simp only [Pi.add_apply] at h₁
  rw [integral_add hg hd] at h₁
  rw [integral_const_mul] at h₂
  have h₃ : (∫ ω, good ω ∂μ) ≤ (∫ ω, escape ω ∂μ)/p :=
    (le_div_iff₀ hp).mpr (by linarith)
  linarith

/-- Optimizing the secant bound on total variation when the likelihood
ratio has upper to lower ratio s squared. -/
theorem likelihood_secant_bound (s l : ℝ) (hs : 1 < s) (hl : 0 < l) :
    (s^2*l-1)*(1-l)/(s^2*l-l) ≤ (s-1)/(s+1) := by
  have hd : 0 < s^2*l-l := by
    have hx : 0 < (s-1)*(s+1)*l := mul_pos (mul_pos (by linarith) (by linarith)) hl
    nlinarith
  apply (div_le_div_iff₀ hd (by linarith)).mpr
  have ht : 0 ≤ (s+1)*(s*l-1)^2 := by positivity
  nlinarith only [ht]

end UnifiedTheory.Clay.YangMills.WilsonSingleCutExteriorComparison
