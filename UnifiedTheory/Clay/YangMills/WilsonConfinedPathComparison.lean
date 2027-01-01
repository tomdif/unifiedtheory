import Mathlib

/-! Hilbert-space and probability estimates for confined Wilson paths.
The geometric Wilson block estimates are proved in the accompanying note. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace UnifiedTheory.Clay.YangMills.WilsonConfinedPathComparison

/-- The positive and negative parts of a real eigenfunction independently
give lower Rayleigh bounds for the two killed transfers. -/
theorem nodal_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) {p n : E} {r : ℝ} (he : T (p-n) = r • (p-n))
    (ho : inner ℝ p n = 0)
    (hpn : 0 ≤ inner ℝ p (T n)) (hnp : 0 ≤ inner ℝ n (T p)) :
    r * ‖p‖^2 ≤ inner ℝ p (T p) ∧ r * ‖n‖^2 ≤ inner ℝ n (T n) := by
  have hon : inner ℝ n p = 0 := by rw [real_inner_comm, ho]
  have hp := congrArg (fun v => inner ℝ p v) he
  have hn := congrArg (fun v => inner ℝ n v) he
  simp only [map_sub, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, ho, hon, sub_zero, zero_sub, mul_neg] at hp hn
  constructor <;> linarith

/-- A positive quadratic form compressed to an orthonormal pair is at
most its trace. Applying this to I-P bounds the spectral cost of a cut. -/
theorem two_bank_trace_bound {a b c : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*c*x*y + b*y^2) (x y : ℝ) :
    a*x^2 + 2*c*x*y + b*y^2 ≤ (a+b)*(x^2+y^2) := by
  nlinarith only [h (-y) x]

/-- In a stationary Doob path the endpoint term of the logarithmic
change of density cancels, including when the cut amplitudes vary. -/
theorem stationary_log_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (left right : X → ℝ)
    (cost : ℝ) (hl : Integrable left μ) (hr : Integrable right μ)
    (hs : (∫ x, right x ∂μ) = ∫ x, left x ∂μ) :
    (∫ x, cost + right x - left x ∂μ) = cost := by
  have hcr : Integrable (fun x => cost + right x) μ := (integrable_const cost).add hr
  rw [integral_sub hcr hl,
    integral_add (integrable_const cost) hr, integral_const, hs]
  simp

/-- The expected probability of leaving a hard restriction under an
ordinary block update is controlled by its mean negative log probability. -/
theorem refresh_error_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (loss : X → ℝ) {budget : ℝ}
    (hl : Integrable loss μ) (hp : Integrable (fun x => Real.exp (-loss x)) μ)
    (hb : (∫ x, loss x ∂μ) ≤ budget) :
    (∫ x, 1 - Real.exp (-loss x) ∂μ) ≤ 1 - Real.exp (-budget) := by
  have hj := convexOn_exp.map_integral_le (μ := μ)
    (f := fun x => -loss x) Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hl.neg hp
  rw [integral_neg] at hj
  have hle := (Real.exp_le_exp.mpr (neg_le_neg hb)).trans hj
  rw [integral_sub (integrable_const (1 : ℝ)) hp, integral_const]
  simpa using sub_le_sub_left hle 1

/-- A common local reference leaves a quantitative error for any
decision rule distinguishing the two confined ensembles. -/
theorem local_testing_floor {w p error₁ error₂ miss₁ miss₂ : ℝ}
    (h₁ : w*(1-p)-error₁ ≤ miss₁) (h₂ : w*p-error₂ ≤ miss₂) :
    w-error₁-error₂ ≤ miss₁+miss₂ := by linarith

/-- The loss of the better classified sign cannot be small when both
survival radii are bounded by their complementary Haar probabilities. -/
theorem complementary_survival_bound {r p ζ : ℝ}
    (h₁ : r ≤ Real.exp ζ * p) (h₂ : r ≤ Real.exp ζ * (1-p)) :
    r ≤ Real.exp ζ / 2 := by linarith

/-- Two positive constrained pressure tangents separated in mean action
force an ordinary, homogeneous pressure second difference. -/
theorem pressure_curvature_from_separated_means {F : ℝ → ℝ}
    {b d eta upper lower separation : ℝ} (hd : 0 ≤ d)
    (hupper : F b - eta + d*upper ≤ F (b-d))
    (hlower : F b - eta - d*lower ≤ F (b+d))
    (hs : separation ≤ upper-lower) :
    d*separation-2*eta ≤ F (b+d)+F (b-d)-2*F b := by
  nlinarith only [hupper, hlower, mul_le_mul_of_nonneg_left hs hd]

/-- Integrating a second difference of a decreasing pressure costs only
the boundary increments. Here g(x) is the increment F(x)-F(x-d). -/
theorem integrated_shift_upper (g : ℝ → ℝ) (hg : Continuous g) {u v d M : ℝ}
    (hd : 0 ≤ d)
    (hleft : ∀ x ∈ Set.Icc u (u+d), -(M*d) ≤ g x)
    (hright : ∀ x ∈ Set.Icc v (v+d), g x ≤ 0) :
    (∫ x in u..v, g (x+d) - g x) ≤ M*d^2 := by
  have hi (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have hcshift : Continuous (fun x : ℝ => g (x+d)) := by fun_prop
  have hshift := hcshift.intervalIntegrable (μ := volume) u v
  rw [intervalIntegral.integral_sub hshift (hi u v),
    intervalIntegral.integral_comp_add_right]
  have hsum₁ := intervalIntegral.integral_add_adjacent_intervals (hi u (u+d)) (hi (u+d) (v+d))
  have hsum₂ := intervalIntegral.integral_add_adjacent_intervals (hi u v) (hi v (v+d))
  have hlo := intervalIntegral.integral_mono_on (show u ≤ u+d by linarith)
    (intervalIntegrable_const (c := -(M*d))) (hi u (u+d)) hleft
  have hhi := intervalIntegral.integral_mono_on (show v ≤ v+d by linarith)
    (hi v (v+d)) (intervalIntegrable_const (c := (0 : ℝ))) hright
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  nlinarith only [hlo, hhi, hsum₁, hsum₂]

end UnifiedTheory.Clay.YangMills.WilsonConfinedPathComparison
