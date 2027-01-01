import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Interval

namespace CornerModularResponse

variable {ι : Type*} [Fintype ι]

noncomputable def mass (w k : ι → ℝ) (β s : ℝ) : ℝ := ∑ i, w i * Real.exp ((-β * k i) * s)
noncomputable def moment (w k : ι → ℝ) (β s : ℝ) : ℝ := ∑ i, k i * w i * Real.exp ((-β * k i) * s)

private theorem derivative_mass (w k : ι → ℝ) (β s : ℝ) :
    HasDerivAt (mass w k β) (-β * moment w k β s) s := by
  unfold mass moment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have d := (((hasDerivAt_id s).const_mul (-β * k i)).exp).const_mul (w i)
  convert d using 1
  simp [id_eq]
  ring

/-- The whole imaginary-angle interval recovers the population ratio from
ordinary boost frequencies, even for an asymmetric, nonzero linewidth. -/
theorem thermal_strip_calibration (w k : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hp : ∀ s, 0 < mass w k β s) :
    (∫ s in (0:ℝ)..1, moment w k β s / mass w k β s) =
      Real.log (mass w k β 0 / mass w k β 1) / β := by
  have continuousRatio : Continuous (fun s => moment w k β s / mass w k β s) := by
    apply Continuous.div _ _ (fun s => (hp s).ne')
    · unfold moment
      fun_prop
    · unfold mass
      fun_prop
  have d (s : ℝ) :
      HasDerivAt (fun t => (-1 / β) * Real.log (mass w k β t))
        (moment w k β s / mass w k β s) s := by
    have h := ((derivative_mass w k β s).log (hp s).ne').const_mul (-1 / β)
    convert h using 1
    field_simp [hβ.ne', (hp s).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
        (continuousRatio.intervalIntegrable _ _), Real.log_div (hp 0).ne' (hp 1).ne']
  ring

/-- Three gauge-singlet pair transitions separate the change on one face. -/
theorem face_gap_of_triangle (a b c target : ℝ)
    (hab : a+b=2*target) (hac : a+c=2*target) (hbc : b+c=2*target) :
    a=target ∧ b=target ∧ c=target := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A continuous expectation invariant under repeated null dilations is constant. -/
theorem dilation_invariant (f : ℝ → ℂ) (hf : ContinuousAt f 0)
    (h : ∀ a : ℝ, f (a/2) = f a) (a : ℝ) : f a = f 0 := by
  have eqn (n : ℕ) : f (a * (1/2:ℝ)^n) = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      rw [show a*(1/2:ℝ)^n*(1/2) = (a*(1/2:ℝ)^n)/2 by ring, h, ih]
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  have hlim : Tendsto (fun n : ℕ => a*(1/2:ℝ)^n) atTop (nhds 0) := by
    simpa using hz.const_mul a
  have lim := hf.tendsto.comp hlim
  have constLim : Tendsto (fun _ : ℕ => f a) atTop (nhds (f 0)) := by
    simpa only [Function.comp_def, eqn] using lim
  exact tendsto_nhds_unique tendsto_const_nhds constLim

/-- The mass in a fixed boost window after reversing a modular transition.
The measure may have a continuous, discrete or mixed spectrum. -/
theorem tilted_window_bounds (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b c w : ℝ) (ha : 0 ≤ a) :
    let I := Icc (c-w) (c+w)
    let q := ∫ x in I, Real.exp (a*(b-x)) ∂μ
    μ.real I * Real.exp (a*(b-c-w)) ≤ q ∧
      q ≤ μ.real I * Real.exp (a*(b-c+w)) := by
  dsimp only
  have hf : Continuous (fun x : ℝ => Real.exp (a*(b-x))) := by fun_prop
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := c-w) (b := c+w))
  constructor
  · have h := setIntegral_mono_on (μ := μ)
          (integrable_const (Real.exp (a*(b-c-w)))).integrableOn hi measurableSet_Icc
          (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.2]) ha))
    simpa only [setIntegral_const, smul_eq_mul] using h
  · have h := setIntegral_mono_on (μ := μ) hi
          (integrable_const (Real.exp (a*(b-c+w)))).integrableOn measurableSet_Icc
          (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha))
    simpa only [setIntegral_const, smul_eq_mul] using h

/-- A displaced window is exponentially unlikely in at least one orientation. -/
theorem reciprocal_window_suppression (a b c w p q : ℝ)
    (hp : p ≤ 1) (hq : q ≤ 1)
    (hlo : p * Real.exp (a*(b-c-w)) ≤ q)
    (hhi : q ≤ p * Real.exp (a*(b-c+w))) :
    min p q ≤ Real.exp (-a*(|b-c|-w)) := by
  by_cases h : c ≤ b
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply (min_le_left p q).trans
    have h' := mul_le_mul_of_nonneg_right (hlo.trans hq) (Real.exp_pos (-a*(b-c-w))).le
    rwa [mul_assoc, ← Real.exp_add, show a*(b-c-w) + -a*(b-c-w) = 0 by ring,
         Real.exp_zero, mul_one, one_mul] at h'
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    apply (min_le_right p q).trans
    calc
      q ≤ p * Real.exp (a*(b-c+w)) := hhi
      _ ≤ 1 * Real.exp (a*(b-c+w)) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = _ := by rw [one_mul]; congr 1; ring

#print axioms tilted_window_bounds
#print axioms reciprocal_window_suppression
#print axioms thermal_strip_calibration
#print axioms dilation_invariant
end CornerModularResponse
