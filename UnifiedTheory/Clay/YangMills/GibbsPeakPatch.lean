/- A local patch near a density maximum gives a normalized Gibbs variance
floor. The conditional partition is bounded by its peak, so the estimate
pays only the action cost on the patch, without a global oscillation cost. -/
import UnifiedTheory.Clay.YangMills.CompactLikelihoodVariance
import UnifiedTheory.Clay.YangMills.CompactGibbsContinuity

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.GibbsPeakPatch
noncomputable section
open MeasureTheory ProbabilityTheory CompactDensityEntropy

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem peak_partition (A : X → ℝ) (hA : Continuous A) (a : X)
    (ha : ∀ x, A a ≤ A x) : (∫ x, Real.exp (-A x) ∂μ) ≤ Real.exp (-A a) := by
  have h := integral_mono (continuous_integrable μ _ (Real.continuous_exp.comp hA.neg))
    (integrable_const (Real.exp (-A a))) (fun x => Real.exp_le_exp.mpr (neg_le_neg (ha x)))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem patch_numerator (A f : X → ℝ) (hA : Continuous A) (hf : Continuous f)
    (E : Set X) (hE : MeasurableSet E) (m d c : ℝ) (hd : 0 ≤ d)
    (hcost : ∀ x ∈ E, A x ≤ c) (hfar : ∀ x ∈ E, d ≤ |f x - m|) :
    Real.exp (-c)*d^2*μ.real E ≤ ∫ x, Real.exp (-A x)*(f x-m)^2 ∂μ := by
  let g := E.indicator (fun _ : X => Real.exp (-c)*d^2)
  have hg : Integrable g μ := (integrable_const _).indicator hE
  have hi := continuous_integrable μ (fun x => Real.exp (-A x)*(f x-m)^2)
    ((Real.continuous_exp.comp hA.neg).mul ((hf.sub continuous_const).pow 2))
  have h := integral_mono hg hi (fun x => by
    by_cases hx : x ∈ E
    · simp only [g, Set.indicator_of_mem hx]
      have hw := Real.exp_le_exp.mpr (neg_le_neg (hcost x hx))
      have hs : d^2 ≤ (f x-m)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hd (hfar x hx) 2
      exact mul_le_mul hw hs (sq_nonneg d) (Real.exp_pos _).le
    · simp only [g, Set.indicator_of_notMem hx]
      positivity)
  have he : (∫ x, g x ∂μ) = Real.exp (-c)*d^2*μ.real E := by
    rw [show g = E.indicator (fun _ : X => Real.exp (-c)*d^2) from rfl,
      integral_indicator hE, setIntegral_const, smul_eq_mul]
    ring
  rwa [he] at h

/-- No lower bound on the full Gibbs partition or global density is needed. -/
theorem centered_lower (A f : X → ℝ) (hA : Continuous A) (hf : Continuous f)
    (a : X) (ha : ∀ x, A a ≤ A x) (E : Set X) (hE : MeasurableSet E)
    (m d C : ℝ) (hd : 0 ≤ d) (hcost : ∀ x ∈ E, A x ≤ A a + C)
    (hfar : ∀ x ∈ E, d ≤ |f x - m|) :
    Real.exp (-C)*d^2*μ.real E ≤
      ∫ x, (f x-m)^2 ∂CompactGibbsContinuity.law μ A := by
  have hz := CompactGibbsContinuity.partition_positive μ A hA
  have hu := peak_partition μ A hA a ha
  have hn := patch_numerator μ A f hA hf E hE m d (A a + C) hd hcost hfar
  rw [CompactGibbsContinuity.law,
    LocalGibbsComparison.weighted_integral μ (fun x => Real.exp (-A x))
    (Real.continuous_exp.comp hA.neg).measurable (fun x => (Real.exp_pos _).le) hz]
  apply (le_div_iff₀ hz).mpr
  calc
    _ ≤ (Real.exp (-C)*d^2*μ.real E)*Real.exp (-A a) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = Real.exp (-(A a + C))*d^2*μ.real E := by
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ _ := hn

theorem variance_lower (A f : X → ℝ) (hA : Continuous A) (hf : Continuous f)
    (a : X) (ha : ∀ x, A a ≤ A x) (E : Set X) (hE : MeasurableSet E)
    (d C : ℝ) (hd : 0 ≤ d) (hcost : ∀ x ∈ E, A x ≤ A a + C)
    (hfar : ∀ x ∈ E, d ≤ |f x - ∫ y, f y ∂CompactGibbsContinuity.law μ A|) :
    Real.exp (-C)*d^2*μ.real E ≤ variance f (CompactGibbsContinuity.law μ A) := by
  rw [variance_eq_integral hf.measurable.aemeasurable]
  exact centered_lower μ A f hA hf a ha E hE _ d C hd hcost hfar

end
end UnifiedTheory.Clay.YangMills.GibbsPeakPatch
