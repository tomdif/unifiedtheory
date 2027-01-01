import Mathlib.Probability.Moments.Variance

/-! Comparison of the actual marginal variance costs when a buffered
conditional Wilson law is compared to independent tube bridges. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace UnifiedTheory.Clay.YangMills.WilsonBufferedVarianceComparison

variable {X : Type*} [MeasurableSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A bounded likelihood ratio transfers the variance of an arbitrary
real square-integrable observable with a single power of the ratio. -/
theorem variance_le_of_domination (C : ℝ≥0) (hle : μ ≤ C • ν)
    {f : X → ℝ} (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν) :
    variance f μ ≤ (C : ℝ) * variance f ν := by
  let m := ∫ x, f x ∂ν
  have hi : Integrable (fun x => (f x - m)^2) ν :=
    (hν.sub (memLp_const m)).integrable_sq
  have hm := integral_mono_measure hle
    (Filter.Eventually.of_forall (fun x => sq_nonneg (f x - m))) hi.smul_measure_nnreal
  rw [integral_smul_nnreal_measure] at hm
  calc
    variance f μ = variance (fun x => f x - m) μ :=
      (variance_sub_const hμ.aestronglyMeasurable m).symm
    _ ≤ ∫ x, (f x - m)^2 ∂μ :=
      variance_le_expectation_sq (hμ.aestronglyMeasurable.sub aestronglyMeasurable_const)
    _ ≤ (C : ℝ) * ∫ x, (f x - m)^2 ∂ν := hm
    _ = (C : ℝ) * variance f ν := by
      rw [variance_eq_integral hν.aemeasurable]

/-- A reference bound on the centered difference of two endpoint
observables transfers with two likelihood factors. Applied to both
signs and to rescaled observables it gives a maximal-correlation bound. -/
theorem transfer_centered_difference (C : ℝ≥0)
    (hμν : μ ≤ C • ν) (hνμ : ν ≤ C • μ)
    {f g : X → ℝ} (hfμ : MemLp f 2 μ) (hgμ : MemLp g 2 μ)
    (hfν : MemLp f 2 ν) (hgν : MemLp g 2 ν)
    {c : ℝ} (hc : 0 ≤ c)
    (href : c * (variance f ν + variance g ν) ≤ variance (f-g) ν) :
    c * (variance f μ + variance g μ) ≤ (C : ℝ)^2 * variance (f-g) μ := by
  have hf := variance_le_of_domination C hμν hfμ hfν
  have hg := variance_le_of_domination C hμν hgμ hgν
  have hd := variance_le_of_domination C hνμ (hfν.sub hgν) (hfμ.sub hgμ)
  calc
    _ ≤ c * ((C : ℝ) * variance f ν + (C : ℝ) * variance g ν) :=
      mul_le_mul_of_nonneg_left (add_le_add hf hg) hc
    _ = (C : ℝ) * (c * (variance f ν + variance g ν)) := by ring
    _ ≤ (C : ℝ) * variance (f-g) ν := mul_le_mul_of_nonneg_left href C.coe_nonneg
    _ ≤ (C : ℝ) * ((C : ℝ) * variance (f-g) μ) :=
      mul_le_mul_of_nonneg_left hd C.coe_nonneg
    _ = _ := by ring

end UnifiedTheory.Clay.YangMills.WilsonBufferedVarianceComparison

namespace UnifiedTheory.Clay.YangMills.WilsonBufferedAction

/-- Compare free and pinned terminal costs by following an optimal free
step. If each step pays at least a fraction of the remaining free
price, the relative terminal discrepancy decreases geometrically. -/
theorem pinned_price_le_free {X : Type*} (free pinned : ℕ → X → ℝ)
    (step : X → X → ℝ) (c K : ℝ) (hc : c ≤ 1) (hK : 0 ≤ K)
    (hone : ∀ x, pinned 1 x ≤ (1 + K) * free 1 x)
    (htrial : ∀ n x y, pinned (n+2) x ≤ step x y + pinned (n+1) y)
    (hmin : ∀ n x, ∃ y, free (n+2) x = step x y + free (n+1) y ∧
      c * free (n+2) x ≤ step x y) :
    ∀ n x, pinned (n+1) x ≤ (1 + K * (1-c)^n) * free (n+1) x := by
  intro n
  induction n with
  | zero => simpa using hone
  | succ n ih =>
    intro x
    obtain ⟨y, hxy, hpay⟩ := hmin n x
    have hrem : free (n+1) y ≤ (1-c) * free (n+2) x := by
      linarith only [hxy, hpay]
    have hprod := mul_le_mul_of_nonneg_left hrem
      (mul_nonneg hK (pow_nonneg (sub_nonneg.mpr hc) n))
    calc
      pinned (n+2) x ≤ step x y + pinned (n+1) y := htrial n x y
      _ ≤ step x y + (1 + K * (1-c)^n) * free (n+1) y :=
        add_le_add le_rfl (ih y)
      _ = free (n+2) x + K * (1-c)^n * free (n+1) y := by rw [hxy]; ring
      _ ≤ free (n+2) x + K * (1-c)^n * ((1-c) * free (n+2) x) :=
        add_le_add le_rfl hprod
      _ = _ := by rw [pow_succ]; ring

end UnifiedTheory.Clay.YangMills.WilsonBufferedAction
