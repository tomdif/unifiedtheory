import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Scalar estimates for the signed electric insertion on a spatial matching.
The Wilson character law and the marginal lower bound are analytic inputs. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonMatchingCancellation

open MeasureTheory
open scoped BigOperators

/-- A signed resolution of mass one pays twice the mass of any specified
negative subcollection when absolute values are taken. -/
theorem negative_mass_cost {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (s : Finset ι) (total : ∑ i, w i = 1) :
    1 - 2 * ∑ i ∈ s, w i ≤ ∑ i, |w i| := by
  classical
  have h : ∑ i, (if i ∈ s then -w i else w i) ≤ ∑ i, |w i| := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact neg_le_abs _
    · exact le_abs_self _
  have heq : (∑ i, (if i ∈ s then -w i else w i)) =
      (∑ i, w i) - 2 * ∑ i ∈ s, w i := by
    have hrewrite (i : ι) : (if i ∈ s then -w i else w i) =
        w i - 2 * (if i ∈ s then w i else 0) := by split_ifs <;> ring
    simp_rw [hrewrite]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_ite_mem]
  rwa [heq, total] at h

/-- Marginal expected log costs imply an exponential lower bound for the
expected product under the original joint law, including dependent edges. -/
theorem expected_product_lower_bound {Ω Edge : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (edges : Finset Edge)
    (logCost : Edge → Ω → ℝ) (c : ℝ)
    (integrableLog : ∀ e ∈ edges, Integrable (logCost e) μ)
    (integrableCost : Integrable (fun x => ∏ e ∈ edges, Real.exp (logCost e x)) μ)
    (marginal : ∀ e ∈ edges, c ≤ ∫ x, logCost e x ∂μ) :
    Real.exp (edges.card * c) ≤ ∫ x, ∏ e ∈ edges, Real.exp (logCost e x) ∂μ := by
  have hsum : (edges.card : ℝ) * c ≤ ∫ x, ∑ e ∈ edges, logCost e x ∂μ := by
    rw [integral_finset_sum _ integrableLog]
    simpa using Finset.sum_le_sum marginal
  have hexp : Integrable (Real.exp ∘ fun x => ∑ e ∈ edges, logCost e x) μ := by
    change Integrable (fun x => Real.exp (∑ e ∈ edges, logCost e x)) μ
    simpa only [Real.exp_sum] using integrableCost
  have hJensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    (integrable_finset_sum _ integrableLog) hexp
  exact (Real.exp_le_exp.mpr hsum).trans (by simpa only [Real.exp_sum] using hJensen)

end UnifiedTheory.Clay.YangMills.WilsonMatchingCancellation
