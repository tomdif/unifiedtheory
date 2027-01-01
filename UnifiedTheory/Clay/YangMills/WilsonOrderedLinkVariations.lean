import Mathlib.Tactic

/-! Two identities in the ordered spatial variation of the Wilson cut. -/

namespace UnifiedTheory.Clay.YangMills.WilsonOrderedLinkVariations

open Finset

/-- The signed trace of a squared block lower triangular derivative
sees only each link's derivative in its own tangent directions. -/
theorem ordered_trace_square {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
    (D : ι → κ → ι → κ → ℝ)
    (ordered : ∀ i j, i < j → ∀ u v, D i u j v = 0) :
    (∑ i, ∑ j, ∑ u, ∑ v, D i u j v * D j v i u) =
      ∑ i, ∑ u, ∑ v, D i u i v * D i v i u := by
  classical
  apply sum_congr rfl
  intro i _
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · simp [ordered j i h]
    · simp [ordered i j h]
  · simp

/-- In the three-component flat-wall mixture, a Chernoff test on each
outer component controls the transition strip even if every sample of
the middle component lies in the strip. -/
theorem flat_wall_strip_bound {r k p₁ p₀ p₂ : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (h₁ : p₁ ≤ k*r) (h₀ : p₀ ≤ 1) (h₂ : p₂ ≤ k*r) :
    (p₁ + 2*r*p₀ + p₂) / (2 + 2*r) ≤ (k + 1)*r := by
  apply (div_le_iff₀ (by positivity : 0 < 2 + 2*r)).mpr
  have hmid := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*r)
  have extra : 0 ≤ (k+1)*r*(2*r) := by positivity
  nlinarith only [h₁, h₂, hmid, extra]

end UnifiedTheory.Clay.YangMills.WilsonOrderedLinkVariations
