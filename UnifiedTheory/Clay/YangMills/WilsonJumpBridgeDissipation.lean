import Mathlib.Tactic

/-! Algebra of the two positive weights on an intermediate Wilson cut.
The jump identity uses a symmetric reference kernel. Its weighted
transition rates can be asymmetric. -/

namespace UnifiedTheory.Clay.YangMills.WilsonJumpBridgeDissipation

open Finset

variable {ι : Type*} [Fintype ι]

/-- The derivative obtained from the forward weight, the backward weight,
and the backward conditional message is the squared jump difference. -/
theorem jump_bridge_variance_identity (k : ι → ι → ℝ)
    (hsym : ∀ i j, k i j = k j i) (α γ f : ι → ℝ) :
    (∑ i, ∑ j, k i j *
      ((α j - α i) * γ i * f i ^ 2 +
        α i * ((γ j - γ i) * f i ^ 2 - 2 * f i * (γ j * f j - γ i * f i)))) =
    ∑ i, ∑ j, k i j * α i * γ j * (f i - f j) ^ 2 := by
  classical
  have swap : (∑ i, ∑ j, k i j * α j * γ i * f i ^ 2) =
      ∑ i, ∑ j, k i j * α i * γ j * f j ^ 2 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym j i]
  have split (i j : ι) : k i j *
      ((α j - α i) * γ i * f i ^ 2 +
        α i * ((γ j - γ i) * f i ^ 2 - 2 * f i * (γ j * f j - γ i * f i))) =
      k i j * α i * γ j * (f i - f j) ^ 2 +
      (k i j * α j * γ i * f i ^ 2 - k i j * α i * γ j * f j ^ 2) := by ring
  simp_rw [split, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [swap, sub_self, add_zero]

/-- If the density on a fiber is bounded by B, the symmetrized
two-weight jump measure dominates independent conditional resampling. -/
theorem fiber_density_comparison {a c a' c' B : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hc' : 0 ≤ c')
    (h₁ : a * c ≤ B) (h₂ : a' * c' ≤ B) :
    2 * (a*c) * (a'*c') ≤ B * (a*c' + a'*c) := by
  have hB : 0 ≤ B := le_trans (mul_nonneg ha hc) h₁
  have hprod := mul_le_mul h₁ h₂ (mul_nonneg ha' hc') hB
  have hle := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul_self hB] at hle
  let s := Real.sqrt ((a*c) * (a'*c'))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsB : s ≤ B := hle
  have hsq : s ^ 2 = (a*c) * (a'*c') := Real.sq_sqrt (by positivity)
  have havg : 2*s ≤ a*c' + a'*c := by
    by_contra! h
    have hlt := mul_self_lt_mul_self (show 0 ≤ a*c' + a'*c by positivity) h
    nlinarith only [hlt, hsq, sq_nonneg (a*c' - a'*c)]
  have hstep := mul_le_mul_of_nonneg_left hsB (show 0 ≤ 2*s by positivity)
  have hlast := mul_le_mul_of_nonneg_left havg hB
  nlinarith only [hstep, hlast, hsq]

end UnifiedTheory.Clay.YangMills.WilsonJumpBridgeDissipation
