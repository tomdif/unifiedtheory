import Mathlib

/-! Hilbert space estimates for Wilson cut scores and the cost of refreshing
cycles in a spatial graph. The Wilson measure estimates are in the research note. -/

open scoped BigOperators RealInnerProductSpace

namespace UnifiedTheory.Clay.YangMills.WilsonCutScoreAndGraphBounds

/-- A bound on linear combinations of centered scores bounds the sum of all
their squared responses by the variance of the observable. -/
theorem centered_score_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f u : E) (score : ι → E) (B : ℝ)
    (hu : ‖u‖ = 1) (hz : ∀ i, inner ℝ u (score i) = 0)
    (hB : 0 ≤ B) (hbound : ∀ a : ι → ℝ,
      ‖∑ i, a i • score i‖^2 ≤ B * ∑ i, (a i)^2) :
    ∑ i, (inner ℝ f (score i))^2 ≤ B * (‖f‖^2 - (inner ℝ f u)^2) := by
  let a : ι → ℝ := fun i => inner ℝ f (score i)
  let v := f - (inner ℝ f u) • u
  let z := ∑ i, a i • score i
  have hvar : ‖v‖^2 = ‖f‖^2 - (inner ℝ f u)^2 := by
    dsimp [v]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hpair : inner ℝ v z = ∑ i, (a i)^2 := by
    simp [z, v, a, inner_sum, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, hz, pow_two]
  have hcs := real_inner_mul_inner_self_le v z
  rw [hpair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have hprod := mul_le_mul_of_nonneg_left (hbound a) (sq_nonneg ‖v‖)
  change ‖v‖^2 * ‖z‖^2 ≤ _ at hprod
  have h := hcs.trans hprod
  change (∑ i, (a i)^2) ≤ _
  rw [← hvar]
  by_cases hpos : 0 < ∑ i, (a i)^2
  · apply le_of_mul_le_mul_right _ hpos
    nlinarith only [h]
  · exact (le_of_not_gt hpos).trans (mul_nonneg hB (sq_nonneg _))

/-- The small-cycle filling estimate and the arbitrary-holonomy estimate
meet at cycle length t when the coupling is t^4. -/
theorem cycle_cost_tradeoff {d k t : ℝ} (hd : 0 ≤ d) (hk : 0 < k)
    (ht : 0 ≤ t) : min (d^4) (t^4) / k ≤ t^3 * (d/k) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hk.le
  by_cases h : d ≤ t
  · calc min (d^4) (t^4) ≤ d^4 := min_le_left _ _
         _ = d^3 * d := by ring
         _ ≤ t^3 * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd h 3) hd
  · calc min (d^4) (t^4) ≤ t^4 := min_le_right _ _
         _ = t^3 * t := by ring
         _ ≤ t^3 * d := mul_le_mul_of_nonneg_left (le_of_not_ge h) (pow_nonneg ht _)

/-- Sequential updates may use different edges. Contraction and the
individual errors at one reference law suffice for the whole sweep. -/
theorem sequential_refresh_error {X : Type*} [PseudoMetricSpace X]
    (p : X) (K : ℕ → X → X) (x : ℕ → X) (err : ℕ → ℝ) (hx : x 0 = p)
    (hnext : ∀ i, x (i+1) = K i (x i)) (hK : ∀ i y z, dist (K i y) (K i z) ≤ dist y z)
    (he : ∀ i, dist (K i p) p ≤ err i) (n : ℕ) :
    dist (x n) p ≤ ∑ i ∈ Finset.range n, err i := by
  induction n with
  | zero => simp [hx]
  | succ i ih =>
    rw [Finset.sum_range_succ, hnext]
    exact (dist_triangle _ (K i p) _).trans (add_le_add ((hK i _ _).trans ih) (he i))

/-- Responses priced by two-tick heat loss accumulate inside any enclosing
guard block, including blocks with an odd number of ticks. -/
theorem block_heat_response (heat response : ℕ → ℝ) (hheat : Antitone heat)
    (hstep : ∀ i, response i ≤ heat (2*i) - heat (2*(i+1)))
    {n ticks : ℕ} (hclock : 2*n ≤ ticks) :
    ∑ i ∈ Finset.range n, response i ≤ heat 0 - heat ticks := by
  have h (k : ℕ) : ∑ i ∈ Finset.range k, response i ≤ heat 0 - heat (2*k) := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep j]
  exact (h n).trans (sub_le_sub_left (hheat hclock) _)

end UnifiedTheory.Clay.YangMills.WilsonCutScoreAndGraphBounds
