import Mathlib

namespace YangMillsMassGap.DiffusiveCutComparison

open scoped InnerProductSpace BigOperators

/-- The Dirichlet norm of any finitely filtered sequence of mutually
orthogonal one-update residuals, including a staggered time sum. -/
theorem residual_filter {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → V) (c : ι → ℝ)
    (ho : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0) :
    ‖∑ i, c i • u i‖^2 = ∑ i, (c i)^2 * ‖u i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, ho i j (Ne.symm hji)]
    ring
  · simp

/-- The square-root update budget follows upon balancing the averaging
window, with the two inequalities on L recording its rounding. -/
theorem diffusive_loss_bound {loss h D L N : ℝ}
    (hloss : 0 ≤ loss) (hh : 0 ≤ h) (hD : D ≤ h)
    (hN : 0 < N) (hL : Real.sqrt N ≤ L) (hround : L - 1 ≤ Real.sqrt N)
    (havg : Real.sqrt loss ≤ Real.sqrt ((L-1)*h) + Real.sqrt (N*D/L)) :
    loss ≤ 4 * Real.sqrt N * h := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hp : 0 < L := hs.trans_le hL
  have ha := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hround hh)
  have hb : N*D/L ≤ Real.sqrt N * h := by
    apply (div_le_iff₀ hp).mpr
    calc
      N*D ≤ N*h := mul_le_mul_of_nonneg_left hD hN.le
      _ = (Real.sqrt N * h) * Real.sqrt N := by
        rw [mul_right_comm, ← sq, Real.sq_sqrt hN.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (mul_nonneg hs.le hh)
  have hroot := Real.sqrt_le_sqrt hb
  have hsum : Real.sqrt loss ≤ 2 * Real.sqrt (Real.sqrt N * h) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg loss) hsum 2
  rw [Real.sq_sqrt hloss, mul_pow, Real.sq_sqrt (mul_nonneg hs.le hh)] at hsq
  linarith

/-- Combining the alternating and zero-frequency tests for a transfer
eigenvector bounds the auxiliary gap by the squared mass multiplier. -/
theorem two_frequency_gap_bound {r γ D : ℝ} (hr : 0 ≤ r) (h1 : r < 1)
    (hzero : γ * (1+r) ≤ D * (1-r)) (halt : D * (1+r) ≤ 1-r) :
    γ ≤ ((1-r)/(1+r))^2 := by
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1+r))).mpr
  have a := mul_le_mul_of_nonneg_right hzero (by linarith : 0 ≤ 1+r)
  have b := mul_le_mul_of_nonneg_right halt (sub_nonneg.mpr h1.le)
  nlinarith only [a,b]

end YangMillsMassGap.DiffusiveCutComparison

#print axioms YangMillsMassGap.DiffusiveCutComparison.residual_filter
#print axioms YangMillsMassGap.DiffusiveCutComparison.diffusive_loss_bound
#print axioms YangMillsMassGap.DiffusiveCutComparison.two_frequency_gap_bound
