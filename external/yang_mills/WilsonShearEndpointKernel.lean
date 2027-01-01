import Mathlib

/-! Finite algebra for the endpoint extremal calculation in
`UndetectedLowEnergyWeightInCalibratedWilsonShearMoments.txt`. -/

namespace YangMillsMassGap.ShearEndpoint

/-- The endpoint kernel sum for shifted Jacobi weight (1-x)^r. -/
theorem endpoint_kernel_sum (r K : ℕ) :
    ∑ i ∈ Finset.range (K+1), (2*i+r+1) * ((i+r).choose r)^2 =
      (r+1) * ((K+r+1).choose (r+1))^2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    set n := k + r + 1
    have he : k+1+r = n := by dsimp [n]; omega
    rw [he, Nat.choose_succ_succ' n r]
    have h := Nat.choose_succ_right_eq n r
    have hn : n-r = k+1 := by dsimp [n]; omega
    rw [hn] at h
    nlinarith only [congrArg (fun v : ℕ => 2 * v * n.choose r) h]

/-- Subtracting a point mass preserves square positivity precisely up to
the normalized point-evaluation bound. No invertibility of a moment matrix
is needed for this equivalence. -/
theorem endpoint_subtraction_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (ev : V →ₗ[ℝ] ℝ) (Q : V → ℝ) (hom : ∀ (t : ℝ) v, Q (t • v) = t^2 * Q v)
    (pos : ∀ v, 0 ≤ Q v) (w : ℝ) :
    (∀ v, w * (ev v)^2 ≤ Q v) ↔ (∀ v, ev v = 1 → w ≤ Q v) := by
  constructor
  · intro h v hv
    simpa [hv] using h v
  · intro h v
    by_cases hz : ev v = 0
    · simpa [hz] using pos v
    · have he : ev ((ev v)⁻¹ • v) = 1 := by simp [hz]
      have hnorm := h _ he
      rw [hom] at hnorm
      calc
        w * (ev v)^2 ≤ ((ev v)⁻¹ ^ 2 * Q v) * (ev v)^2 :=
          mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
        _ = Q v := by field_simp

end YangMillsMassGap.ShearEndpoint

#print axioms YangMillsMassGap.ShearEndpoint.endpoint_kernel_sum
#print axioms YangMillsMassGap.ShearEndpoint.endpoint_subtraction_iff
