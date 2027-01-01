import Mathlib

/-! Squared-norm estimates for the Wilson tangent transport and its force term. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.HorizontalTransportVariance

open scoped BigOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal centered incoming fluctuations survive arbitrary deterministic
offsets in the conditional second moment of the divergence. Orthogonality
here is in the conditional real L² space. -/
theorem divergence_energy (offset : E) (z : ι → E)
    (centered : ∀ i, inner ℝ offset (z i) = 0)
    (orthogonal : ∀ i j, i ≠ j → inner ℝ (z i) (z j) = 0) :
    ‖offset + ∑ i, z i‖ ^ 2 = ‖offset‖ ^ 2 + ∑ i, ‖z i‖ ^ 2 := by
  classical
  have hsum : ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    calc
      _ = inner ℝ (z i) (z i) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact orthogonal i j (Ne.symm hji)
        · simp
      _ = _ := real_inner_self_eq_norm_sq _
  rw [norm_add_sq_real, inner_sum, hsum]
  simp [centered]

/-- The per-tick squared contraction iterates with no dimension factor
when the input tangent is chosen before the tick. -/
theorem iterated_loss (energy : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ n, energy (n+1) ≤ q * energy n) (n : ℕ) :
    energy n ≤ q^n * energy 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      energy (n+1) ≤ q * energy n := hstep n
      _ ≤ q * (q^n * energy 0) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ]; ring

/-- The force covariance in an eigenfunction Ward identity has a norm
floor whenever the transfer eigenvalue exceeds the geometric rate. -/
theorem force_regeneration_floor (v advected force : E) (level q : ℝ)
    (hlevel : 0 ≤ level) (hward : level • v = advected + force)
    (hbound : ‖advected‖ ≤ q * ‖v‖) :
    (level-q)*‖v‖ ≤ ‖force‖ := by
  have h := norm_add_le advected force
  rw [← hward, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlevel] at h
  linarith

end UnifiedTheory.Clay.YangMills.HorizontalTransportVariance
