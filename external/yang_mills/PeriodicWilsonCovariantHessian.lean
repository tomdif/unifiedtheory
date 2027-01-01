import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! Exact summation by parts used for the relative SU(2) connection on a
periodic box. The estimate of the two commutators by plaquette chords is
given in the accompanying analytic proof. -/

open scoped InnerProductSpace BigOperators

namespace PeriodicWilsonCovariantHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def errorTerm (A B : E →L[ℝ] E) (x : E) : ℝ :=
  ⟪A (B x) - B (A x), A (B x)⟫_ℝ -
    ⟪B (A.adjoint (A x)) - A.adjoint (B (A x)), B x⟫_ℝ

theorem pair_identity (A B : E →L[ℝ] E) (x : E) :
    ‖A (B x)‖ ^ 2 =
      ⟪A.adjoint (A x), B.adjoint (B x)⟫_ℝ + errorTerm A B x := by
  unfold errorTerm
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- All off-diagonal errors involve a single commutator of first differences. -/
theorem summed_identity {ι : Type*} [Fintype ι] (D : ι → E →L[ℝ] E) (x : E) :
    ∑ i, ∑ j, ‖D i (D j x)‖ ^ 2 =
      ‖∑ i, (D i).adjoint (D i x)‖ ^ 2 + ∑ i, ∑ j, errorTerm (D i) (D j) x := by
  simp_rw [pair_identity, Finset.sum_add_distrib]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]

#print axioms summed_identity

end PeriodicWilsonCovariantHessian
