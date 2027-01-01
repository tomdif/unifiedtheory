import Mathlib

namespace CurvedGravitonProbe

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two chiral curvature invariants have no second or third variation
along a square-zero plane-wave increment. The scalar wave amplitude can
be included in N. -/
theorem invariant_increments (Q N : Matrix n n ℂ) (hn : N * N = 0) :
    ((Q + N)^2).trace = (Q^2).trace + 2 * (Q * N).trace := by
  simp only [pow_two, add_mul, mul_add, hn, Matrix.trace_add, Matrix.trace_zero]
  rw [Matrix.trace_mul_comm N Q]
  ring

theorem cubic_increment (Q N : Matrix n n ℂ) (hn : N * N = 0) :
    ((Q + N)^3).trace = (Q^3).trace + 3 * (Q * Q * N).trace := by
  have hqn : (Q * N * Q).trace = (Q * Q * N).trace :=
    Matrix.trace_mul_cycle Q N Q
  have hnq : (N * Q * Q).trace = (Q * Q * N).trace := by
    rw [Matrix.trace_mul_cycle N Q Q, hqn]
  have hqnn : Q * N * N = 0 := by rw [mul_assoc, hn, mul_zero]
  have hnqn : (N * Q * N).trace = 0 := by
    rw [Matrix.trace_mul_cycle N Q N, hn, zero_mul, Matrix.trace_zero]
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, hn, hqnn,
    zero_mul, Matrix.trace_add, Matrix.trace_zero, hnqn, hqn, hnq]
  ring

/-- The holomorphic second directional derivative at three ratios. -/
theorem holomorphic_hessian (A B C : ℂ)
    (hzero : A = 0) (hplus : A + 2*B + C = 0) (hminus : A - 2*B + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  exact ⟨hzero, by linear_combination (hplus - hminus)/4,
    by linear_combination (hplus + hminus)/2 - hzero⟩

/-- The Hermitian form at ratios zero, one, minus one and i. -/
theorem mixed_hessian (A B C D : ℝ) (hzero : A = 0)
    (hplus : A + 2*B + D = 0) (hminus : A - 2*B + D = 0)
    (himag : A - 2*C + D = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  exact ⟨hzero, by linarith, by linarith, by linarith⟩

/-- The circular-polarization average on a dual pair of Weyl backgrounds. -/
theorem dual_pair_average (c d I uSq vSq : ℝ) :
    ((8*c*I*uSq + 9*d*vSq) + (8*c*(-I)*uSq + 9*d*vSq))/2 = 9*d*vSq := by
  ring

#print axioms invariant_increments
#print axioms cubic_increment
#print axioms holomorphic_hessian
#print axioms mixed_hessian
#print axioms dual_pair_average

end CurvedGravitonProbe
