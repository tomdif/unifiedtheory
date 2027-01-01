import Mathlib

namespace YangMillsMassGap.WilsonReflectionWalkCompression

open scoped BigOperators InnerProductSpace

/-- Twice the unnormalized variance written as a sum of squared
distances. The time orbit of a reflection walk is one application. -/
theorem pair_displacement {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) :
    (∑ i, ∑ j, ‖v i - v j‖^2) =
      2 * (Fintype.card ι : ℝ) * (∑ i, ‖v i‖^2) - 2 * ‖∑ i, v i‖^2 := by
  simp_rw [norm_sub_sq_real]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum]
  ring

/-- Chebyshev polynomials of the first kind at a matrix C, written with
the recurrence acting on the right. -/
def walkPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | 1 => C
  | n+2 => walkPolynomial C (n+1) * (C+C) - walkPolynomial C n

/-- Compression of a walk with two reflecting subspaces. The one-step
recursion is stated on the lifted input V so dimensions can differ. -/
theorem compression {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (C : Matrix κ κ ℝ)
    (h0 : V.transpose * V = 1) (h1 : V.transpose * U * V = C)
    (hstep : U^2 * V + V = U * V * (C+C)) :
    ∀ n, V.transpose * U^n * V = walkPolynomial C n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa [walkPolynomial] using h0
  | one => simpa [walkPolynomial] using h1
  | more n ih ih1 =>
    have hs := congrArg (fun X : Matrix ι κ ℝ => V.transpose * U^n * X) hstep
    change V.transpose * U^n * (U^2 * V + V) = V.transpose * U^n * (U * V * (C+C)) at hs
    rw [Matrix.mul_add] at hs
    have hleft : V.transpose * U^n * (U^2 * V) = V.transpose * U^(n+2) * V := by
      rw [pow_add]
      simp only [Matrix.mul_assoc]
    have hright : V.transpose * U^n * (U * V * (C+C)) =
        (V.transpose * U^(n+1) * V) * (C+C) := by
      rw [pow_succ]
      simp only [Matrix.mul_assoc]
    rw [hleft, hright, ih, ih1] at hs
    exact eq_sub_of_add_eq hs

end YangMillsMassGap.WilsonReflectionWalkCompression

#print axioms YangMillsMassGap.WilsonReflectionWalkCompression.pair_displacement
#print axioms YangMillsMassGap.WilsonReflectionWalkCompression.compression
