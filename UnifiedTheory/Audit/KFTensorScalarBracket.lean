import Mathlib.Tactic

/-! Local coefficient identities used in the continuum bracket calculation.
The functional differentiation and integration by parts are given in the accompanying derivation. -/

namespace KFTensorScalarBracket

open scoped BigOperators

theorem scalarBracketJet (l n m dn dm y d dd : ℝ) :
    (l / 2 * (dn * d + n * dd)) * (-l / 2 * m * y) -
    (-l / 2 * n * y) * (l / 2 * (dm * d + m * dd)) =
    l ^ 2 / 4 * (n * dm - m * dn) * y * d := by ring

theorem lapseWitness (n dn z : ℝ) : n * (n + z * dn) - z * n * dn = n ^ 2 := by ring

theorem scalarWitness (l e z : ℝ) :
    l * e ^ 2 / 2 + 3 * l ^ 3 * e ^ 4 * z ^ 2 / 8 -
    l / 4 * (2 * e ^ 2 + 3 / 2 * (l * e ^ 2 * z) ^ 2) = 0 := by ring

theorem witnessCoefficientPositive {l e : ℝ} (hl : l ≠ 0) (he : e ≠ 0) :
    0 < l ^ 2 * e ^ 2 / 4 := by positivity

/-- In the integrated sixth-order coefficient the nested Newton term equals
the local potential-squared term by self-adjointness of the Newton kernel. -/
theorem vacuumSixthOrderDifference (integralTA2 : ℝ) :
    ((28 + 49) / 2 - (7 / 2 : ℝ) ^ 2 / 2) * integralTA2 =
      259 / 8 * integralTA2 := by ring

/-- Exact exchange of the two Newton convolutions for any symmetric discrete Green kernel. -/
theorem greenExchange {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (t a : ι → ℝ)
    (symm : ∀ i j, G i j = G j i) :
    (∑ i, t i * ∑ j, G i j * (t j * a j)) =
    ∑ j, (t j * a j) * ∑ i, G j i * t i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [symm i j]
  ring

theorem integratedVacuumGap {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (t a : ι → ℝ)
    (symm : ∀ i j, G i j = G j i) (potential : ∀ i, ∑ j, G i j * t j = a i) :
    (49 * (∑ i, t i * ∑ j, G i j * (t j * a j)) + 28 * (∑ i, t i * (a i)^2)) / 2 -
        49 / 8 * (∑ i, t i * (a i)^2) = 259 / 8 * (∑ i, t i * (a i)^2) := by
  rw [greenExchange G t a symm]
  simp_rw [potential, mul_assoc, ← sq]
  ring

/-- Coefficient of the independent divergences in the geometric lapse bracket. -/
theorem kineticCoefficients (a u eta : ℝ)
    (h : ∀ d t : ℝ, a * u * (d - (1 - 2 * eta) * t) = d) :
    a * u = 1 ∧ eta = 1 / 2 := by
  have h1 := h 1 0
  have h2 := h 0 1
  simp at h1
  rw [h1] at h2
  constructor
  · exact h1
  · linarith

end KFTensorScalarBracket
