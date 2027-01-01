import Mathlib.Tactic

/-! Spectral expansion for the finite real two-copy heat observable.
The entries of `u` are the source coefficients in an energy eigenbasis.
The identities are algebraic and use no gap assumption. -/

namespace UnifiedTheory.Clay.YangMills.WilsonReplicaHeatSupport

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reading the two-copy heat in source coordinates or in energy coordinates
gives the same sum of squares, even for signed source coefficients. -/
theorem replica_heat_expansion (w : ι → ℝ) (r : κ → ℝ) (u : ι → κ → ℝ) :
    ∑ i, ∑ j, w i * w j * (∑ k, r k * u i k * u j k) ^ 2 =
      ∑ k, ∑ l, r k * r l * (∑ i, w i * u i k * u i l) ^ 2 := by
  classical
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ l, ∑ j,
        w i * w j * (r k * u i k * u j k * (r l * u i l * u j l)) := by
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

/-- The detector retains a positive diagonal contribution from every
energy direction seen by the positive source mixture. -/
theorem diagonal_heat_lower (w : ι → ℝ) (r : κ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (u : ι → κ → ℝ) (e : κ) :
    r e ^ 2 * (∑ i, w i * u i e ^ 2) ^ 2 ≤
      ∑ i, ∑ j, w i * w j * (∑ k, r k * u i k * u j k) ^ 2 := by
  classical
  rw [replica_heat_expansion]
  let a := fun k l => r k * r l * (∑ i, w i * u i k * u i l) ^ 2
  have ha : ∀ k l, 0 ≤ a k l := fun k l =>
    mul_nonneg (mul_nonneg (hr k) (hr l)) (sq_nonneg _)
  have h₁ : a e e ≤ ∑ l, a e l :=
    single_le_sum (fun l _ => ha e l) (mem_univ e)
  have h₂ : (∑ l, a e l) ≤ ∑ k, ∑ l, a k l :=
    single_le_sum (fun k _ => sum_nonneg (fun l _ => ha k l)) (mem_univ e)
  simpa [a, sq, mul_assoc] using h₁.trans h₂

end UnifiedTheory.Clay.YangMills.WilsonReplicaHeatSupport
