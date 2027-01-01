import Mathlib

/-! A finite-kernel bound on the affinity of two swapped thermal cuts. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.TwoCutThermalAffinity

open scoped BigOperators

/-- If a nonnegative two-cut amplitude is dominated by a rank-one
kernel, its fourth Schatten power controls its squared mass. For
symmetric amplitudes the row-Gram squared norm is the four-cycle trace. -/
theorem four_cycle_lower_bound {ι : Type*} [Fintype ι]
    (u : ι → ι → ℝ) (v : ι → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hdom : ∀ i j, u i j ≤ v i * v j) :
    (∑ j, ∑ i, u i j ^ 2) ^ 4 ≤
      (∑ i, v i ^ 2) ^ 4 * ∑ p : ι × ι, (∑ j, u p.1 j * u p.2 j) ^ 2 := by
  classical
  let b (j : ι) := ∑ i, u i j * v i
  let c (p : ι × ι) := ∑ j, u p.1 j * u p.2 j
  let w (p : ι × ι) := v p.1 * v p.2
  have hmass : (∑ j, ∑ i, u i j ^ 2) ≤ ∑ j, b j * v j := by
    apply Finset.sum_le_sum
    intro j _
    dsimp [b]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left (hdom i j) (hu i j)
  have expand (j : ι) : b j ^ 2 = ∑ p : ι × ι, (u p.1 j * u p.2 j) * w p := by
    simp only [b, w, pow_two, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hb : (∑ j, b j ^ 2) = ∑ p, c p * w p := by
    simp_rw [expand, Finset.sum_comm (f := fun j (p : ι × ι) => (u p.1 j * u p.2 j) * w p)]
    simp [c, Finset.sum_mul]
  have hw : (∑ p, w p ^ 2) = (∑ i, v i ^ 2) ^ 2 := by
    simp only [w, Fintype.sum_prod_type, mul_pow]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have cs₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b v
  have cs₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c w
  rw [← hb, hw] at cs₂
  have mass_sq := (pow_le_pow_left₀ (by positivity) hmass 2).trans cs₁
  calc
    _ = ((∑ j, ∑ i, u i j ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ j, b j ^ 2) * ∑ i, v i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) mass_sq 2
    _ = (∑ j, b j ^ 2) ^ 2 * (∑ i, v i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ ((∑ p, c p ^ 2) * (∑ i, v i ^ 2) ^ 2) * (∑ i, v i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right cs₂ (sq_nonneg _)
    _ = _ := by dsimp [c]; ring

end UnifiedTheory.Clay.YangMills.TwoCutThermalAffinity
