import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The Hilbert-space step in the local null-current clock obstruction.
The two vectors at each cell are the two smeared currents applied to the
same normalized state. The input on their imaginary pairing is the local
current commutator. A finite square integral would bound all cell sums by
Bessel's inequality. -/

namespace NullShearClockBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem quadrature_bound (x y : H) :
    2 * |(inner ℂ x y).im| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := (Complex.abs_im_le_norm (inner ℂ x y)).trans (norm_inner_le_norm x y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem cell_bound {N : ℕ} (c : ℝ) (p q : Fin N → H)
    (h : ∀ i, c * N ≤ 2 * |(inner ℂ (p i) (q i)).im|) :
    c * (N : ℝ)^2 ≤ ∑ i, (‖p i‖^2 + ‖q i‖^2) := by
  calc
    c * (N : ℝ)^2 = ∑ _i : Fin N, c * N := by simp; ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (h i).trans (quadrature_bound _ _))

theorem incompatible_with_finite_square (c : ℝ) (hc : 0 < c)
    (p q : (N : ℕ) → Fin N → H)
    (h : ∀ N i, c * N ≤ 2 * |(inner ℂ (p N i) (q N i)).im|) :
    ¬ ∃ B : ℝ, ∀ N, (∑ i, (‖p N i‖^2 + ‖q N i‖^2)) ≤ B := by
  rintro ⟨B, bound⟩
  obtain ⟨N, large⟩ := exists_nat_gt (max (B / c) 1)
  have above : B / c < N := lt_of_le_of_lt (le_max_left _ _) large
  have one : (1:ℝ) < N := lt_of_le_of_lt (le_max_right _ _) large
  have hB : B < N * c := (div_lt_iff₀ hc).mp above
  have growth : (N:ℝ) ≤ (N:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr one.le) (Nat.cast_nonneg (α := ℝ) N)]
  have contradiction := (mul_le_mul_of_nonneg_left growth hc.le).trans
    ((cell_bound c (p N) (q N) (h N)).trans (bound N))
  linarith

#print axioms incompatible_with_finite_square
end NullShearClockBound
