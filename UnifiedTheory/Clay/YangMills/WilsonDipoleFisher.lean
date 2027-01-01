import Mathlib.Tactic

/-! The real score inequality and dipole Green form used in the one-tick
Wilson static-pair estimate. The first result allows arbitrary dependent
scores. Spatial and color directions may be included in the same index. -/

namespace UnifiedTheory.Clay.YangMills.WilsonDipoleFisher

open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Bessel bound for finite scores with an upper Gram bound. Apply
coordinatewise to a centered vector observation after whitening the scores. -/
theorem score_bessel (w y : Ω → ℝ) (s : Ω → ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 < L)
    (hGram : ∀ v : ι → ℝ, ∑ x, w x * (∑ i, v i * s x i) ^ 2 ≤ L * ∑ i, v i ^ 2) :
    ∑ i, (∑ x, w x * y x * s x i) ^ 2 ≤ L * ∑ x, w x * y x ^ 2 := by
  classical
  let v (i : ι) := ∑ x, w x * y x * s x i
  let u (x : Ω) := ∑ i, v i * s x i
  have crossTerm : ∑ x, w x * y x * u x = ∑ i, v i ^ 2 := by
    simp only [u, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ x, v i * (w x * y x * s x i) := by
        apply sum_congr rfl
        intro x _
        ring
      _ = v i ^ 2 := by rw [← Finset.mul_sum, sq]
  have positive : 0 ≤ ∑ x, w x * (L * y x - u x) ^ 2 :=
    sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
  have expandSquare :
      ∑ x, w x * (L * y x - u x) ^ 2 =
        L^2 * (∑ x, w x * y x ^ 2) - 2 * L * (∑ i, v i ^ 2) +
          ∑ x, w x * u x ^ 2 := by
    rw [← crossTerm]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [expandSquare] at positive
  have gram : ∑ x, w x * u x ^ 2 ≤ L * ∑ i, v i ^ 2 := hGram v
  change ∑ i, v i ^ 2 ≤ _
  apply (mul_le_mul_iff_right₀ hL).mp
  nlinarith only [positive, gram]

/-- Equal charge Casimirs and a nonnegative off-diagonal Green entry
give the dipole resistance lower bound for arbitrary coupled vectors. -/
theorem dipole_green_lower (u v : ι → ℝ) {a b g c : ℝ} (hg : 0 ≤ g)
    (hu : ∑ i, u i ^ 2 = c) (hv : ∑ i, v i ^ 2 = c) :
    c * (a + b - 2 * g) ≤
      a * (∑ i, u i ^ 2) + b * (∑ i, v i ^ 2) + 2 * g * (∑ i, u i * v i) := by
  have h : 0 ≤ ∑ i, (u i + v i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hu, hv] at h
  rw [hu, hv]
  nlinarith only [mul_nonneg hg h]

end UnifiedTheory.Clay.YangMills.WilsonDipoleFisher
