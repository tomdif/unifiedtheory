import Mathlib

/-! Finite spectral inequalities for a coupling insertion in a thermal trace. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonAntipodalAction

/-- The score tested by the purity has variance equal to the third
thermal moment minus the squared purity. -/
theorem purity_score_variance {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (R : ℝ) (ht : ∑ i, p i = 1) (hR : ∑ i, (p i) ^ 2 = R) :
    ∑ i, p i * (p i - R) ^ 2 = (∑ i, (p i) ^ 3) - R ^ 2 := by
  have h (i : ι) : p i * (p i - R) ^ 2 =
      (p i) ^ 3 - (p i) ^ 2 * (2 * R) + p i * R ^ 2 := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ht, hR]
  ring

/-- A common normalization of all eigenvalues cancels from the
coupling derivative of purity. -/
theorem centered_score {ι : Type*} [Fintype ι] (p d : ι → ℝ)
    (R : ℝ) (ht : ∑ i, p i = 1) (hR : ∑ i, (p i) ^ 2 = R) (c : ℝ) :
    ∑ i, p i * (p i - R) * (d i - c) =
      (∑ i, (p i) ^ 2 * d i) - (∑ i, p i * d i) * R := by
  have h (i : ι) : p i * (p i - R) * (d i - c) =
      (p i) ^ 2 * d i - p i * d i * R - (p i) ^ 2 * c + p i * (R * c) := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ht, hR]
  ring

/-- A squared bound on the purity derivative in terms of a centered
coupling insertion. The upper bound M on each probability can be
taken to be the square root of the purity. -/
theorem purity_response_bound {ι : Type*} [Fintype ι] (p d : ι → ℝ)
    (R M : ℝ) (hp : ∀ i, 0 ≤ p i) (hM : ∀ i, p i ≤ M)
    (ht : ∑ i, p i = 1) (hR : ∑ i, (p i) ^ 2 = R) :
    (∑ i, p i * (p i - R) * d i) ^ 2 ≤
      (M * R - R ^ 2) * ∑ i, p i * (d i) ^ 2 := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := Finset.univ)
    (r := fun i => p i * (p i - R) * d i)
    (f := fun i => p i * (p i - R) ^ 2)
    (g := fun i => p i * (d i) ^ 2)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => by ring)
  have hm : (∑ i, (p i) ^ 3) ≤ M * R := by
    rw [← hR, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa [pow_succ, mul_comm] using
        (mul_le_mul_of_nonneg_right (hM i) (sq_nonneg (p i)))
  rw [purity_score_variance p R ht hR] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hm _)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))))

/-- Positive off-diagonal weights in the two-insertion trace allow
one to retain its entire diagonal without a dimension factor. -/
theorem diagonal_le_midpoint {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∑ i, w i i) ≤ ∑ i, ∑ j, w i j :=
  Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (fun j _ => hw i j) (Finset.mem_univ i)

/-- Any linear polynomial equal to one at zero majorizes the
zero-frequency mass after squaring. The moments are time-separated
Wilson insertions when the frequency variable is cosh(k ω) - 1. -/
theorem atom_polynomial_bound {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (c : ℝ) :
    (∑ i, if x i = 0 then w i else 0) ≤
      (∑ i, w i) - 2 * c * (∑ i, w i * x i) + c ^ 2 * ∑ i, w i * (x i) ^ 2 := by
  classical
  have h (i : ι) : (if x i = 0 then w i else 0) ≤ w i * (1 - c * x i) ^ 2 := by
    by_cases hx : x i = 0
    · simp [hx]
    · simpa [hx] using mul_nonneg (hw i) (sq_nonneg (1 - c * x i))
  have he (i : ι) : w i * (1 - c * x i) ^ 2 =
      w i - 2 * c * (w i * x i) + c ^ 2 * (w i * (x i) ^ 2) := by ring
  simpa only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The best linear polynomial subtracts the squared first moment
divided by the second moment. -/
theorem optimized_atom_bound (a m₀ m₁ m₂ : ℝ) (h₂ : 0 < m₂)
    (h : ∀ c : ℝ, a ≤ m₀ - 2 * c * m₁ + c ^ 2 * m₂) :
    a ≤ m₀ - m₁ ^ 2 / m₂ := by
  have hh := h (m₁ / m₂)
  convert hh using 1
  field_simp
  ring

/-- The four frequency coefficients give a nonnegative time weight.
Here x is the cosine at the first frequency. -/
theorem cubic_cosine_weight (x : ℝ) :
    10 - 15 * x + 6 * (2 * x ^ 2 - 1) - (4 * x ^ 3 - 3 * x) =
      4 * (1 - x) ^ 3 := by ring

/-- A time weight that vanishes at contact compares the midpoint
correlation to the weighted susceptibility without an equal-time bound. -/
theorem susceptibility_midpoint_floor {ι : Type*} [Fintype ι]
    (contact : ι) (w C : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : w contact = 0)
    (hmin : ∀ i, i ≠ contact → c ≤ C i) :
    (∑ i, w i) * c ≤ ∑ i, w i * C i := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = contact
  · simp [hi, hc]
  · exact mul_le_mul_of_nonneg_left (hmin i hi) (hw i)

/-- Once the thermal score is centered, the excited diagonal controls
even the variance contribution of the missing vacuum. -/
theorem variance_after_vacuum_removal {ι : Type*} [Fintype ι]
    (p y : ℝ) (q d : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (ht : p + ∑ i, q i = 1) (hc : p * y + ∑ i, q i * d i = 0) :
    p * (p * y ^ 2 + ∑ i, q i * (d i) ^ 2) ≤ ∑ i, q i * (d i) ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := Finset.univ)
    (r := fun i => q i * d i) (f := q) (g := fun i => q i * (d i) ^ 2)
    (fun i _ => hq i) (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
    (fun i _ => by ring)
  have hs : ∑ i, q i = 1 - p := by linarith only [ht]
  have hd : ∑ i, q i * d i = -(p * y) := by linarith only [hc]
  rw [hs, hd] at hcs
  nlinarith only [hcs]

end UnifiedTheory.Clay.YangMills.WilsonAntipodalAction
