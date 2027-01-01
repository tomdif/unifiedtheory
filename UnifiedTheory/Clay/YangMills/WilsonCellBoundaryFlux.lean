import Mathlib

/-! The constant-curvature part of the Maxwell minimization on a Wilson
cell. Each orientation and color reduces to one two-dimensional layer. -/

namespace UnifiedTheory.Clay.YangMills.WilsonCellBoundaryFlux

open scoped BigOperators

def curl (a b : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  a i j - a i (j + 1) + (b (i + 1) j - b i j)

private theorem sum_increments (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Opposite boundary tangents agree, so a constant face field pairs
to zero with this curl. Zero tangential Dirichlet data are a special case. -/
theorem sum_curl_of_tangential_match (n : ℕ) (a b : ℕ → ℕ → ℝ)
    (ha : ∀ i < n, a i n = a i 0) (hb : ∀ j < n, b n j = b 0 j) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, curl a b i j = 0 := by
  have hr (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ j ∈ Finset.range n, (a i j - a i (j + 1)) = 0 := by
    have h := sum_increments n (a i)
    rw [ha i (Finset.mem_range.mp hi), sub_self] at h
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith
  have hc (j : ℕ) (hj : j ∈ Finset.range n) :
      ∑ i ∈ Finset.range n, (b (i + 1) j - b i j) = 0 := by
    simpa [hb j (Finset.mem_range.mp hj)] using sum_increments n (fun i => b i j)
  simp only [curl, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero hr, zero_add, Finset.sum_comm]
  exact Finset.sum_eq_zero hc

/-- Changing any free links costs exactly their squared curl above
the energy of the constant curvature extension. -/
theorem cell_flux_energy (n : ℕ) (k : ℝ) (a b : ℕ → ℕ → ℝ)
    (ha : ∀ i < n, a i n = a i 0) (hb : ∀ j < n, b n j = b 0 j) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (k + curl a b i j)^2) =
      (n : ℝ)^2 * k^2 + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (curl a b i j)^2 := by
  have h (i j : ℕ) : (k + curl a b i j)^2 =
      k^2 + 2*k*curl a b i j + (curl a b i j)^2 := by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_curl_of_tangential_match n a b ha hb]
  simp [nsmul_eq_mul]
  ring

end UnifiedTheory.Clay.YangMills.WilsonCellBoundaryFlux
