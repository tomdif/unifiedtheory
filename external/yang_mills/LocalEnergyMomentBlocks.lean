import Mathlib

/-! Finite spectral algebra for the mixed derivative test and the
loss of a moment margin under a positive time displacement. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.LocalEnergyMomentBlocks

open scoped BigOperators

/-- Cauchy--Schwarz for a possibly signed starting moment form reduces to
the two diagonal entries and one mixed entry. Zero diagonals are allowed. -/
theorem block_pos_iff (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ a b : ℝ, 0 ≤ u * a ^ 2 + 2 * w * a * b + v * b ^ 2) ↔
      w ^ 2 ≤ u * v := by
  constructor
  · intro h
    by_cases hz : u = 0
    · subst u
      have htest := h (-(v + 1) * w) (2 * w ^ 2)
      by_contra hpos
      have hw : 0 < w ^ 2 := by simpa using lt_of_not_ge hpos
      nlinarith [sq_pos_of_pos hw]
    · have htest := h (-w) u
      exact le_of_not_gt (fun hbad => by
        have hneg := mul_pos (lt_of_le_of_ne hu (Ne.symm hz)) (sub_pos.mpr hbad)
        nlinarith)
  · intro h a b
    by_cases hz : u = 0
    · subst u
      have hw : w = 0 := by nlinarith [sq_nonneg w]
      simpa [hw] using mul_nonneg hv (sq_nonneg b)
    · apply (mul_nonneg_iff_of_pos_left (lt_of_le_of_ne hu (Ne.symm hz))).mp
      nlinarith [sq_nonneg (u * a + w * b), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg b)]

variable {ι : Type*} [Fintype ι]

/-- Exact finite mixed derivative expansion at one source. The signed
weight may include E-m; no sign assumption on it is made here. -/
theorem mixed_expansion (weight e p q : ι → ℝ) (a b : ℝ) :
    (∑ i, weight i * (a * p i + b * e i * q i) ^ 2) =
      (∑ i, weight i * p i ^ 2) * a ^ 2 +
      2 * (∑ i, weight i * e i * p i * q i) * a * b +
      (∑ i, weight i * e i ^ 2 * q i ^ 2) * b ^ 2 := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Pointwise comparison needed for the degree-dependent lower bound at
small positive time. Its sum uses the third energy moment of the test. -/
theorem damped_square_margin (t e m : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e) :
    (e ^ 2 - m ^ 2) - t * e ^ 3 ≤ (e ^ 2 - m ^ 2) * Real.exp (-t * e) := by
  have h0 : -t * e ≤ 0 := by nlinarith [mul_nonneg ht he]
  have h1 := Real.add_one_le_exp (-t * e)
  have h2 : Real.exp (-t * e) ≤ 1 := Real.exp_le_one_iff.mpr h0
  nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h2)]

/-- Divide each diagonal by its positive norm before splitting the energy
interval. If both discarded negative diagonal masses are at most eta,
the mixed coefficient exceeds one by at most twice eta. -/
theorem signed_mixed_bound (u v wp wn eta : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ eta) (hv' : v ≤ eta)
    (hp : wp ^ 2 ≤ (1 + u) * (1 + v)) (hn : wn ^ 2 ≤ u * v) :
    |wp - wn| ≤ 1 + 2 * eta := by
  have he := hu.trans hu'
  have hpp : (1 + u) * (1 + v) ≤ (1 + eta) * (1 + eta) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hnn := mul_le_mul hu' hv' hv he
  have hp' : |wp| ≤ 1 + eta := by
    nlinarith [sq_abs wp, abs_nonneg wp]
  have hn' : |wn| ≤ eta := by
    nlinarith [sq_abs wn, abs_nonneg wn]
  linarith [abs_sub wp wn]

/-- Shifting all sampled energies scales both rows and columns of
the normalized one-clock moment Gram. -/
theorem shifted_heat_gram_det (n : ℕ) (q : ℝ) (mom : ℕ → ℝ) :
    (Matrix.of fun i j : Fin n => q ^ (i.val + j.val) * mom (i.val + j.val)).det =
      q ^ (n * (n - 1)) * (Matrix.of fun i j : Fin n => mom (i.val + j.val)).det := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => mom (i.val + j.val)
  let w : Fin n → ℝ := fun i => q ^ i.val
  have hM : (Matrix.of fun i j : Fin n => q ^ (i.val + j.val) * mom (i.val + j.val)) =
      Matrix.of fun i j => w i * (Matrix.of fun k l => w l * G k l) i j := by
    ext i j
    simp [w, G, pow_add, mul_assoc]
  rw [hM, Matrix.det_mul_column, Matrix.det_mul_row]
  have hw : (∏ i : Fin n, w i) = q ^ (∑ i ∈ Finset.range n, i) := by
    change (∏ i : Fin n, q ^ i.val) = _
    rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun k : ℕ => q ^ k) (Fin.sum_univ_eq_sum_range (fun k : ℕ => k) n)
  rw [hw, ← mul_assoc, ← pow_add, ← Nat.mul_two, Finset.sum_range_id_mul_two]

end UnifiedTheory.Clay.YangMills.LocalEnergyMomentBlocks
