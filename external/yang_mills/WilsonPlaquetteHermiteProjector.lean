import Mathlib.Tactic

/-! The exact low-order cancellations at both signs in the differential
readout of a fundamental Wilson plaquette. -/

namespace WilsonPlaquetteHermiteProjector

open Polynomial

variable {R : Type*} [CommRing R]

def upperBinomial (d : ℕ) (x y : R) : R :=
  ∑ j ∈ Finset.range (2 * d + 2),
    if d < j then x ^ j * y ^ (2 * d + 1 - j) * ((2 * d + 1).choose j : R) else 0

theorem upper_divisible (d : ℕ) (x y : R) : x ^ (d + 1) ∣ upperBinomial d x y := by
  apply Finset.dvd_sum
  intro j _
  split_ifs with h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow x h) _) _
  · exact dvd_zero _

theorem complement_divisible (d : ℕ) (x y : R) (hsum : x + y = 1) :
    y ^ (d + 1) ∣ 1 - upperBinomial d x y := by
  have htotal : (1 : R) = ∑ j ∈ Finset.range (2 * d + 2),
      x ^ j * y ^ (2 * d + 1 - j) * ((2 * d + 1).choose j : R) := by
    simpa [hsum] using add_pow x y (2 * d + 1)
  unfold upperBinomial
  rw [htotal, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  split_ifs with h
  · simp
  · rw [sub_zero]
    have hdeg : d + 1 ≤ 2 * d + 1 - j := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow y hdeg) _) _

/-- The projector and its complementary error vanish through order d at
the negative and positive shifts, respectively. -/
theorem both_shifted_jets (d k : ℕ) (hk : k ≤ d) :
    (upperBinomial d (X * C (1/2 : ℚ)) (1 - X * C (1/2 : ℚ))).coeff k = 0 ∧
    (1 - upperBinomial d (1 + X * C (1/2 : ℚ)) (X * C (-1/2 : ℚ))).coeff k = 0 := by
  have base (q : ℚ) : (X : ℚ[X]) ^ (d + 1) ∣ (X * C q) ^ (d + 1) := by
    rw [mul_pow]
    exact dvd_mul_right _ _
  constructor
  · exact (Polynomial.X_pow_dvd_iff.mp
      ((base (1/2)).trans (upper_divisible d _ _))) k (by omega)
  · have h : (1 + X * C (1/2 : ℚ)) + X * C (-1/2 : ℚ) = 1 := by
      have hneg : C (-1/2 : ℚ) = -C (1/2 : ℚ) := by rw [← map_neg]; norm_num
      rw [hneg]
      ring
    exact (Polynomial.X_pow_dvd_iff.mp
      ((base (-1/2)).trans (complement_divisible d _ _ h))) k (by omega)

end WilsonPlaquetteHermiteProjector
