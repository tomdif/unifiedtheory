import Mathlib

/-! Central value of a discrete harmonic mode in a time slab.
The two roots are reciprocal. The zero spatial frequency is included. -/

namespace WilsonSlabWallMultiplier

theorem symmetric_pair (q r : ℝ) (hqr : q * r = 1) (u : ℤ → ℝ)
    (hu : ∀ i, u (i + 1) + u (i - 1) = (q + r) * u i)
    (m : ℤ) (k : ℕ) :
    u (m + k) + u (m - k) = (q ^ k + r ^ k) * u m := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp
    ring
  | one => simpa using hu m
  | more k ih ih' =>
    have hp : u (m + ((k + 2 : ℕ) : ℤ)) + u (m + k) =
        (q + r) * u (m + ((k + 1 : ℕ) : ℤ)) := by
      convert hu (m + ((k + 1 : ℕ) : ℤ)) using 1
      congr 2 <;> omega
    have hm : u (m - k) + u (m - ((k + 2 : ℕ) : ℤ)) =
        (q + r) * u (m - ((k + 1 : ℕ) : ℤ)) := by
      convert hu (m - ((k + 1 : ℕ) : ℤ)) using 1
      congr 2 <;> omega
    have hc : q ^ (k+2) + r ^ (k+2) =
        (q+r) * (q^(k+1) + r^(k+1)) - (q^k + r^k) := by
      simp only [pow_succ]
      linear_combination -(q^k+r^k) * hqr
    rw [hc]
    linear_combination hp + hm + (q+r)*ih' - ih

/-- The multiplier of each wall is the reciprocal of the sum of the
two characteristic roots raised to the wall distance. -/
theorem midpoint (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hqr : q * r = 1)
    (u : ℤ → ℝ) (hu : ∀ i, u (i+1) + u (i-1) = (q+r) * u i) (l : ℕ) :
    u l = (u (2 * (l : ℤ)) + u 0) / (q^l + r^l) := by
  have hs := symmetric_pair q r hqr u hu (l : ℤ) l
  rw [sub_self, ← two_mul] at hs
  apply (eq_div_iff (by positivity : q^l+r^l ≠ 0)).2
  simpa [mul_comm] using hs.symm

#print axioms midpoint

end WilsonSlabWallMultiplier
