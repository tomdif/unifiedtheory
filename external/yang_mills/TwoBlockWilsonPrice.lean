import Mathlib

/-! Scalar steps in transporting quadratic block minima to the
finite-amplitude Wilson action with the original fringes fixed. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.TwoBlockWilsonPrice

/-- Each true minimum is bounded by the price of its exponentiated
quadratic competitor.  The lower action comparison is needed only
at the input. -/
theorem nonlinear_regret (s q fA fB qA qB c rho : ℝ)
    (hc : 0 < c) (hr : 0 ≤ 1 + rho) (hs : c * q ≤ s)
    (ha : fA ≤ qA) (hb : fB ≤ qB) (hq : qA + qB ≤ (1 + rho) * q) :
    (2 - (1 + rho) / c) * s ≤ 2 * s - fA - fB := by
  have hrec := (le_div_iff₀ hc).mpr (mul_comm q c ▸ hs)
  have h := mul_le_mul_of_nonneg_left hrec hr
  have h' : fA + fB ≤ ((1 + rho) / c) * s := by
    calc
      fA + fB ≤ qA + qB := add_le_add ha hb
      _ ≤ (1 + rho) * q := hq
      _ ≤ (1 + rho) * (s / c) := h
      _ = _ := by ring
  linarith

/-- Combining the two chord errors costs their Euclidean length.
The entries stand for the square roots of the respective prices. -/
theorem two_fringe_chords (a b x y : ℝ) :
    (a + x) ^ 2 + (b + y) ^ 2 ≤
      (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
  have ha := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have hx := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hcross : a*x + b*y ≤ Real.sqrt (a^2+b^2) * Real.sqrt (x^2+y^2) := by
    apply le_of_not_gt
    intro h
    have hp := mul_nonneg (Real.sqrt_nonneg (a^2+b^2)) (Real.sqrt_nonneg (x^2+y^2))
    have hsq := mul_self_lt_mul_self hp h
    have heq : (Real.sqrt (a^2+b^2) * Real.sqrt (x^2+y^2)) ^ 2 =
        (a^2+b^2) * (x^2+y^2) := by rw [mul_pow, ha, hx]
    nlinarith [sq_nonneg (a*y-b*x)]
  nlinarith

/-- For unit quaternions the left side is the Wilson price of the
holonomy commutator. The right side is twice the squared cross product
of the two imaginary parts. -/
theorem holonomy_commutator_price (p q : Quaternion ℝ) :
    Quaternion.normSq p * Quaternion.normSq q - (p * q * star p * star q).re =
      2 * ((p.imJ * q.imK - p.imK * q.imJ)^2 +
           (p.imK * q.imI - p.imI * q.imK)^2 +
           (p.imI * q.imJ - p.imJ * q.imI)^2) := by
  simp only [Quaternion.normSq_def', Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

end UnifiedTheory.Clay.YangMills.TwoBlockWilsonPrice
