import Mathlib

/-! Scalar consequences of the proposed energy and norm bounds for a
centered source and its real and imaginary parts. The physical estimates
enter as hypotheses. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WardAngleDefect

/-- The maximum is attained at `x = 2 * m / (3 * a)`. -/
theorem cubic_defect_bound {a m x : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    m * x ^ 2 - a * x ^ 3 ≤ 4 * m ^ 3 / (27 * a ^ 2) := by
  apply (le_div_iff₀ (show 0 < 27 * a ^ 2 by positivity)).2
  have h := mul_nonneg (sq_nonneg (3 * a * x - 2 * m))
    (show 0 ≤ 3 * a * x + m by positivity)
  nlinarith only [h]

/-- Here `n` is the source norm squared divided by `N`, and `h` is its
energy divided by `N`. The positive part allows either sign of the defect. -/
theorem normalized_shifted_defect {a m n h N G : ℝ}
    (hm : 0 < m) (hma : m < a) (hn : 0 ≤ n) (hN : 0 < N)
    (henergy : a * n * Real.sqrt n ≤ h) (hdiag : (a - m) * N ≤ G) :
    max 0 ((m * n - h) * N / G) ≤ 4 * m ^ 3 / (27 * a ^ 2 * (a - m)) := by
  have ha : 0 < a := hm.trans hma
  have hd : 0 < a - m := sub_pos.mpr hma
  have hG : 0 < G := (mul_pos hd hN).trans_le hdiag
  have hc := cubic_defect_bound ha hm.le (Real.sqrt_nonneg n)
  have hs := Real.sq_sqrt hn
  have hcube : Real.sqrt n ^ 3 = n * Real.sqrt n := by
    rw [pow_succ, hs]
  rw [hcube, hs] at hc
  have hnum : (m * n - h) * (27 * a ^ 2) ≤ 4 * m ^ 3 := by
    apply (le_div_iff₀ (show 0 < 27 * a ^ 2 by positivity)).1
    linarith only [hc, henergy]
  apply max_le (by positivity)
  apply (div_le_div_iff₀ hG (show 0 < 27 * a ^ 2 * (a - m) by positivity)).2
  calc
    (m * n - h) * N * (27 * a ^ 2 * (a - m))
        = ((m * n - h) * (27 * a ^ 2)) * ((a - m) * N) := by ring
    _ ≤ (4 * m ^ 3) * ((a - m) * N) :=
      mul_le_mul_of_nonneg_right hnum (mul_nonneg hd.le hN.le)
    _ ≤ (4 * m ^ 3) * G := mul_le_mul_of_nonneg_left hdiag (by positivity)

/-- For a unit source of mean energy `u`, `G` is the sum of the two
unshifted real energies. -/
theorem unit_energy_fraction {a u N G : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hN : (a / u) ^ 2 ≤ N) (hdiag : a * N ≤ G) :
    0 < u / G ∧ u / G ≤ (u / a) ^ 3 := by
  have hNpos : 0 < N := (pow_pos (div_pos ha hu) 2).trans_le hN
  have hG : 0 < G := (mul_pos ha hNpos).trans_le hdiag
  have hsq : a ^ 2 ≤ N * u ^ 2 := by
    apply (div_le_iff₀ (pow_pos hu 2)).1
    simpa only [div_pow] using hN
  refine ⟨div_pos hu hG, ?_⟩
  rw [div_pow]
  apply (div_le_div_iff₀ hG (pow_pos ha 3)).2
  calc
    u * a ^ 3 = (u * a) * a ^ 2 := by ring
    _ ≤ (u * a) * (N * u ^ 2) := mul_le_mul_of_nonneg_left hsq (mul_pos hu ha).le
    _ = u ^ 3 * (a * N) := by ring
    _ ≤ u ^ 3 * G := mul_le_mul_of_nonneg_left hdiag (pow_pos hu 3).le

/-- Positivity for every real rescaling of two components is equivalent
to the squared cross term being at most the product of their diagonals.
Zero diagonals are included. -/
theorem rescaling_nonneg_iff {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ s t : ℝ, 0 ≤ x * s ^ 2 + 2 * c * s * t + y * t ^ 2) ↔ c ^ 2 ≤ x * y := by
  constructor
  · intro h
    by_cases hxy : 0 < x + y
    · have hmul : 0 ≤ (x + y) * (x * y - c ^ 2) := by
        nlinarith only [h (-c) x, h y (-c)]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hxy)
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst x
      subst y
      nlinarith only [h (-c) 1]
  · intro h s t
    by_cases hxpos : 0 < x
    · have hmul : 0 ≤ x * (x * s ^ 2 + 2 * c * s * t + y * t ^ 2) := by
        nlinarith only [sq_nonneg (x * s + c * t),
          mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)]
      exact nonneg_of_mul_nonneg_right hmul hxpos
    · have hx0 : x = 0 := by linarith
      subst x
      have hc : c = 0 := by nlinarith [sq_nonneg c]
      subst c
      simp only [zero_mul, mul_zero, zero_add]
      exact mul_nonneg hy (sq_nonneg t)

end UnifiedTheory.Clay.YangMills.WardAngleDefect
