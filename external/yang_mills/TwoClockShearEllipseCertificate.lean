import Mathlib

/-! Algebra and error propagation for the two-clock shear frequency test.
The mass estimate below assumes that the left edge of the indicated ellipse
is bounded by the squared physical scale. -/

namespace YangMillsMassGap.TwoClockShearEllipseCertificate

open scoped BigOperators

/-- Cartesian coordinates of the inverse image of a disk under squaring. -/
theorem square_disk_identity (u v c : ℝ) :
    (u ^ 2 - v ^ 2 - c) ^ 2 + (2 * u * v) ^ 2 =
      (u ^ 2 + v ^ 2 - c) ^ 2 + 4 * c * v ^ 2 := by
  ring

/-- For any root of the complex argument, the disk controls the imaginary
part. The statement is independent of the choice of square-root branch. -/
theorem squared_imaginary_bound {w : ℂ} {c r : ℝ} (hc : 0 < c)
    (hdisk : Complex.normSq (w ^ 2 - (c : ℂ)) ≤ r ^ 2) :
    w.im ^ 2 ≤ r ^ 2 / (4 * c) := by
  have h := square_disk_identity w.re w.im c
  have hid : Complex.normSq (w ^ 2 - (c : ℂ)) =
      (w.re ^ 2 - w.im ^ 2 - c) ^ 2 + (2 * w.re * w.im) ^ 2 := by
    simp only [Complex.normSq_apply, pow_two, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.mul_re, Complex.mul_im]
    ring
  rw [hid] at hdisk
  apply (le_div_iff₀ (by positivity : 0 < 4 * c)).2
  nlinarith only [hdisk, h, sq_nonneg (w.re ^ 2 + w.im ^ 2 - c)]

/-- Each square root used at the two clocks obeys this common estimate
when the radius is bounded by its mass-dependent disk center. -/
theorem uniform_root_sector {w : ℂ} {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdisk : Complex.normSq (w ^ 2 - (b : ℂ)) ≤ a ^ 2) :
    4 * b * w.im ^ 2 ≤ a ^ 2 ∧ 4 * w.im ^ 2 ≤ a := by
  have hf := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)).1
    (squared_imaginary_bound hb hdisk)
  constructor
  · nlinarith only [hf]
  · apply le_of_mul_le_mul_right (a := b) _ hb
    nlinarith only [hf, mul_le_mul_of_nonneg_left hab ha]

/-- The phase contribution of the exponential at the first clock is at most
one half of the square root of the common radius. -/
theorem uniform_imaginary_part {w : ℂ} {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hab : a ≤ b) (hdisk : Complex.normSq (w ^ 2 - (b : ℂ)) ≤ a ^ 2) :
    |w.im| ≤ Real.sqrt a / 2 := by
  have hsq : (2 * |w.im|) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt ha]
    norm_num
    exact (uniform_root_sector hb ha hab hdisk).2
  have h := (sq_le_sq₀ (by positivity : 0 ≤ 2 * |w.im|) (Real.sqrt_nonneg a)).1 hsq
  linarith

/-- Momentum squared on the actual cosine grid is always in the real
interval where the entries of the calibrated ratio are compared. -/
noncomputable def momentumSquared (θ : ℝ) : ℝ := (5 + 3 * Real.cos θ) / 2

theorem momentumSquared_mem (θ : ℝ) : momentumSquared θ ∈ Set.Icc (1 : ℝ) 4 := by
  constructor
  · dsimp [momentumSquared]
    linarith [Real.neg_one_le_cos θ]
  · dsimp [momentumSquared]
    linarith [Real.cos_le_one θ]

/-- Equal-weight signed sum at the 2n grid points, including both endpoints
of the squared-momentum interval. -/
noncomputable def gridAverage (n : ℕ) (F : ℝ → ℝ) : ℝ :=
  (∑ j : Fin (2 * n), (-1 : ℝ) ^ j.val *
    F (momentumSquared (Real.pi * (j.val : ℝ) / (n : ℝ)))) / (2 * (n : ℝ))

/-- The actual normalized signed statistic accumulates at most the
uniform absolute data error on [1,4], independent of the grid order. -/
theorem signed_grid_error {n : ℕ} (hn : 0 < n) {F G : ℝ → ℝ} {ε : ℝ}
    (h : ∀ y ∈ Set.Icc (1 : ℝ) 4, |F y - G y| ≤ ε) :
    |gridAverage n F - gridAverage n G| ≤ ε := by
  let point (j : Fin (2 * n)) := momentumSquared (Real.pi * (j.val : ℝ) / (n : ℝ))
  have hpoint (j : Fin (2 * n)) : point j ∈ Set.Icc (1 : ℝ) 4 := momentumSquared_mem _
  have hsum : |∑ j : Fin (2 * n), (-1 : ℝ) ^ j.val * (F (point j) - G (point j))| ≤
      (2 * (n : ℝ)) * ε := by
    calc
      _ ≤ ∑ j : Fin (2 * n), |(-1 : ℝ) ^ j.val * (F (point j) - G (point j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (2 * n), ε := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
          h (point j) (hpoint j)
      _ = (2 * (n : ℝ)) * ε := by simp [nsmul_eq_mul]
  change |(∑ j : Fin (2 * n), (-1 : ℝ) ^ j.val * F (point j)) / (2 * (n : ℝ)) -
    (∑ j : Fin (2 * n), (-1 : ℝ) ^ j.val * G (point j)) / (2 * (n : ℝ))| ≤ ε
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).2
  linarith only [hsum]

/-- Negative of the leftmost real point of the squared-momentum ellipse
with foci at 1 and 4 and Bernstein parameter ρ. -/
noncomputable def leftEdgeDepth (ρ : ℝ) : ℝ := 3 / 4 * (ρ + ρ⁻¹) - 5 / 2

theorem leftEdgeDepth_four : leftEdgeDepth 4 = 11 / 16 := by
  norm_num [leftEdgeDepth]

/-- A certified ellipse radius at least four, together with a squared
mass bound covering its left edge, forces the numeric lower bound. -/
theorem radius_four_mass_squared {ρ massSquared : ℝ} (hρ : 4 ≤ ρ)
    (hcover : leftEdgeDepth ρ ≤ massSquared) : 11 / 16 ≤ massSquared := by
  have hpos : 0 < ρ := by linarith
  have hquad : 0 ≤ (4 * ρ - 1) * (ρ - 4) :=
    mul_nonneg (by linarith) (by linarith)
  have hedge : 17 / 4 ≤ ρ + ρ⁻¹ := by
    rw [← mul_le_mul_iff_of_pos_right hpos]
    rw [add_mul, inv_mul_cancel₀ hpos.ne']
    nlinarith
  unfold leftEdgeDepth at hcover
  linarith

/-- In physical units the edge comparison for radius four gives the stated
spin-two mass bound at the clock t. -/
theorem physical_mass_from_radius_four {ρ t M : ℝ} (hρ : 4 ≤ ρ) (ht : 0 < t)
    (hM : 0 ≤ M) (hcover : leftEdgeDepth ρ ≤ (t * M) ^ 2) :
    Real.sqrt 11 / (4 * t) ≤ M := by
  have hedge := radius_four_mass_squared hρ hcover
  have hsq : (Real.sqrt 11) ^ 2 ≤ (M * (4 * t)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
    nlinarith only [hedge]
  apply (div_le_iff₀ (by positivity : 0 < 4 * t)).2
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq

end YangMillsMassGap.TwoClockShearEllipseCertificate

#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.square_disk_identity
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.squared_imaginary_bound
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.uniform_root_sector
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.uniform_imaginary_part
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.momentumSquared_mem
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.signed_grid_error
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.leftEdgeDepth_four
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.radius_four_mass_squared
#print axioms YangMillsMassGap.TwoClockShearEllipseCertificate.physical_mass_from_radius_four
