import Mathlib

/-! Algebraic certificates for two Gaussian curvature comparison laws and
the universal one-clock spatial stress predictor. The spectral laws and
Fourier limit arguments are given in the accompanying research notes. The last result certifies the finite-order
recurrence for the two-clock shear bound after normalization by K_s(0) R^n. -/

namespace WilsonCurvatureMassResolution

/-- Potential covariance of the mixture with a massless component. -/
noncomputable def evenCov (y u : ℝ) : ℝ := (1 / y + 3 / (y + 2*u)) / 4

/-- Potential covariance of the mixture with positive lowest mass squared u. -/
noncomputable def oddCov (y u : ℝ) : ℝ := (3 / (y + u) + 1 / (y + 3*u)) / 4

theorem resolventDifference (y u : ℝ) (hy : 0 < y) (hu : 0 < u) :
    evenCov y u - oddCov y u =
      3*u^3 / (2*y*(y+u)*(y+2*u)*(y+3*u)) := by
  have h1 : 0 < y+u := by positivity
  have h2 : 0 < y+2*u := by positivity
  have h3 : 0 < y+3*u := by positivity
  unfold evenCov oddCov
  field_simp [ne_of_gt hy, ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
  ring

theorem curvatureCovarianceDifference (y u w : ℝ) (hy : 0 < y)
    (hu : 0 < u) (hw : 0 ≤ w) (hwy : w ≤ y) :
    0 ≤ w * (evenCov y u - oddCov y u) ∧
    w * (evenCov y u - oddCov y u) ≤
      3*u^3 / (2*(y+u)*(y+2*u)*(y+3*u)) := by
  rw [resolventDifference y u hy hu]
  constructor
  · positivity
  · calc
      w * (3*u^3 / (2*y*(y+u)*(y+2*u)*(y+3*u))) ≤
          y * (3*u^3 / (2*y*(y+u)*(y+2*u)*(y+3*u))) :=
        mul_le_mul_of_nonneg_right hwy (by positivity)
      _ = _ := by
        have h1 : 0 < y+u := by positivity
        have h2 : 0 < y+2*u := by positivity
        have h3 : 0 < y+3*u := by positivity
        field_simp [ne_of_gt hy, ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]

/-- Polynomial part of the limiting stress-trace momentum kernel. -/
noncomputable def shellPoly (v k : ℝ) : ℝ := 8*k^2/v^3 + 24*k/v^4 + 24/v^5

theorem oneClockFractionBounds (k : ℝ) (hk : 0 ≤ k) :
    (243 : ℝ)/1024 ≤ (shellPoly 2 k)^2 / (shellPoly 1 k * shellPoly 3 k) ∧
    (shellPoly 2 k)^2 / (shellPoly 1 k * shellPoly 3 k) ≤ 27/64 := by
  have hp : 0 < shellPoly 1 k * shellPoly 3 k := by
    unfold shellPoly
    positivity
  constructor
  · apply (le_div_iff₀ hp).2
    have h : 0 ≤ 64*k^2*(7*k^2+12*k+3) := by positivity
    unfold shellPoly
    nlinarith
  · apply (div_le_iff₀ hp).2
    have h : 0 ≤ (4:ℝ)/3*(48*k^3+124*k^2+84*k+21) := by positivity
    unfold shellPoly
    nlinarith

/-- If the normalized recurrence spends at most b on all earlier
coefficients together, each moment remains bounded through the measured order. -/
theorem finiteShearMomentBound (N : ℕ) (v w : ℕ → ℝ) (b a : ℝ)
    (hb : 0 < b) (ha : 0 ≤ a) (hw : ∀ j, 0 ≤ w j) (hzero : v 0 ≤ 1)
    (budget : ∀ k < N, a + ∑ j ∈ Finset.range (k+1), w j ≤ b)
    (step : ∀ k < N, b * v (k+1) ≤
      a * v k + ∑ j ∈ Finset.range (k+1), w j * v (k-j)) :
    ∀ n ≤ N, v n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact hzero
    | succ k =>
      have earlier (j : ℕ) (hj : j ≤ k) : v j ≤ 1 :=
        ih j (by omega) (by omega)
      have hs : (∑ j ∈ Finset.range (k+1), w j * v (k-j)) ≤
          ∑ j ∈ Finset.range (k+1), w j := by
        apply Finset.sum_le_sum
        intro j _
        simpa using mul_le_mul_of_nonneg_left (earlier (k-j) (by omega)) (hw j)
      have hp : b * v (k+1) ≤ b := calc
        b * v (k+1) ≤ _ := step k (by omega)
        _ ≤ a + ∑ j ∈ Finset.range (k+1), w j := by
          exact add_le_add (by simpa using
            mul_le_mul_of_nonneg_left (earlier k (by omega)) ha) hs
        _ ≤ b := budget k (by omega)
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_left hbad hb
      linarith

#print axioms finiteShearMomentBound
#print axioms curvatureCovarianceDifference
#print axioms oneClockFractionBounds

end WilsonCurvatureMassResolution
