import Mathlib

/-! Algebraic parts of the vacuum shear calculation in
WhichGlueballTheCompactWilsonShearMeasuresAtFiniteSpacing.txt. -/

namespace WilsonShearDiagonalBandSign

/-- Pairing the centered clover weights with a leading eigenvector. -/
theorem clover_overlap (s x y z : ℝ) (hx : s+x ≠ 0)
    (hy : s+y ≠ 0) (hz : s+z ≠ 0) :
    (y-z)/(s+x)+(z-x)/(s+y)+(x-y)/(s+z) =
      -((x-y)*(y-z)*(z-x))/((s+x)*(s+y)*(s+z)) := by
  field_simp [hx, hy, hz]
  ring

/-- The squared Vandermonde integral after a common Gaussian shift,
written as its three-by-three determinant of even moments.
Here x is the square of the shift. -/
def gaussianMomentDet (x : ℝ) : ℝ :=
  let m₂ := 1+x
  let m₄ := 3+6*x+x^2
  let m₆ := 15+45*x+15*x^2+x^3
  let m₈ := 105+420*x+210*x^2+28*x^3+x^4
  6*(m₄*m₈-m₆^2-m₂*(m₂*m₈-m₄*m₆)+m₄*(m₂*m₆-m₄^2))

theorem gaussianMomentDet_eq (x : ℝ) :
    gaussianMomentDet x = 288*(1+6*x+8*x^2+(8/3)*x^3) := by
  unfold gaussianMomentDet
  ring

theorem diagonal_strong_multiplier :
    gaussianMomentDet (-(1/2)) / gaussianMomentDet 0 = -(1/3) := by
  simp only [gaussianMomentDet_eq]
  norm_num

theorem diagonal_larger_radius_multiplier :
    gaussianMomentDet (-1) / gaussianMomentDet 0 = 1/3 := by
  simp only [gaussianMomentDet_eq]
  norm_num

/-- First positive squared radius of the continuum Maxwell sign change. -/
theorem weak_diagonal_first_root :
    let r : ℝ := (33-6*Real.sqrt 21)/37
    0 < r ∧ 9-66*r+37*r^2=0 ∧
      ∀ x : ℝ, 0 ≤ x → x < r → 0 < 9-66*x+37*x^2 := by
  dsimp
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  have hpos := Real.sqrt_nonneg (21:ℝ)
  have hlt : Real.sqrt (21:ℝ) < 5 := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_⟩
  intro x _ hx
  have h₁ : 0 < 33-6*Real.sqrt 21-37*x := by linarith
  have h₂ : 0 < 33+6*Real.sqrt 21-37*x := by linarith
  nlinarith [mul_pos h₁ h₂]

#print axioms clover_overlap
#print axioms gaussianMomentDet_eq
#print axioms diagonal_strong_multiplier
#print axioms diagonal_larger_radius_multiplier
#print axioms weak_diagonal_first_root

end WilsonShearDiagonalBandSign
