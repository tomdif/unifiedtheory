import Mathlib.Tactic

/-! Variance of the aligned total-Casimir state, using its first-shell
principal-series matrix elements and the two orthogonal child excitations. -/
namespace KFAlignedFusionVariance

noncomputable def raisingSquared (j β : ℝ) : ℝ :=
  (((j+1)^2-j^2)*((j+1)^2+(β*(j+1))^2))/((j+1)^2*(4*(j+1)^2-1))

noncomputable def alignedVariance (j β : ℝ) : ℝ :=
  2 * ((2*j+1)/(2*j))^2 * raisingSquared j β *
    ((j+1)^2-j^2) * (j/(2*j+1))

theorem aligned_variance_formula (j β : ℝ) (hj : 0 < j) :
    alignedVariance j β = (2*j+1)^2*(1+β^2)/(2*j*(2*j+3)) := by
  unfold alignedVariance raisingSquared
  have h₁ : j+1 ≠ 0 := by linarith
  have h₃ : 2*j+1 ≠ 0 := by linarith
  have h₄ : 2*j+3 ≠ 0 := by linarith
  rw [show 4*(j+1)^2-1 = (2*j+1)*(2*j+3) by ring]
  field_simp [ne_of_gt hj, h₁, h₃, h₄]
  ring

theorem aligned_variance_pos (j β : ℝ) (hj : 0 < j) :
    0 < alignedVariance j β := by
  rw [aligned_variance_formula j β hj]
  positivity

theorem half_spin_variance (β : ℝ) : alignedVariance (1/2) β = 1+β^2 := by
  rw [aligned_variance_formula (1/2) β (by norm_num)]
  ring

/- In units of the variance of the summed longitudinal boost, p is the
fraction of its centered vector in the total-spin-J subspace. -/
theorem collective_first_shell (J j : ℝ) (hJ : 0 < J) (hj : 0 < j) (h : j ≤ J) :
    let p := (J-j)/(J+1)
    (0 ≤ p ∧ p ≤ 1) ∧
    p / J^2 + (1-p) = (j+1)/J - j/J^2 ∧
    ((J+1)/J)^2 * p / (J+1)^2 = p / J^2 := by
  dsimp
  have h₁ : J+1 ≠ 0 := by linarith
  constructor
  · constructor
    · exact div_nonneg (sub_nonneg.mpr h) (by positivity)
    · exact (div_le_one (by positivity)).mpr (by linarith)
  · constructor
    · field_simp [ne_of_gt hJ, h₁]
      ring
    · field_simp [ne_of_gt hJ, h₁]

end KFAlignedFusionVariance

#print axioms KFAlignedFusionVariance.aligned_variance_formula
#print axioms KFAlignedFusionVariance.half_spin_variance
#print axioms KFAlignedFusionVariance.collective_first_shell
