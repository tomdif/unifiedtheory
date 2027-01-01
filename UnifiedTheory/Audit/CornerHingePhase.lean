import Mathlib

namespace CornerHingePhase

/-- Casimir contraction on the lowest-spin representation. -/
theorem face_charge {j γ : ℝ} (hj : 0 < j) :
    γ * (j * (j+1)) / Real.sqrt (j*(j+1)) = γ * Real.sqrt (j*(j+1)) := by
  have h : 0 < j * (j+1) := by positivity
  apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.2 h))).2
  rw [mul_assoc, ← sq, Real.sq_sqrt h.le]

theorem fixed_normal_strict {j : ℝ} (hj : 0 < j) :
    j < Real.sqrt (j*(j+1)) := by
  rw [Real.lt_sqrt hj.le]
  nlinarith

section Reflection
variable {A : Type*} [Ring A]

theorem reflection_involution (P : A) (hP : P * P = P) :
    (2*P-1)*(2*P-1) = 1 := by
  calc
    _ = 4*(P*P)-4*P+1 := by noncomm_ring
    _ = _ := by rw [hP]; noncomm_ring

theorem echo_compression (P B : A) (hP : P*P=P) :
    (B+(2*P-1)*B*(2*P-1))*P = 2*P*B*P := by
  have h : (2*P-1)*P = P := by
    calc
      _ = 2*(P*P)-P := by noncomm_ring
      _ = P := by rw [hP]; noncomm_ring
  rw [add_mul, mul_assoc ((2*P-1)*B), h]
  noncomm_ring

/-- Twice the quadratic coefficient of exp(x) exp(y) exp(x) equals
the square of the linear coefficient, even for noncommuting x and y. -/
theorem symmetric_step_second_order (x y : A) :
    x*x + y*y + x*x + 2*(x*y+x*x+y*x) = (2*x+y)*(2*x+y) := by
  noncomm_ring
end Reflection

/-- A common normalized interval perturbation changes a hinge coefficient
by the Schur-complement derivative without differentiating the minimizing legs. -/
theorem schur_first_variation {a b da db dc : ℝ} (ha : a ≠ 0) :
    dc - (2*b*db*a-b^2*da)/a^2 =
      dc + 2*(-b/a)*db + (-b/a)^2*da := by
  field_simp
  ring

#print axioms face_charge
#print axioms fixed_normal_strict
#print axioms reflection_involution
#print axioms echo_compression
#print axioms symmetric_step_second_order
#print axioms schur_first_variation

end CornerHingePhase
