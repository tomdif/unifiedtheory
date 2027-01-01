import Mathlib.Tactic

namespace NativeTensorBoostResponse

/-- Native normal-row gains identifiable by static and boosted conserved
matter transitions. The sign of the vector target is a row convention. -/
theorem normalRowGainRigidity (a b c d : ℝ)
    (pressure : a = 1) (momentum : b^2 = 1)
    (rest : -(a^2 / 2) + 2*c*a = 1/2)
    (boost : a*d - d^2/2 - b^2 = -(1/2)) :
    a = 1 ∧ (b = 1 ∨ b = -1) ∧ c = 1/2 ∧ d = 1 := by
  subst a
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have pair : (b-1)*(b+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp pair with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · linarith
  · have square : (d-1)*(d-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp square with h | h <;> linarith

/-- A real positive-energy scalar transition in the static Breit frame
has temporal stress a and the two transverse pressures b. -/
theorem conservedBreitInvariant (a b sh ch : ℝ) (boost : ch^2 - sh^2 = 1) :
    (a*ch^2+b*sh^2)^2 + (a*sh^2+b*ch^2)^2 + b^2
      -2*((a+b)*sh*ch)^2 - (-a+2*b)^2/2 = a^2/2 + 2*a*b := by
  calc
    _ = (a^2+b^2)*(ch^2-sh^2)^2 + b^2 - (-a+2*b)^2/2 := by ring
    _ = _ := by rw [boost]; ring

/-- The boosted difference between the transverse pressures is the
observable numerator of the otherwise missing spatial wave exchange. -/
theorem transversePressureDifference (a b sh ch : ℝ) (boost : ch^2 - sh^2 = 1) :
    (a*sh^2+b*ch^2-b)^2/2 = (a+b)^2*sh^4/2 := by
  rw [show ch^2 = 1 + sh^2 by linarith]
  ring

end NativeTensorBoostResponse
