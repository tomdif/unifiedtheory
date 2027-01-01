import Mathlib.Tactic

/-! The spin chiral witness and the coefficient selection in the affine metric ansatz. -/
namespace KFTensorAffineSelection

/-- Tables of k_i · e_j and e_i · e_j for the rational chiral three-wave data. -/
def ke : Matrix (Fin 3) (Fin 3) ℤ := !![0,-1,1; 1,0,-1; -1,1,0]
def ee : Matrix (Fin 3) (Fin 3) ℤ := !![0,-2,1; -2,0,1; 1,1,0]

def symThree (f : Fin 3 → Fin 3 → Fin 3 → ℤ) : ℤ :=
  f 0 1 2 + f 0 2 1 + f 1 2 0 + f 1 0 2 + f 2 0 1 + f 2 1 0

theorem firstContraction :
    symThree (fun a b c => ke b a * ke c a * ee b c ^ 2) = -12 := by decide

theorem secondContraction :
    symThree (fun a b c =>
      ke b a * ee a c * ke c b * ee b c +
      ke b c * ke c a * ee a b * ee b c +
      ke b c * ke c b * ee b a * ee c a) = -6 := by decide

theorem selectedAction {a b c d e : ℝ}
    (shift : 2*a + b + d = 0) (lapse : a+b+c+d+e=0)
    (mix : 2*c+e=0) (chiral : -12*a-6*b=0) :
    b = -2*a ∧ c = -a ∧ d = 0 ∧ e = 2*a := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The competing contraction on the flat coordinate orbit in an orthonormal frame. -/
theorem flatShearJet (d r s v : ℝ) :
    (4*d^2+r^2+2*s^2+v^2) - ((2*d)^2+(r+v)^2) = 2*(s^2-r*v) := by ring

/-- One boosted temporal curvature plane selects the scalar contraction. -/
theorem boostedSection {a b : ℝ} (h : 9*a = 25*a+16*b) : b = -a := by
  linarith

/-- Two bent slices of flat spacetime select the quadratic Gauss constraint. -/
theorem bentClocks {a b c : ℝ} (one : b+c=0) (two : -2*a+4*b+2*c=0) :
    b=a ∧ c=-a := by
  constructor <;> linarith

/-- Remaining Einstein components after the six unboosted spatial tests.
The two axial tests use opposite (5/3, ±4/3) frames. -/
theorem threeClockStrains {energy flux₁ flux₂ flux₃ : ℝ}
    (plus : 16*energy+40*flux₁=0) (minus : 16*energy-40*flux₁=0)
    (mixed₂ : 4*flux₂=0) (mixed₃ : 4*flux₃=0) :
    energy=0 ∧ flux₁=0 ∧ flux₂=0 ∧ flux₃=0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end KFTensorAffineSelection
