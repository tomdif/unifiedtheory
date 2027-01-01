/-
Algebra behind SMOOTH_SECTORS.md. Curvature integrals use units 16π²
and the full tensor norm for Weyl. The geometric inputs and the heat
expansion are assumptions. This file does not formalize the preprints.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.SmoothSectorHeat

/-- Negative scalar curvature costs traceless Ricci energy when χ = 0. -/
theorem residual_floor {r w e : ℝ} (hw : 0 ≤ w) (hr : 8 < r)
    (gb : w - 2*e + r/6 = 0) : 2/3 < e := by
  linarith

/-- Here r is scalar energy, m is negative scalar energy, p is the
positive part of the mean-curvature contribution 36 (max B 0)² / A.
The inequality hp is Cauchy–Schwarz applied to the positive part of R. -/
theorem heat_floor {r m p w e c : ℝ} (hw : 0 ≤ w)
    (gb : w - 2*e + r/6 = 0) (heat : 360*c = 29/6*r + 2*e + 2*w)
    (hp : p ≤ r - m) (hm : 8 < m) : 1 < 9*(c - p/72) := by
  linarith

/-- Centered at physical time t, F(t) = t² Tr exp(-t Δ).
Here a=A, b=B t, c=C t² and h is a nuisance proportional to 1/t. -/
def secondCoeff (x y z : ℝ) : ℝ := (z - 3*y + 2*x) / 6

theorem raw_bias (a b c h : ℝ) :
    secondCoeff (a+b+c+h) (a+2*b+4*c+h/2) (a+4*b+16*c+h/4) = c+h/8 := by
  unfold secondCoeff
  ring

theorem cancel_bias (a b c h : ℝ) :
    (8 * (secondCoeff (a+2*b+4*c+h/2) (a+4*b+16*c+h/4)
      (a+8*b+64*c+h/8) / 4) -
      secondCoeff (a+b+c+h) (a+2*b+4*c+h/2) (a+4*b+16*c+h/4)) / 7 = c := by
  unfold secondCoeff
  ring

/-- Relative Euler characteristic and the two forced handle indices. -/
theorem critical_count {c₀ c₁ c₂ c₃ c₄ : ℕ}
    (h₁ : 1 ≤ c₁) (h₃ : 1 ≤ c₃) (hχ : c₀ + c₂ + c₄ = c₁ + c₃) :
    4 ≤ c₀ + c₁ + c₂ + c₃ + c₄ := by
  omega

end UnifiedTheory.Audit.SmoothSectorHeat
