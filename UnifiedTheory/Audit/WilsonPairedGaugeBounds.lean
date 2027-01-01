/-
  Skew cancellation, power margins and the retained mass in a Wilson charge estimate.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonPairedGaugeBounds
open Finset
open scoped RealInnerProductSpace

theorem root_color_norm (x y z : ℝ) :
    ((2*y)^2+(2*z)^2)+((2*x)^2+(2*z)^2)+((2*y)^2+(2*x)^2) =
    8*(x^2+y^2+z^2) := by ring

theorem signed_pair (a b q r : ℝ) :
    (a+b)/2 * q*r = a*q*r+(b-a)*q*r/2 := by ring

theorem cutoff_leibniz (χ m j dχ dm h : ℝ) :
    (χ*m)*j-h*(dχ*m+χ*dm)=χ*(m*j-h*dm)-h*m*dχ := by ring

theorem gradient_sign (φ ψ e x y u f r : ℝ) (h : u = y-x+f+r) :
    φ*(e+x)-ψ*(e+y)+ψ*u-φ*f = (φ-ψ)*(e+y-u)+φ*r := by
  rw [h]
  ring

theorem balance_forces (v t : ℝ) (h1 : v ≤ 1/2 + t/2) (h2 : v ≤ 1-2*t) :
    v ≤ 3/5 := by linarith

theorem optimum_margins (v ε : ℝ) (h : ε=(3/5-v)/100) (hv : v<3/5) :
    0<ε ∧ v-1/2-1/10+2*ε+ε/2 < -90*ε ∧ v-1+2/5+2*ε+ε/2 < -90*ε :=
  by constructor <;> [linarith; constructor <;> linarith]

theorem annular_commutator (ε : ℝ) (h : ε<1/100) :
    -1/2+2/5+ε+ε/2 < -(1/20:ℝ) := by linarith

theorem root_error_margin (ε : ℝ) (h : ε<1/100) :
    1/2-1+2/5+2*ε < -(1/20:ℝ) := by linarith

theorem cutoff_depth (g₀ g₁ g₂ g₃ k p : ℝ)
    (hk : 0 ≤ k) (h₀ : g₀ ≤ p+k*g₁) (h₁ : g₁ ≤ p+k*g₂)
    (h₂ : g₂ ≤ p+k*g₃) :
    g₀ ≤ (1+k+k^2)*p + k^3*g₃ := by
  calc
    _ ≤ p+k*(p+k*(p+k*g₃)) := by
      apply h₀.trans
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ hk
      exact h₁.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₂ hk))
    _ = _ := by ring

theorem ward_lower (u G l e p : ℝ)
    (hu : 0 < u)
    (hG : 8*u ≤ p+e) (hp2 : p^2 ≤ 8*u*G*l) :
    8*u ≤ G*l + 2*e := by
  have b : 0 ≤ (8*u-p)^2 := sq_nonneg _
  have c := mul_le_mul_of_nonneg_left hG (show 0 ≤ 16*u by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 8*u by positivity)
  nlinarith

theorem resampling_charge (u G A w c : ℝ)
    (hc : 0 < c)
    (hG : 8*u*w ≤ 2*c*G) (ha : G ≤ 6*A) :
    2*w*u / (3*c) ≤ A := by
  rw [div_le_iff₀ (by positivity : 0 < 3*c)]
  nlinarith [mul_le_mul_of_nonneg_left ha hc.le]

theorem retained_interval (p v L U : ℝ)
    (hl : 1 ≤ L) (hu : (2*v-1)*p ≤ U) :
    1+(2*v-1)*p ≤ L+U := by linarith

theorem saturation_loss (v p X : ℝ) (hv : 1/2 < v)
    (h : 1+(2*v-1)*p ≤ X) : p ≤ (X-1)/(2*v-1) := by
  rw [le_div_iff₀ (by linarith : 0 < 2*v-1)]
  nlinarith

theorem endpoint_constants (r : ℝ) :
    4*(3/5:ℝ)*r = 12*r/5 ∧
    (1+(2*(3/5:ℝ)-1))*r/3 = 2*r/5 := by constructor <;> ring

end UnifiedTheory.Audit.WilsonPairedGaugeBounds

