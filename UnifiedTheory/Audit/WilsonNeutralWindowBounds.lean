/-
  Consequences of a centered replacement, projection support and spectral coefficients.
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
namespace UnifiedTheory.Audit.WilsonNeutralWindowBounds
open Finset
open scoped RealInnerProductSpace


theorem remove_smoothing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f h a pf pa ph pb : E)
    (sym : ⟪pf, h⟫ = ⟪f, ph⟫)
    (sym' : ⟪pa, h⟫ = ⟪a, ph⟫)
    (h1 : ⟪pf - pa, h⟫ = 0)
    (h2 : ⟪a, ph - pb⟫ = 0) : ⟪f, ph⟫ = ⟪a, pb⟫ := by
  rw [inner_sub_left] at h1
  rw [inner_sub_right] at h2
  linarith

theorem centered_square_pair (a b p : ℝ) :
    (a*b+2*p^2)-a*b = 2*p^2 := by ring

theorem three_colors (a b p : ℝ) :
    (3*(a*b+2*p^2)+6*a*b)/4-(3*a/2)*(3*b/2) = 3*p^2/2 := by ring

theorem two_replacements (x y u v err M : ℝ)
    (h1 : |x-u| ≤ err) (h2 : |y-v| ≤ err)
    (hx : |x| ≤ M) (hv : |v| ≤ M) :
    |x*y-u*v| ≤ 2*err*M := by
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have he := (abs_nonneg _).trans h1
  have hm := (abs_nonneg _).trans hx
  calc
    _ ≤ M*err + err*M := add_le_add
      (mul_le_mul hx h2 (abs_nonneg _) hm)
      (mul_le_mul h1 hv (abs_nonneg _) he)
    _ = _ := by ring

theorem smoothed_error (g t : ℝ) (hg : 0 ≤ g) (ht : 1 ≤ t)
    (hc : g*t^3 ≤ 1) : g*t^2+g^2*t^6 ≤ 2*g*t^3 := by
  have tn : 0 ≤ t := by linarith
  have hu : g*t^2 ≤ g*t^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ g*t^2 by positivity)]
  have hn : 0 ≤ g*t^3 := by positivity
  nlinarith only [hu, mul_le_mul_of_nonneg_left hc hn]

theorem terminal_residual (x a e C : ℝ)
    (h : x=a+e) (ha : |a| ≤ C) :
    |x^2-a^2| ≤ 2*C*|e|+e^2 := by
  rw [h,show (a+e)^2-a^2 = 2*a*e+e^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg e)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)) le_rfl

theorem divergence_input {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (J : E →ₗ[ℝ] F) (v w : E)
    (hv : J v = 0) (hw : J w = 0) (g : ℝ) : J (v + g • w) = 0 := by
  rw [map_add, map_smul, hv, hw, smul_zero, add_zero]

theorem scalar_inversion (r : ℝ) :
    3/512*(8*192*r)=9*r := by ring

theorem component_inversion (a z : ℝ) :
    (192*a^2+(96*a^2-384*a*z)+(192*a^2-1536*a*z+1920*z^2))*8/2560
      = 3/2*(a-2*z)^2 := by ring

theorem cone_marginal_scalar :
    3/512*(4*((1:ℝ)/3-2/5+1/7)) = 9/5040 := by norm_num

theorem cone_marginal_face :
    1/2560*(4*((1:ℝ)/3-4/15+13/105)) = 1/3360 := by norm_num

theorem vacuum_projection (m a p err : ℝ) (h : 0 ≤ p)
    (hm : |m-p-a| ≤ err) : a-err ≤ m := by
  rw [abs_le] at hm
  linarith

theorem spectral_tail (m lo rest corr u : ℝ)
    (h : lo+rest=corr) (h1 : m/3 ≤ lo) (h2 : 0 ≤ rest)
    (h3 : corr ≤ u) : m ≤ 3*u := by linarith

end UnifiedTheory.Audit.WilsonNeutralWindowBounds
