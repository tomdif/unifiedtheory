/-
  Ward identity, divergence pairing, square completion and integrated sign algebra.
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
namespace UnifiedTheory.Audit.WilsonBochnerChecks
open Finset
open scoped RealInnerProductSpace


theorem first_ward (x y a : ℝ) : 2*x*a-(x-y)*a=(x+y)*a := by ring

theorem second_ward (x y a : ℝ) : -2*a*y-a*(x-y)=-a*(x+y) := by ring

theorem vertical_block (a b : ℝ) :
    2*(a^2+b^2)-a^2=a^2+2*b^2 := by ring

theorem vertical_cost (g : ℝ) :
    2*(8*g-1/2)-(4*g-1/2)=12*g-1/2 := by ring

theorem transported_increment (u v k p : ℝ) :
    k*(u-p)-k*(v-p)=k*(u-v) := by ring

theorem flux_difference (s a x y : ℝ) :
    s*(x-y)*a=s*x*a-s*y*a := by ring

theorem path_discrepancy (x y : ℝ) : (x-y)-x = -y := by ring

theorem gradient_mismatch (x y : ℝ) (h : x^2+y^2=1) :
    ((x+1)*(x-1)+y^2=0) ∧ ((x+1)*y-y*(x-1)=2*y) :=
  ⟨by nlinarith, by ring⟩

theorem derivative_dual (x u v : ℝ) :
    2*x*(u+v)-(u+v)^2 ≤ x^2 := by nlinarith [sq_nonneg (x-u-v)]

theorem spatial_dual (x u v : ℝ) :
    (x-u)^2+2*x*v=(x-u+v)^2+2*u*v-v^2 := by ring

theorem vertical_deficit (g : ℝ) :
    3/2-36*g+2+(12*g-1/2)=3-24*g := by ring

theorem transverse_norm (g : ℝ) : 24*((g-1/8)/2)=12*g-3/2 := by ring

theorem filter_residual (a x : ℝ) :
    -2*a+4*a*x^3-2*a*x^6 = -2*a*(1-x^3)^2 := by ring

theorem loss_nonpositive (a x : ℝ) (h : 0 ≤ a) :
    -2*a+4*a*x^3-2*a*x^6 ≤ 0 := by
  rw [filter_residual]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem zero_sum (g : ℝ) : 3/2-36*g+2+(12*g-1/2)+(24*g-3)=0 := by ring

theorem weighted_norm_ratio (g h v : ℝ) (hv : 0 < v) (hp : h=g*v) :
    h/v=g := by rw [hp,mul_div_cancel_right₀ _ hv.ne']

theorem square_ratio (a b c : ℝ) (h : 0 ≤ b) (h' : a ≤ c) :
    b*a ≤ b*c := mul_le_mul_of_nonneg_left h' h

end UnifiedTheory.Audit.WilsonBochnerChecks
