/-
  Cross product, cycle trace, box and gradient algebra for the adjoint bounds.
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
namespace UnifiedTheory.Audit.WilsonParallelChecks
open Finset
open scoped RealInnerProductSpace


theorem cross_energy (x y z a b c : ℝ) :
    (y*c-z*b)^2 + (z*a-x*c)^2 + (x*b-y*a)^2 =
      (x^2+y^2+z^2)*(a^2+b^2+c^2)-(x*a+y*b+z*c)^2 := by ring

theorem three_colors (x y z : ℝ) :
    4*((y^2+z^2)+(z^2+x^2)+(x^2+y^2)) = 8*(x^2+y^2+z^2) := by ring

theorem cycle_count (d l n m : ℝ) (h : m*l=d*(l-1)*n) :
    8*(m-n+1)*l=8*(d-1)*n*l-8*d*n+8*l := by linarith

theorem polarization (x y c : ℝ) : 2*((x+y+2*c)/2)-x-y=2*c := by ring

theorem dimension_loss (n m r : ℤ) (h : 2*(m-n) ≤ r+6) :
    8*(m-n)-24 ≤ 4*r := by linarith

theorem covariance_sum (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    1/b+1/(a*b/(b-a))=1/a := by
  have hb : 0 < b := lt_trans ha hab
  have hd : 0 < b-a := sub_pos.mpr hab
  field_simp
  ring

theorem kernel_clip (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) (h : x ≤ 1) :
    0 ≤ (1-x)^2/t ∧ (1-x)^2/t ≤ 1/t := by
  refine ⟨div_nonneg (sq_nonneg _) ht.le, div_le_div_of_nonneg_right ?_ ht.le⟩
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

theorem kernel_increment (t x y : ℝ) (ht : 0 < t) (h : x ≤ y) (hy : y ≤ 1) :
    (1-y)^2/t ≤ (1-x)^2/t := by
  apply div_le_div_of_nonneg_right _ ht.le
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-x-y by linarith)]

theorem green_majorant (t p u : ℝ) (ht : 0 < t) :
    2*p*u-t*u^2 ≤ p^2/t := by
  rw [le_div_iff₀ ht]
  nlinarith [sq_nonneg (p-t*u)]

theorem density_rearrangement (X A Y p t r : ℝ) (hp : 0 ≤ p)
    (ht : 0 < 1+p*r) (h : p*(X-A) ≤ Y) (h' : A ≤ t*X+r*Y) :
    p*(1-t)*X/(1+p*r) ≤ Y := by
  rw [div_le_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left h' hp]

theorem metric_floor (D E V R t u k : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : t*V-R ≤ D)
    (h' : E ≤ u*V+k*D) : t*E-u*R ≤ (u+k*t)*D := by
  nlinarith [mul_le_mul_of_nonneg_left h hu, mul_le_mul_of_nonneg_left h' ht]

theorem scaled_gain (E D R b : ℝ) (hb : 0 < b) (h : 2*E ≤ b*(D+R)) :
    (1+1/(40*b))*E-R/80 ≤ E+D/80 := by
  field_simp
  linarith

theorem spatial_constant (g : ℝ) : 8*(3-1)*g=16*g := by ring

theorem full_constant (g : ℝ) : 8*(4-1)*g=24*g := by ring

end UnifiedTheory.Audit.WilsonParallelChecks
