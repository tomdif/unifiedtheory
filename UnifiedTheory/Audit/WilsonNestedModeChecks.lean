/-
  Algebra of the compression to nested relative modes and the all-width obstruction.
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
namespace UnifiedTheory.Audit.WilsonNestedModeChecks
open Finset
open scoped RealInnerProductSpace


theorem diagonal_test (x y a : ℝ) :
    x*y - x*a - a*y + a^2=(x-a)*(y-a) := by ring

theorem projection_error (x y z : ℝ) (h : y=x) :
    x-2*y+z=z-x := by linarith

theorem coisometry {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : ∑ i ∈ s, (f i)^2 = ∑ i ∈ s, (g i)^2) :
    ∑ i ∈ s, (f i-g i)^2 =
      2*(∑ i ∈ s, (f i)^2)-2*∑ i ∈ s, f i*g i := by
  have hx : ∑ i ∈ s, (f i-g i)^2 =
      (∑ i ∈ s, (f i)^2)+(∑ i ∈ s, (g i)^2)-2*∑ i ∈ s, f i*g i := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

theorem nonzero_freq (p q r : ℝ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    6 ≤ p^2+q^2+r^2 := by nlinarith

theorem mode_inequality (u : ℝ) (h : 6 ≤ u) : 3/u ≤ 1/2 := by
  rw [div_le_iff₀ (by linarith : 0 < u)]
  linarith

theorem mode_sum (a b : ℝ) : a^3+(b^3-a^3)/2=(a^3+b^3)/2 := by ring

theorem tail (x y z u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (hu : z ≤ u) : 3*x*y/u ≤ 3*x*y/z := by
  exact div_le_div_of_nonneg_left (by positivity) hz hu

theorem triple_norm (x y z : ℝ) :
    x^2*y^2*z^2=(x*y*z)^2 := by ring

theorem gram_pair (x y e : ℝ) (he : 0 ≤ e) :
    2*e*x*y ≤ e*(x^2+y^2) := by
  nlinarith [mul_nonneg he (sq_nonneg (x-y))]

theorem cube_positive (x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) : x^3 ≤ a^3 :=
  pow_le_pow_left₀ hx hxa 3

theorem n6_upper :
    (24:ℝ)/7^3*(8+(1+2/(314/100))^3)<867/1000 := by norm_num

theorem n32_upper :
    (128:ℝ)/33^3*(8+(1+2/(314/100))^3)<442/10000 := by norm_num

theorem n32_default :
    (3166667:ℝ)/500000000 < 6334/1000000 := by norm_num

theorem n32_all :
    (33954361:ℝ)/1000000000 < 33955/1000000 := by norm_num

theorem tensor_orthogonal (p q : ℝ) (h : p^2+q^2=1) :
    p^4+2*p^2*q^2+q^4=1 := by
  calc
    _ = (p^2+q^2)^2 := by ring
    _ = 1 := by norm_num [h]

end UnifiedTheory.Audit.WilsonNestedModeChecks
