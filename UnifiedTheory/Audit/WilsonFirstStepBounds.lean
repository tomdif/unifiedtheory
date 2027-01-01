/-
Finite algebra for the two Wilson response tests. The matrix evaluations
and estimates on infinite-volume traces are separate proof obligations.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFirstStepBounds
open Finset

theorem pure_gauge_removal {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι → ι → ℝ)
    (hr : ∀ i, ∑ j, a i j = 0) (hc : ∀ j, ∑ i, a i j = 0) :
    ∑ i, ∑ j, -(a i j)*(x i-x j)^2/2 = ∑ i, ∑ j, a i j*x i*x j := by
  have h₁ : ∑ i, ∑ j, a i j * (x i^2/2) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← sum_mul, hr, zero_mul]
  have h₂ : ∑ i, ∑ j, a i j * (x j^2/2) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul, hc, zero_mul]
  conv_rhs => rw [← sub_zero (∑ i, ∑ j, a i j*x i*x j)]
  rw [← h₁]
  conv_rhs => rw [← add_zero (∑ i, ∑ j, a i j * (x i^2/2)), ← h₂]
  rw [← sub_sub]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem phase_pair (a b c x y z : ℝ) :
    (b-y)^2 - (a-x)*(c-z) =
      (b^2-a*c)+(y^2-x*z)-(2*b*y-a*z-c*x) := by ring

theorem generator_shift (a b c z : ℝ) :
    (b-z*a)^2-a*(c-2*z*b+z^2*a)=b^2-a*c := by ring

theorem residual_to_solution {R : Type*} [Ring R] (e g h x t : R)
    (he : e = g*h-1) (hx : h*x=t) (y : R) :
    (1+e)*(y-x) = e*y+(y-g*t) := by
  rw [← hx, he, add_sub_cancel, mul_sub, sub_mul, one_mul, mul_assoc g h x]
  abel

theorem product_trace {R : Type*} [Ring R] (tr : R →+ ℝ)
    (cyclic : ∀ x y, tr (x*y)=tr (y*x)) (x y z : R) :
    tr (-(x*z)-y*y-z*x) = -2*tr (x*z)-tr (y*y) := by
  rw [map_sub, map_sub, map_neg, cyclic z x]
  ring

theorem alternating_lift (a v α : ℝ) (h : 16*a=α*(v-a)) :
    16*a^2+α*(a-v)^2=16*a*v := by
  linear_combination (a-v)*h

theorem pin_interpolation (x y z r s : ℝ)
    (h : 641601*s=641600*r) :
    r*x+y+s*z=(x+y+z)-z/641601+
             (r-1)*(x+320800/641601*((x+y+z)+(x-y+z)-2*x)) := by
  linear_combination z/641601*h

theorem first_grid_totals (n : ℝ) (h : n=407239398185198 ∨ n=407239314884019) :
    829023/1000000 < n/(16*26^4*2^26)-3/3208 ∧
    n/(16*26^4*2^26)-3/3208 < 829025/1000000 := by
  rcases h with h|h <;> rw [h] <;> norm_num

theorem second_grid_totals (n : ℝ) (h : n=4125615311013930 ∨ n=4125614580491121) :
    780748/1000000 < (n/(22^4*2^26)-81/802)/336 ∧
    (n/(22^4*2^26)-81/802)/(48*(3+4/(1+1/1000000))) < 780751/1000000 := by
  rcases h with h|h <;> rw [h] <;> norm_num

theorem first_trapezoid :
    8*11*(10:ℝ)^9/((9/2)^26-1)<1/1000000 := by norm_num

theorem second_trapezoid :
    (8:ℝ)*4200000/((9/2)^22-1)<15/100000000 := by norm_num

theorem scalar_obstruction (x y d : ℝ)
    (hx : 829013/1000000 < x) (hy : y < 780752/1000000) :
    2413/100000 < max |d-x| |d-y| := by
  have h₁ : -(d-x) ≤ max |d-x| |d-y| :=
    (neg_le_abs _).trans (le_max_left _ _)
  have h₂ : d-y ≤ max |d-x| |d-y| :=
    (le_abs_self _).trans (le_max_right _ _)
  linarith

theorem first_step_transient (x κ : ℝ)
    (hx : 829013/1000000 < x) (hk : κ < 258/1000) :
    571/1000 < x-κ ∧ 5*κ/4 < x := by constructor <;> linarith

end UnifiedTheory.Audit.WilsonFirstStepBounds
