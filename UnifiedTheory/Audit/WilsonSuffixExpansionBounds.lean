/-
  Ordered insertion with an annihilated suffix and a change of frame.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSuffixExpansionBounds
open Finset
open scoped RealInnerProductSpace


theorem suffix_hit {R : Type*} [Ring R] (A U S P : R) (h : A*U=0) :
    P*A*S*U = P*A*(S-1)*U := by
  rw [mul_sub, mul_one, sub_mul, mul_assoc P A U, h, mul_zero, sub_zero]

theorem mixed_hit {R : Type*} [Ring R] (A U D S W E : R) (h : A*U=0) :
    (A+D+E)*(1+S+W)*U - (A*S+D)*U =
      (A*W+D*(S+W)+E*(1+S+W))*U := by
  calc
    _ = A*U+(A*W+D*(S+W)+E*(1+S+W))*U := by noncomm_ring
    _ = _ := by rw [h,zero_add]

theorem frame_order {R : Type*} [Ring R] (A B O Q : R) (h : O*Q=1) :
    (1+B)*O*(1+A)*Q-1 = B+O*A*Q+B*O*A*Q := by
  calc
    _ = (O*Q-1)+B*(O*Q)+O*A*Q+B*O*A*Q := by noncomm_ring
    _ = _ := by rw [h,sub_self,zero_add,mul_one]

theorem small_rotation {R : Type*} [Ring R] (A O Q : R) :
    O*A*Q-A = (O-1)*A*Q+A*(Q-1) := by noncomm_ring

theorem endpoint_cross (x y u v : ℝ) :
    x*v-y*u = (x-u)*v-(y-v)*u := by ring

theorem suffix_cost (g t x b : ℝ) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (h : x ≤ g*b*(g*t+g)) : x ≤ 2*g^2*t*b := by
  nlinarith only [h,mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg g) hb)]

theorem line_tail (d g : ℝ) (hd : 0 < d) :
    g^2*d*(1/d^2) = g^2/d := by field_simp

theorem power_budget (d s m t : ℝ) (hd : d=1/8) (hs : s=99/100)
    (hm : m=1/20) (ht : t= -(2/5)) :
    -2+4*d+m-s < -2*s-1/10 ∧ -2-d < -2*s-1/10 ∧
    -2+t < -2*s-1/10 ∧ -1+t-2*s < -2*s-1/10 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end UnifiedTheory.Audit.WilsonSuffixExpansionBounds

