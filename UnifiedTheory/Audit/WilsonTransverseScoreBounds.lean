/-
  Rooted quotient, telescoping with differentiated slots and determinant expansion.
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
namespace UnifiedTheory.Audit.WilsonTransverseScoreBounds
open Finset
open scoped RealInnerProductSpace


theorem endpoint_slots {R : Type*} [Ring R] (H A u v : R) :
    (H+A)*v-(H-A)*u = H*(v-u)+A*(v+u) := by noncomm_ring

theorem reverse_slots {R : Type*} [Ring R] (H A u v : R) :
    H*(u-v)+(-A)*(v+u) = -(H*(v-u)+A*(u+v)) := by noncomm_ring

theorem constant_kernel {R : Type*} [Ring R] (Q z c : R)
    (h : Q*c=0) : Q*(z-c)=Q*z := by rw [mul_sub,h,sub_zero]

theorem shorten_three {R : Type*} [Ring R] (J K D : R) :
    J*D*J*D*J-K*D*K*D*K =
      (J-K)*D*J*D*J+K*D*(J-K)*D*J+K*D*K*D*(J-K) := by
  noncomm_ring

theorem inverse_remainder {R : Type*} [Ring R] (A : R) :
    (1+A)*(1-A+A^2-A^3)=1-A^4 := by noncomm_ring

theorem determinant_remainder {R : Type*} [Ring R] (A B C : R) :
    (1+A+B+C)*(1-A+(A^2-B)+(A*B+B*A-A^3)) =
      1+(A*(A*B+B*A-A^3)+B*(A^2-B)+C)
        +B*(A*B+B*A-A^3)+C*(-A+(A^2-B)+(A*B+B*A-A^3)) := by
  noncomm_ring

theorem weighted_endpoint (h : ℝ) (hh : 0 < h) :
    h*(1/h^4)=1/h^3 := by field_simp

theorem cycle_tail (g t h : ℝ) (hg : 0 ≤ g) (ht : 0 ≤ t) (hh : 0 < h)
    (hgt : g*t ≤ 1) :
    g^2*t/h^3+g^3*t^2/h^3+g^4*t^3/h^3 ≤ 3*g^2*t/h^3 := by
  have h2 : (g*t)^2 ≤ 1 := by nlinarith [mul_nonneg hg ht]
  have ha := mul_le_mul_of_nonneg_left hgt (show 0 ≤ g^2*t by positivity)
  have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ g^2*t by positivity)
  field_simp
  nlinarith

end UnifiedTheory.Audit.WilsonTransverseScoreBounds

