/-
  Free slots and projected removal on ordered trace factors.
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
namespace UnifiedTheory.Audit.WilsonFreeSlotBounds
open Finset
open scoped RealInnerProductSpace


theorem remove_factor {R : Type*} [Ring R] (J a b c d e f : R)
    (h : J*a=0) :
    b*J*(a*c+d*e)*f=b*J*d*e*f := by
  calc
    _ = b*(J*a)*c*f+b*J*d*e*f := by noncomm_ring
    _ = _ := by rw [h,mul_zero,zero_mul,zero_mul,zero_add]

theorem free_slots (k : ℕ) : min k 3 + 1 ≤ 4 :=
  Nat.add_le_add_right (min_le_right _ _) 1

theorem degree_gain (u r : ℝ) (hu : 0 < u) (hr : 0 < r)
    (h : u ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    (u/r)^(min k 3) ≤ u/r := by
  have h0 : 0 ≤ u/r := by positivity
  have h1 : u/r ≤ 1 := (div_le_one hr).mpr h
  have h2 : 1 ≤ min k 3 := le_min hk (by decide)
  simpa only [pow_one] using pow_le_pow_of_le_one h0 h1 h2

theorem three_gain (u r : ℝ) (hr : 0 < r)
    (h : u ≤ r) :
    (u/r)^3*(1/u^2) ≤ 1/r^2 := by
  field_simp
  exact h

theorem primitive_kernel (r : ℝ) (hr : 0 < r) :
    r^4*(1/r)=r^3 := by field_simp

theorem covariance_slots (u : ℝ) (hu : 0 < u) :
    u^3*(1/u^3)*(1/u^3)=1/u^3 := by field_simp

theorem residual_scale (s : ℝ) (hs : 0 < s) :
    s^4*(1/s^3)=s := by field_simp

end UnifiedTheory.Audit.WilsonFreeSlotBounds

