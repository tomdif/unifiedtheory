/-
  Parity factors, normalization and the two-ghost substitution in the finite flow.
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
namespace UnifiedTheory.Audit.WilsonJointFlowBounds
open Finset
open scoped RealInnerProductSpace

def signBit (i : Bool) : ℤ := if i then -1 else 1

theorem swapped_contraction (p h : Bool) :
    signBit (p && h) * signBit p = signBit (p && (!h)) := by
  cases p <;> cases h <;> decide

theorem differentiated_slot (p h : Bool) :
    signBit (p && (xor h p)) = signBit (p && (!h)) := by
  cases p <;> cases h <;> decide

theorem derivative_cross (p k : Bool) :
    signBit p * signBit (p && k) = signBit (p && (!k)) := by
  cases p <;> cases k <;> decide

theorem normalized_heat (z h dh l p q : ℝ)
    (hz : z ≠ 0) (hd : dh*z + h*l = p*z + h*l - q*z) :
    dh = p-q := by
  apply mul_right_cancel₀ hz
  linarith

theorem heat_action (z dv l p : ℝ) (hz : z ≠ 0)
    (hd : -dv*z = -l*z + (p/2)*z) : dv = l-p/2 := by
  apply mul_right_cancel₀ hz
  linarith

theorem polarize_bracket (a b c d : ℝ) :
    ((a*d-b*c)-(c*b-d*a))/2 = a*d-b*c := by ring

theorem lift_wedge (a b c d u v x y : ℝ) :
    (a*u+b*v)*(c*x+d*y)-(a*x+b*y)*(c*u+d*v) =
      (a*d-b*c)*(u*y-x*v) := by ring

theorem lift_adjugate (a b c d x y : ℝ) :
    (1+a)*((1+d)*x-b*y)+b*((1+a)*y-c*x) =
      ((1+a)*(1+d)-b*c)*x := by ring

theorem connected_degree (n m p q : ℕ) (hp : p ≤ n+2) (hq : q ≤ m+2) :
    p+q-2 ≤ n+m+2 := by omega

theorem positive_split (i j a b : ℕ) (hi : i+a > 0) (hj : j+b > 0) :
    (i < i+j ∨ (i = i+j ∧ a < a+b)) ∧
    (j < i+j ∨ (j = i+j ∧ b < a+b)) := by omega

end UnifiedTheory.Audit.WilsonJointFlowBounds

