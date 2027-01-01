/-
  Reconstruction by telescoping, removing the coarse gradient and closing the wall correction.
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
namespace UnifiedTheory.Audit.WilsonPrimitiveRecoveryBounds
open Finset
open scoped RealInnerProductSpace


theorem telescoping (M : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (M j-M (j+1))=M 0-M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    ring

theorem cutoff_polynomial (m d l h : ℝ) (hc : (1-d)^2=l*h) :
    m-m*(2*d-d^2) = l*h*m := by rw [← hc]; ring

theorem absolute_row (r e : ℝ) (hr : 0 < r) :
    r^2*(e/r^2)=e := by field_simp

theorem transport_box (l e : ℝ) (hl : 0 < l) :
    3*l*(e/l^2)=3*e/l := by field_simp

theorem shifted_log (a d z h m : ℝ) (ha : a=d+z) :
    m*a-h=m*d+(z-h)+(m-1)*z := by rw [ha]; ring

theorem rough_term (A L g : ℝ) : g*A*(A/L)=g*A^2/L := by
  simp only [div_eq_mul_inv]
  ring

theorem wall_radius (x a b : ℝ) (hx : 0 ≤ x)
    (hb : b ≤ 1/2) (h : x ≤ a+b*x) : x ≤ 2*a := by
  nlinarith

theorem canonical_bound (l t : ℝ) (hl : 1 ≤ l) (ht : 0 ≤ t)
    (h : l^4*t ≤ 1) : l*t+l^5*t^2 ≤ 2*l*t := by
  have hp : 0 ≤ l := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hp ht)]

end UnifiedTheory.Audit.WilsonPrimitiveRecoveryBounds

