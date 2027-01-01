/-
  Reordering the second log before bounds, a wall restriction and two region estimates.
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
namespace UnifiedTheory.Audit.WilsonLongLogBounds
open Finset
open scoped RealInnerProductSpace


theorem reorder {ι κ : Type*} (S : Finset ι) (U : Finset κ)
    (w a : ι → ℝ) (T : ι → κ → ℝ) (e : κ → ℝ) :
    (∑ l ∈ S, w l*a l*(∑ i ∈ U, T l i * e i)) =
    ∑ i ∈ U, (∑ l ∈ S, w l*T l i*a l)*e i := by
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  ring

theorem wall_restriction (a b : ℝ) (h : a+b=0) (ha : a ≠ 0) :
    b ≠ 0 ∧ a = -b := by
  constructor
  · intro hb
    exact ha (by linarith)
  · linarith

theorem scalar_cancels (I J c x y : ℝ) (h : I = J) :
    c*I+x-(c*J+y)=x-y := by rw [h]; ring

theorem subtract_constant (z c a b : ℝ) :
    z*a+c*b = (z-c)*a+c*(a+b) := by ring

theorem core_box (r m t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (t/r)^4*(1/t^3)*(m/t) = m/r^4 := by field_simp

theorem far_box (r m t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (m/r)*(1/t^3)*t^4 = m*t/r := by field_simp

theorem coefficient_product (g m L s h d : ℝ) :
    g*(m*h/d+(m*L/s)*(m/h)) = g*(m*h/d+m^2*L/(s*h)) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cross_gain (a b c u r : ℝ) (hb : 0 ≤ b)
    (hc : c ≤ a*b)
    (hs : a ≤ u^2) (ht : b ≤ r^2) :
    c ≤ (u*r)^2 := by
  have k := mul_le_mul hs ht hb (sq_nonneg u)
  rw [mul_pow]
  exact hc.trans k

end UnifiedTheory.Audit.WilsonLongLogBounds

