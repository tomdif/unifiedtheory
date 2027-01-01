/-
  Moment absorption and two gains from a separated curl of a primitive.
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
namespace UnifiedTheory.Audit.WilsonOscillationBounds
open Finset
open scoped RealInnerProductSpace


theorem absorb (u h a : ℝ) (n : ℕ) (hu : h ≤ u) (hh : 1 ≤ h)
    (ha : 0 ≤ a) (hm : u^(n+2) ≤ a*(h^(n+2)+u^n+u^(n+1)+1)) :
    u ≤ 4*a*h := by
  have h0 : 0 < u := by linarith
  have kh : h^(n+2) ≤ u^(n+1)*h := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hu _) (by linarith)
  have k : 1 ≤ u^n := one_le_pow₀ (by linarith)
  have ku : u^n ≤ u^(n+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have k2 : u^(n+1) ≤ u^(n+1)*h := le_mul_of_one_le_right (by linarith) hh
  have k3 : h^(n+2)+u^n+u^(n+1)+1 ≤ 4*(u^(n+1)*h) := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos h0 (n+1))
  calc
    _ = u^(n+2) := (pow_succ _ (n+1)).symm
    _ ≤ a*(4*(u^(n+1)*h)) := hm.trans (mul_le_mul_of_nonneg_left k3 ha)
    _ = _ := by ring

theorem compact_difference (r l a : ℝ) :
    r^2*r*(a/l^3)=a*(r/l)^3 := by
  rw [div_pow]
  ring

theorem first_filter_bound (u r : ℝ) (hu : 0 < u)
    (hr : 0 < r) (h : u ≤ r) : u^4/r ≤ r^2*u := by
  rw [div_le_iff₀ hr]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 3) hu.le using 1 <;> ring

theorem integrated_term (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    x^3 ≤ y^3 := pow_le_pow_left₀ hx hy 3

theorem dual_exponent (p : ℝ) (hp : 1 < p) :
    1/p+1/(p/(p-1))=1 ∧ (p-1)*(p/(p-1))=p := by
  have h : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  constructor <;> field_simp
  ring

theorem terminal_oscillation (x r s : ℝ) (h : r ≤ s) :
    x+3*(r-s) ≤ x+2*(r-s) := by linarith

end UnifiedTheory.Audit.WilsonOscillationBounds

