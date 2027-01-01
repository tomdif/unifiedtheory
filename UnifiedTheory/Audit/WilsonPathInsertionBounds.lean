/-
  Endpoint, derivative-sum and curvature test estimates.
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
namespace UnifiedTheory.Audit.WilsonPathInsertionBounds
open Finset
open scoped RealInnerProductSpace


theorem endpoint_charge (a b x y : ℝ) :
    a*y-b*x=a*(y-b)-b*(x-a) := by ring

theorem removed_middle (x p q y z : ℝ) :
    (x*p-p*y)*q+p*(y*q-q*z)=x*(p*q)-(p*q)*z := by ring

theorem derivative_charge (L g u c : ℝ) (h : g*L ≤ 1)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hg : 0 ≤ g) (hL : 0 ≤ L) :
    g*L*(u+g*L*c) ≤ u+c := by
  have hx:=mul_nonneg hg hL
  have hy:=mul_nonneg hx hc
  have hn:=mul_le_of_le_one_left (show 0 ≤ u+g*L*c by linarith) h
  exact hn.trans (add_le_add le_rfl (mul_le_of_le_one_left hc h))

theorem short_test (r L g : ℝ) (hr : 1 ≤ r) (hl : r ≤ L) (hg : g*L ≤ 1) :
    g+1/L ≤ 2/r ∧ 1/r^3 ≤ (1/r)^2 := by
  have hp : 0 < r := by linarith
  have hq : 0 < L := by linarith
  constructor
  · have h1 : g ≤ 1/L := (le_div_iff₀ hq).mpr hg
    have h2 : 1/L ≤ 1/r := one_div_le_one_div_of_le hp hl
    rw [show (2:ℝ)/r=2*(1/r) by ring]
    linarith
  · rw [div_pow,one_pow]
    have hk : r^2 ≤ r^3 := by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg r)]
    exact one_div_le_one_div_of_le (by positivity) hk

theorem restored_partner (x r c e : ℝ) (hr : 0 < r) (hx : 0 ≤ x)
    (he : |e| ≤ c*x/r) : |x/r^3*e| ≤ c*(x/r^2)^2 := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ x/r^3)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x/r^3)).trans
  exact le_of_eq (by ring)

theorem same_term (g r L : ℝ) (hr : 1 ≤ r) (hl : r ≤ L) :
    g^2+g*(g*L)/r^2 ≤ 2*(g*L)^2/r^2 := by
  have hL : 1 ≤ L := by linarith
  have hr' : 0 ≤ r := by linarith
  have hL' : 0 ≤ L := by linarith
  have h1 := mul_self_le_mul_self hr' hl
  have h2 := mul_le_mul_of_nonneg_left hL hL'
  have hq : 0 < r := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg g),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg g)]

theorem missing_power (x r : ℝ) (h : 1 < r) (hx : 0 < x) :
    (x/r^2)^2 < x^2/r^3 := by
  have hr : 0 < r := by linarith
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left h (by positivity : 0 < x^2*r^3)]

end UnifiedTheory.Audit.WilsonPathInsertionBounds

