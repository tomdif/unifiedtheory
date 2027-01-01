/-
  Selected finite row, routing, and gradient deductions.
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
namespace UnifiedTheory.Audit.WilsonRoutingChecks
open Finset
open scoped RealInnerProductSpace

theorem even_schatten (a b k : ℝ) (m : ℕ) (ha : 0 < a)
    (hb : 0 ≤ b) (hk : 0 ≤ k)
    (h : a^(m+2) ≤ k^2*b^2*a^m) : a ≤ k*b := by
  have hs : a^2 ≤ (k*b)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < a^m by positivity)
    rw [mul_comm, ← pow_add, mul_pow]
    exact h
  nlinarith [mul_nonneg hk hb]

theorem mixed_minimum (x u v K : ℝ)
    (hu : 0 < u) (hv : 0 < v)
    (h : 2*(u*v)*x ≤ K*(v*u+u*v)^2) :
    x ≤ 2*K*u*v := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(u*v) by positivity)
  linarith only [h]

theorem reflected_word (n a b : ℕ) (h : a+b+1=n) :
    2*a<n ∨ 2*b<n := by omega

theorem row_le (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ y) : a*x+b*x ≤ (a+b)*y := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h hb)

theorem flux_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y a b : E) (h : ⟪x,b⟫ = ⟪y,a⟫) :
    ⟪x,a⟫ - ⟪y,b⟫ = ⟪x-y,a+b⟫ := by
  rw [inner_sub_left, inner_add_right, inner_add_right, h]
  ring

theorem factor_two (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem scalar_young (d x a e : ℝ) (he : 0 < e) :
    d*a*x ≤ e*d^2+(a*x)^2/(4*e) := by
  have h : d*a*x-e*d^2 ≤ (a*x)^2/(4*e) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (2*e*d-a*x)]
  linarith

theorem two_schur (k r s x y : ℝ) (hk : 0 ≤ k) (hr : 0 < r)
    (hs : 0 < s) :
    2*k*x*y ≤ k*(r*x^2/s+s*y^2/r) := by
  have h : 2*x*y ≤ r*x^2/s+s*y^2/r := by
    field_simp
    nlinarith only [sq_nonneg (r*x-s*y)]
  linarith only [mul_le_mul_of_nonneg_left h hk]

theorem signed_price (d x t e : ℝ) (he : 0 < e) (hd : 0 ≤ d)
    (ht : t ≤ e^2/4) (h : x ≤ e/2*d+2/e*(t*d)) :
    x ≤ e*d := by
  have ht' := mul_le_mul_of_nonneg_right ht hd
  have he' : 2/e*(t*d) ≤ e/2*d := by
    field_simp
    linarith
  linarith

theorem union_exponent (c L b e : ℝ) (n : ℕ) (h : c*L^2 ≤ b*e^2/2) :
    (n:ℝ)*(c*L^2-b*e^2) ≤ -(n:ℝ)*(b*e^2/2) := by
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n by positivity)]

theorem threshold_cost (a z : ℝ) (hz : 0 ≤ z) :
    (1+z)^2*(1-z)*a^2 ≤ (1+z)*a^2 := by
  have h : 0 ≤ (1+z)*z^2*a^2 := by positivity
  linarith only [h]

theorem dual_extra (t r x e a y : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hx : a ≤ 2*t) (hs : 2*r ≤ e)
    (h : 2*(1+e)*t ≤ y+t+r*a+x) :
    (1+e)*t ≤ y+x := by
  linarith [mul_le_mul_of_nonneg_right hs ht, mul_le_mul_of_nonneg_left hx hr]

theorem dual_cross (y t a r : ℝ) (hr : 0 < r) (ha : a^2 ≤ 2*t) :
    2*a*y ≤ r*t+2*y^2/r := by
  have h : 2*a*y-r*t ≤ 2*y^2/r := by
    apply (le_div_iff₀ hr).mpr
    nlinarith only [sq_nonneg (r*a-2*y), mul_le_mul_of_nonneg_left ha (sq_nonneg r)]
  linarith

end UnifiedTheory.Audit.WilsonRoutingChecks

