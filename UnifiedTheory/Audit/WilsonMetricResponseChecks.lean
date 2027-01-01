/-
  Tangent metric comparisons at changing precision and their finite-length recursion.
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
namespace UnifiedTheory.Audit.WilsonMetricResponseChecks
open Finset
open scoped RealInnerProductSpace


theorem cross_split (x y c : ℝ) :
    2*c*x*y ≤ x^2/40+40*c^2*y^2 := by
  nlinarith [sq_nonneg (x-40*c*y)]

theorem add_precision (k A B x y c w : ℝ) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (hc : 4*c ≤ 3*k) (h : A ≤ x-w/40+c*y) (hK : B ≤ y/4) :
    A+k*B ≤ x+k*y-w/40 := by
  nlinarith [mul_le_mul_of_nonneg_right hc hy,
    mul_le_mul_of_nonneg_left hK hk]

theorem margin_remaining (p q w : ℝ) (h : p ≤ q-w/40) :
    w/80 ≤ q-p-w/80 := by linarith

theorem normalized_defect (x r t : ℝ) (hr : 0 ≤ r) (hx : 1 ≤ x)
    (h : t ≤ x+r) : t ≤ (1+r)*x := by
  nlinarith [mul_le_mul_of_nonneg_left hx hr]

theorem geometric_rate (k : ℕ) (z : ℝ) (h : z^2 ≤ 2) :
    (1/4:ℝ)^k*z^(2*k) ≤ (1/2:ℝ)^k := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

theorem accumulated_error (a : ℕ → ℝ) (p : ℝ)
    (b : ∀ n, a n ≤ p*(1/2)^n) (n : ℕ) :
    ∑ k ∈ range n, a k ≤ 2*p*(1-(1/2)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith [b n]

theorem telescoped_metric (E L : ℕ → ℝ) (h : ∀ k, E k + L k = E (k+1))
    (n : ℕ) : E 0 + (∑ k ∈ range n, L k) = E n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih, h]

theorem normalized_product (E : ℕ → ℝ) (h : ∀ k, E (k+1) ≤ 4*E k)
    (n : ℕ) : E n ≤ (2^n)^2*E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      E (n+1) ≤ 4*E n := h n
      _ ≤ 4*((2^n)^2*E 0) := by linarith
      _ = _ := by ring

theorem extension_lower (x y z : ℝ) (hx : x ≤ y) (hz : -x/2 ≤ z) :
    x/2 ≤ y+z := by linarith

theorem extension_upper (x y z C : ℝ) (hx : y ≤ C*x) (hz : z ≤ x/2) :
    y+z ≤ (C+1/2)*x := by linarith

theorem reserve_for_residual (u x d q z r t : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hz : z ≤ 2*x)
    (ha : 2*(1+t)*x ≤ u+r+q)
    (hb : r+d ≤ x+t/4*z) :
    x+d+t*x ≤ u+q := by
  nlinarith [mul_le_mul_of_nonneg_left hz ht]

theorem dual_cost (u v t : ℝ) (ht : 0 < t) (h : t ≤ 1) :
    2*(1+t)*u*v ≤ t/2*u^2+8/t*v^2 := by
  have a : (1+t)^2 ≤ 4 := by nlinarith
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg v)
  have c := sq_nonneg (t*u-2*(1+t)*v)
  field_simp
  nlinarith

theorem amplified_cost (t z : ℝ) (ht : 0 ≤ t) (h : t ≤ 1) (hz : 0 ≤ z) :
    (1+t)^2*z ≤ z+3*t*z := by
  have hh : (1+t)^2 ≤ 1+3*t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh hz]

theorem combined_dual_bound (u x d q z r t v w : ℝ)
    (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1) (hz : z ≤ 2*x)
    (ha : 2*(1+t)*x ≤ u+r+(q+2*(1+t)*w*v))
    (hb : r+d ≤ x+t/4*z) (hw : w^2 ≤ 2*x) :
    x+d ≤ u+q+8/t*v^2 := by
  have p := reserve_for_residual u x d (q+2*(1+t)*w*v) z r t hx ht.le hz ha hb
  have s := dual_cost w v t ht ht'
  nlinarith [mul_le_mul_of_nonneg_left hw ht.le]

end UnifiedTheory.Audit.WilsonMetricResponseChecks
