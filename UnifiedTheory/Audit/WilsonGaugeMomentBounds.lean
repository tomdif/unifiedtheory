/-
  Scalar estimates for periodic gauge extension and the weighted capacity.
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
namespace UnifiedTheory.Audit.WilsonGaugeMomentBounds
open Finset
open scoped RealInnerProductSpace


theorem quaternion_chord (c w a : ℝ) (hw : w^2 = 2*(1-c))
    (ha : c^2+a^2 = 1) :
    a^2 = w^2*(1-w^2/4) := by rw [hw]; nlinarith

theorem fourth_stationarity (a b : ℝ) (ha : 0 < a)
    (h : 3/4*a^4 ≤ a^3*b) :
    3/4*a ≤ b := by
  apply le_of_mul_le_mul_left _ (show 0 < a^3 by positivity)
  linarith

theorem small_connection (a x c : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hc : 0 ≤ c)
    (h : a ≤ c*(x+x^2+a^2)) (ht : c*a ≤ 1/2) :
    a ≤ 4*c*x := by
  have h1 := mul_le_mul_of_nonneg_right ht ha
  have h2 := mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith) hc
  linarith

theorem norm_chord_identity (x y r : ℝ) :
    x^2+y^2-2*x*y*r-(x-y)^2 = x*y*(2-2*r) := by ring

theorem regression_tail (d n r a : ℝ)
    (hr : 0 < r) (hd : 4*d ≤ r) (ha : 0 < a)
    (h : r < 2*d+2*n/a) : a < 4*n/r := by
  have ht : r/2 < 2*n/a := by linarith
  rw [lt_div_iff₀ ha] at ht
  rw [lt_div_iff₀ hr]
  linarith

theorem partition_exponent : (16:ℝ)*(9/10)^27 < 1 := by norm_num

theorem doubling_factor (x : ℝ) (h : 8 ≤ x) :
    2*x/3+1 ≤ 4*x/5 := by linarith

theorem reflected_metric (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : c ≤ x+y) (hc : 0 ≤ c) : c^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem norm_pair_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ⟪x, y⟫ = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, h]
  ring

theorem primitive_unique (a b c : ℝ)
    (ha : a ≤ 9*c) (hb : a = 9*c+b^2) : b = 0 := by
  nlinarith [sq_nonneg b]

theorem annulus_squares (x y a b : ℝ) :
    (a^2+b^2)*(x^2+y^2)-(a*x+b*y)^2 = (a*y-b*x)^2 := by ring

theorem split_flux (x y a b : ℝ) (hh : 1 ≤ a*x+b*y) :
    1 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [annulus_squares x y a b, sq_nonneg (a*y-b*x)]

theorem reciprocal_error (u a d : ℝ) (ha : 0 < a)
    (hd : 0 ≤ d) (h : 1 ≤ (a+d)*u) : 1/a - d/a^2 ≤ u := by
  have hp : (a+d) > 0 := by positivity
  have hl : 1/(a+d) ≤ u := (div_le_iff₀ hp).mpr (by linarith)
  refine le_trans ?_ hl
  field_simp
  nlinarith [sq_nonneg d]

theorem dyadic_error (a b x t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ x*t) (h1 : a ≤ x) : (a+b)^2 ≤ a^2+x^2*(2*t+t^2) := by
  have hx := ha.trans h1
  have hm := mul_le_mul h1 h hb hx
  have hs := pow_le_pow_left₀ hb h 2
  linarith

theorem inverse_constant (L q : ℝ) :
    (L/2)/(2*q) = L/(4*q) := by ring

theorem capacity_transfer (a h : ℝ) (h0 : 0 < h)
    (ha : 0 < a) (hu : a ≤ 2/h) : 1/a ≥ h/2 := by
  rw [ge_iff_le, le_div_iff₀ ha]
  rw [le_div_iff₀ h0] at hu
  nlinarith

end UnifiedTheory.Audit.WilsonGaugeMomentBounds

