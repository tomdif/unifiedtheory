/-
  Scalar checks for WILSON_BULK_COVARIANCE and WILSON_BULK_SUSCEPTIBILITY.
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
namespace UnifiedTheory.Audit.WilsonBulkMirror
open Finset
open scoped RealInnerProductSpace


def den (r x : ℝ) : ℝ := (1-r)^2+4*r*x

def rowKernel (r x : ℝ) : ℝ := 2*(1-r-2*x)/den r x

theorem denominator_pos {r x : ℝ} (hr : 0 ≤ r) (hu : r < 1) (hx : 0 ≤ x) :
    0 < den r x := by
  unfold den
  have : 0 < 1-r := by linarith
  positivity

theorem row_difference (r x y : ℝ) (hx : 0 < den r x) (hy : 0 < den r y) :
    rowKernel r x - rowKernel r y = 4*(1-r^2)*(y-x)/(den r x * den r y) := by
  unfold rowKernel
  field_simp
  unfold den
  ring

theorem even_decreases {r x y : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) : rowKernel r y ≤ rowKernel r x := by
  have h1 := denominator_pos hr hu hx
  have h2 := denominator_pos hr hu (le_trans hx hxy)
  apply sub_nonneg.mp
  rw [row_difference r x y h1 h2]
  have he : 0 ≤ 1-r^2 := by nlinarith
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) (by positivity)

theorem odd_increases {r x y a : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    a - rowKernel r x ≤ a - rowKernel r y :=
  sub_le_sub_left (even_decreases hr hu hx hxy) _

theorem denominator_scaling {r x y : ℝ} (hxy : x ≤ y) :
    x * den r y ≤ y * den r x := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg (1-r))
  unfold den
  nlinarith only [h]

theorem weighted_angle {r x y : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x*(1-y)*(rowKernel r x - rowKernel r 1) ≤
    y*(1-x)*(rowKernel r y - rowKernel r 1) := by
  have hx' := denominator_pos hr hu hx
  have hy' := denominator_pos hr hu (le_trans hx hxy)
  have ht := denominator_pos hr hu (zero_le_one' ℝ)
  rw [row_difference r x 1 hx' ht, row_difference r y 1 hy' ht]
  have h0 : 0 ≤ 1-r^2 := by nlinarith
  have h1 : 0 ≤ 1-y := by linarith
  have h2 : 0 ≤ 1-x := by linarith
  have h := mul_le_mul_of_nonneg_left (denominator_scaling (r:=r) hxy)
    (show 0 ≤ 4*(1-r^2)*(1-y)*(1-x) by positivity)
  field_simp
  nlinarith only [h]

theorem rank_deficit (R : ℝ) :
    3*R^4 - (3*R+1)*(R-1)^3 = 8*R^3-6*R^2+1 := by ring

theorem phase_triangle {u v w q : ℝ} (h : v ≤ w + u) (hv : v = q)
    (hu : u < q/2) : q/2 < w := by linarith

theorem diagonal_choice (x y : ℝ) :
    x^2 ≤ (x+y)^2 ∨ x^2 ≤ (x-y)^2 := by
  by_cases h : x^2 ≤ (x+y)^2
  · exact Or.inl h
  · right
    nlinarith [sq_nonneg y]

theorem alias_upper {a b c d e : ℝ} (hb : 0 ≤ b)
    (h : (a+b)/2 ≤ (c+d)/2) (hc : c ≤ e) : a ≤ e+d := by linarith

theorem multiplier_error {a r s J : ℝ}
    (hr : 0 ≤ r) (ha : a^2 ≤ s^2) (hb : s^2 * r ≤ J) :
    a^2 * r ≤ J := le_trans (mul_le_mul_of_nonneg_right ha hr) hb

theorem raw_change (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem residual_mixed {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (ha' : a ≤ t) (hb' : b ≤ t) (hc : c^2 ≤ a*b) : |c| ≤ t := by
  have h := hc.trans (mul_le_mul ha' hb' hb (le_trans ha ha'))
  rw [abs_le]
  constructor <;> nlinarith

theorem difference_rate : (3 : ℝ)/90 < (1-4/240)/29 := by norm_num

theorem missing_price {m c e : ℝ} (hm : m ≤ 9/2+e) (hc : 9/2-e ≤ c) :
    m-c ≤ 2*e := by linarith

theorem pressure_budget {t B m q e : ℝ} (ht : 0 ≤ t) (hle : t ≤ 2*B)
    (he : 0 ≤ e) (hm : 0 ≤ m-q) :
    t^2 * (m-q-e) ≤ 4*B^2 * (m-q) := by
  calc
    _ ≤ t^2 * (m-q) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hm

end UnifiedTheory.Audit.WilsonBulkMirror

