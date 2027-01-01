/-
  Finite scalar inequalities for WILSON_SHORT_ROTATIONS and WILSON_SPATIAL_VARIANCE.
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
namespace UnifiedTheory.Audit.WilsonShortRotation
open Finset
open scoped RealInnerProductSpace


theorem radial_margin (r s : ℝ) :
    r^2*(1-r^2/4)*(1-s^2/4) - (s-s*r^2/4)^2 =
    (1-r^2/4)*(r^2-s^2) := by ring

theorem chord_lower {r s y : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (hu : r ≤ 2)
    (hy : 0 ≤ y) (he : y^2 = r^2*(1-r^2/4)*(1-s^2/4)) :
    s ≤ s*r^2/4 + y := by
  have h0 : 0 ≤ 1-r^2/4 := by nlinarith
  have h1 : 0 ≤ r^2-s^2 := by nlinarith
  have h2 := mul_nonneg h0 h1
  rw [← radial_margin, ← he] at h2
  nlinarith only [h2, hy]

theorem short_cutoff {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (he : t^2 = 1 + 2*r^2) :
    2*(t-1) < r ↔ r < 4/7 := by
  constructor
  · intro h
    have h1 := mul_pos (show 0 < 2+r-2*t by linarith)
      (show 0 < 2+r+2*t by linarith)
    by_contra! hp
    nlinarith only [h1,he, mul_le_mul_of_nonneg_right hp hr.le]
  · intro h
    by_contra! hp
    have h1 := mul_nonneg (show 0 ≤ 2*t-(2+r) by linarith)
      (show 0 ≤ 2*t+(2+r) by linarith)
    nlinarith only [h1,he, mul_lt_mul_of_pos_right h hr]

theorem cubic_cutoff {c : ℝ} (h : c < 8/21) :
    3*c/2 < 4/7 := by linarith

theorem tilted_identity {l h b m v c z : ℝ} (hh : h = l + 3/2)
    (h1 : b*m = h-(h-1)*z) (h2 : m-b*v = (h-1)*c) :
    b^2*v-l = 3/2-(h-1)*(z+b*c) := by
  have h3 := congrArg (fun t => b*t) h2
  dsimp at h3
  linarith only [h1,h3,hh]

theorem tilt_pair (t u : ℝ) (ht : t < 2) (hu : u < 2) :
    (t/(2-t)-u/(2-u))*(t-u)/2 = (t-u)^2/((2-t)*(2-u)) := by
  have h0 : 0 < 2-t := by linarith
  have h1 : 0 < 2-u := by linarith
  field_simp
  ring

theorem contact_law {b l v : ℝ} (hb : 0 < b) (hv : b^2*v ≤ l+3/2) :
    v-l/b^2 ≤ (3/2)/b^2 := by
  field_simp
  linarith

theorem polar_square (a c : ℝ) :
    (1+a-a*c)^2 + a^2*(1-c^2) = 1 + a*(a+1)*(2-2*c) := by ring

theorem charge_budget {s b d : ℝ} (hb : 0 ≤ b) (hs : s ≤ 12*b*d^2) :
    1+s/(1+b*d^2) ≤ 13 := by
  field_simp
  linarith

theorem sparse_cost (x y : ℝ) :
    2*x*y-2*y^2 ≤ x^2-y^2 := by nlinarith [sq_nonneg (x-y)]

theorem weighted_pair (x y : ℝ) :
    2 * |x| * |y| ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem sum_cost {u v D : ℝ} (h : D ≤ (u+v)^2) :
    D ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]

theorem kernel_term (y b m : ℝ) :
    (y^2-m)-(y^2+y/b) = -m-y/b := by ring

theorem spatial_price {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |1-x*y*z| ≤ (1-x)+(1-y)+(1-z) := by
  have h1 : 0 ≤ 1-x := by linarith [(abs_le.mp hx).2]
  have h2 : 0 ≤ 1-y := by linarith [(abs_le.mp hy).2]
  have h3 : 0 ≤ 1-z := by linarith [(abs_le.mp hz).2]
  have h4 : |x*y| ≤ 1 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hx hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ = |(1-x)+x*(1-y)+x*y*(1-z)| := by congr 1; ring
    _ ≤ |(1-x)+x*(1-y)|+|x*y*(1-z)| := abs_add_le _ _
    _ ≤ |1-x|+|x*(1-y)|+|x*y*(1-z)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_of_nonneg h1, abs_mul x (1-y), abs_mul (x*y) (1-z),
        abs_of_nonneg h2, abs_of_nonneg h3]
      nlinarith only [mul_le_mul_of_nonneg_right hx h2, mul_le_mul_of_nonneg_right h4 h3]

theorem generator_sign {m b q : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (hq : q ≤ 1) :
    3*b*q-b^2*m ≤ 3*b := by
  nlinarith [mul_nonneg (sq_nonneg b) hm]

end UnifiedTheory.Audit.WilsonShortRotation

