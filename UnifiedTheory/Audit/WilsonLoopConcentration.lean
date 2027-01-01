/-
  Finite steps for WILSON_LOOP_CONCENTRATION.md.
  The fixed-period input and the marked Wilson estimates are hypotheses.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLoopConcentration
open Real Finset

theorem axial_mean_bound {n c : ℝ} (hn : 0 < n) :
    c*n^2/n^4 = c/n^2 := by field_simp

theorem axial_difference {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x-y| ≤ 2 := by linarith only [abs_sub x y,hx,hy]

theorem complementary_event {p q a b : ℝ} (ha : p ≤ a) (hb : 1-p ≤ b)
    (hq : q ≤ p) : q ≤ a ∧ 1-b ≤ p := by constructor <;> linarith

theorem scaled_disagreement {r h d e : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ d) (hg : r*e ≤ h*d) (hc : h ≤ 8*r) :
    e ≤ 8*d := by
  have ht := mul_le_mul_of_nonneg_right hc h0
  apply le_of_mul_le_mul_left _ hr
  linarith only [hg,ht]

theorem concave_at_zero {r h d e : ℝ} (hr : 0 < h)
    (hc : r/h*e+(1-r/h)*0 ≤ d) : r*e ≤ h*d := by
  simp only [mul_zero, add_zero] at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hc
  linarith

theorem bernoulli_disagreement (p : ℝ) :
    p*(1-p)+(1-p)*p=2*p*(1-p) := by ring

theorem median_event {p q e : ℝ} (he : 0 ≤ e)
    (ha : e ≤ p) (hb : e ≤ 1-p) (hc : 2*p*(1-p) ≤ q) :
    2*e^2 ≤ q := by
  have := mul_le_mul ha hb he (he.trans ha)
  linarith

theorem threshold_shift {x y a b : ℝ} (hx : x ≤ a) (hy : b ≤ y)
    : b-a ≤ |x-y| := by
  linarith only [hx,hy,neg_le_abs (x-y)]

theorem weighted_cell_difference {x y z : ℝ} :
    (x-z)^2 ≤ 2*((x-y)^2+(y-z)^2) := by linarith only [sq_nonneg (x-2*y+z)]

theorem orientation_difference {r n h : ℝ} (hr : 0 < r) (hn : r ≤ n)
    (hh : 0 ≤ h) : h/n ≤ h/r := by exact div_le_div_of_nonneg_left hh hr hn

theorem square_count {x y t : ℝ} (hx : 0 < x) :
    let V := x^8
    let a := y*t/x
    V*a^4 = x^4*y^4*t^4 ∧ V*a^6=x^2*y^6*t^6 ∧ V*a^8=y^8*t^8 := by
  dsimp
  repeat' apply And.intro
  all_goals field_simp

theorem square_cost {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x^4*y^4*t^4)^2/(x^8*(y^4)^2) = t^8 := by field_simp

theorem entropy_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let V := x^8
    let b := y^8
    let R := x^2/y^2
    let K := x^2*y^12
    R^2*K^2/(b^3*V) = 1/y^4 ∧ y*K/(R*b^2)=1/y := by
  dsimp
  constructor <;> field_simp

theorem large_component_charge {y t : ℝ} (hy : 0 < y) :
    y^8*t^8/(y^4)^2=t^8 := by field_simp

theorem label_cost {k v n : ℝ} (hk : 0 ≤ k)
    (hv : v^2 ≤ 1/n) : k*v^2 ≤ k/n := by
  rw [div_eq_mul_one_div k n]
  exact mul_le_mul_of_nonneg_left hv hk

end UnifiedTheory.Audit.WilsonLoopConcentration
