/-
  Algebra for WILSON_SHIFTED_SECTORS.md.
  The transfer and the finite vertex calculation are separate.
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
namespace UnifiedTheory.Audit.WilsonShiftedSectors
open Real Finset

theorem rotate_sign (x y u v c : ℝ) (h : x-y = c*(u-v)) :
    (x-y)/2 = c*((u-v)/2) := by rw [h]; ring

theorem first_difference {b d c t : ℝ}
    (h : 1+b-d = c*(1+t)) : b-d = c-1+c*t := by linarith

theorem signed_lower {c m t : ℝ} (hc : 1 ≤ c) (hm : m ≤ 1)
    (ht : -m ≤ t) : -m ≤ c-1+c*t := by
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hm),
                 mul_le_mul_of_nonneg_left ht (show 0 ≤ c by linarith)]

theorem signed_upper {c C m t : ℝ} (hl : 0 ≤ c) (hc : c ≤ C)
    (hm : 0 ≤ m) (ht : t ≤ m) : c-1+c*t ≤ C-1+C*m := by
  linarith only [hc, mul_le_mul_of_nonneg_left ht hl, mul_le_mul_of_nonneg_right hc hm]

theorem first_corner (a b : ℝ) :
    let v := a+b
    let d := a-b
    2*a = v+d ∧ 2*b = v-d := by
  dsimp
  constructor <;> ring

theorem second_corner (a b c : ℝ) :
    let v := a+2*b+c
    let d := a-b
    let e := b-c
    4*a = v+3*d+e ∧ 4*b = v-d+e ∧ 4*c = v-d-3*e := by
  dsimp
  repeat' apply And.intro
  all_goals ring

theorem third_corner (a b c d : ℝ) :
    let v := a+3*b+3*c+d
    let l := a-b
    let m := b-c
    let n := c-d
    8*a = v+7*l+4*m+n ∧ 8*b = v-l+4*m+n ∧
    8*c = v-l-4*m+n ∧ 8*d = v-l-4*m-7*n := by
  dsimp
  repeat' apply And.intro
  all_goals ring

theorem square_mixture {p x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    (p*x+(1-p)*y)^2 ≤ p*x^2+(1-p)*y^2 := by
  linarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sq_nonneg (x-y))]

theorem split_interval {c v w a b : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1)
    (hv : v ≤ a) (hw : w ≤ b) : c*v+(1-c)*w ≤ c*a+(1-c)*b := by
  exact add_le_add (mul_le_mul_of_nonneg_left hv hc)
    (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hd))

theorem ratio_small {u v : ℝ} (hv : 0 ≤ v)
    (h : (1+v)^2 ≤ (1+u)^4*(1+v)) : v ≤ (1+u)^4-1 := by
  have hp : 0 < 1+v := by linarith
  have h' := le_of_mul_le_mul_right (show (1+v)*(1+v) ≤ (1+u)^4*(1+v) by
    simpa only [sq] using h) hp
  linarith

theorem ratio_comparison {c x y : ℝ} (hy : 0 ≤ y)
    (h : c^2*(1+y) = 1+x) : c^2 ≤ 1+x := by
  linarith only [h,mul_nonneg (sq_nonneg c) hy]

theorem affinity_ceiling : (1-(0.04540:ℝ))^2*(1+0.097382) > 1 := by norm_num

theorem stronger_rate : (1-(0.04532:ℝ))^2*(1+0.0972) > 1 := by norm_num

theorem physical_rates :
    (0.10904903:ℝ)/4 ≥ 0.02726 ∧ (0.33505968:ℝ)/4 ≥ 0.08376 := by norm_num

theorem clock_interpolation {n : ℝ} (hn : 0 < n) :
    (3/(5*n))*n + (1-3/(5*n))*(8*n/3) = 8*n/3-1 := by field_simp; ring

end UnifiedTheory.Audit.WilsonShiftedSectors
