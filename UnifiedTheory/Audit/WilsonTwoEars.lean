/-
Two-ear decomposition and eigenvalue comparison.
The path integrals and the geometry enumeration are separate inputs.
-/
import UnifiedTheory.Audit.WilsonEigenvalueBudget

noncomputable section
open Finset
open UnifiedTheory.Audit.WilsonEigenvalueBudget
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonTwoEars

theorem two_ears (u x p q c a b : ℝ) :
    x = (x-u*(a+b)+u^2*c) +
      u*((a-u*(p+c)+2*u^2)+(b-u*(q+c)+2*u^2)) +
      (u^2*(p+q+c)-4*u^3) := by ring

theorem rotate (t a b c : ℝ) :
    -2*t*(1-t*a)*(1-t*b)*(1-t*c) +
    (t+a)*(1-t*b)*(1-t*c) + (1-t*a)*(t+b)*(1-t*c) + (1-t*a)*(1-t*b)*(t+c) =
    t+(a+b+c)-(2*t+t^3)*(a*b+a*c+b*c)+(3*t^2+2*t^4)*a*b*c := by ring

theorem omitted_side (p q w : ℝ) :
    p^2+3*(4*w*p*q)=p^2+12*w*p*q := by ring

theorem counts :
    10368 + 2592 + 7776 + 5184 + 1296 = (27216 : ℕ) ∧
    27216*3=648*126 ∧ 5184+1296+7776=14256 ∧
    44712-27216=17496 := by decide

theorem linear_split (x y : ℝ) :
    (x+y)^2 ≤ 8*x^2 + (1+1/7)*y^2 := by nlinarith [sq_nonneg (7*x-y)]

def Fits (x y : ℝ) : Prop :=
    0 ≤ x ∧ x^3 ≤ y ∧ 0.31858^3 ≤ y+0.1485*(0.31858-x)

theorem zero : Fits 0 0 := by norm_num [Fits]
theorem knot_one : Fits 0.048710928 0.000201623 := by norm_num [Fits]
theorem knot_two : Fits 0.070731716 0.000440517 := by norm_num [Fits]
theorem knot_three : Fits 0.096280262 0.001204189 := by norm_num [Fits]
theorem knot_four : Fits 0.119240743 0.002834134 := by norm_num [Fits]
theorem knot_five : Fits 0.136876377 0.005447568 := by norm_num [Fits]
theorem end_point : Fits 0.31858 0.038154220 := by norm_num [Fits]

theorem segment_fits {x y X Y : ℝ} (h : Fits x y) (k : Fits X Y)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Fits ((1-t)*x+t*X) ((1-t)*y+t*Y) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ka,kb,kc⟩ := k
  have hh := sub_nonneg.mpr hu
  have hh' : 0 ≤ 2-t := by linarith
  have e : 0 ≤ t*(1-t)*(x-X)^2*((2-t)*x+(1+t)*X) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb hh, mul_le_mul_of_nonneg_left kb ht,
      cubic_identity x X t, e]
  · linarith only [mul_le_mul_of_nonneg_left hc hh, mul_le_mul_of_nonneg_left kc ht]

theorem reading {x y z r : ℝ} (h : Fits x y) (hz : 0 ≤ z) (hu : z ≤ 0.31858)
    (hr : 0 ≤ r) (hd : z^2 ≤ z*x+r) : z^4 ≤ z*y+0.1485*r := by
  obtain ⟨hx,hp,hq⟩ := h
  rcases le_total z x with he|he
  · linarith [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hz he 3).trans hp) hz]
  · have ht : z^3 ≤ y+0.1485*(z-x) := by
      have hl : z^2+z*x+x^2 ≤ 0.31858^2+0.31858*x+x^2 := by
        linarith [pow_le_pow_left₀ hz hu 2, mul_le_mul_of_nonneg_right hu hx]
      have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)
      by_cases hj : 0.31858^2+0.31858*x+x^2 ≤ 0.1485
      · linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr he)]
      · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge hj))]
    linarith [mul_le_mul_of_nonneg_left ht hz]

theorem cost :
    0.00595*0.191773+0.1485*(0.053881494+0.01295/1.67219)+0.004532^2/3 < (0.01030 : ℝ) ∧
    0.01207+0.00087455 < (0.01295 : ℝ) := by norm_num

end UnifiedTheory.Audit.WilsonTwoEars
