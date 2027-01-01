/-
Finite estimates used in WILSON_TANGENT_TRACES.md.
The norm bounds, three-lines theorem and covering argument are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonTangentTraces

theorem block_estimate {ι : Type*} (a d w : ι → ℝ) (s : Finset ι) (q : ℝ)
    (h : ∀ i ∈ s, a i ≤ d i*q) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, a i*w i) ≤ q*(∑ i ∈ s, d i*w i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_right (h i hi) (hw i hi)]

theorem order_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) : (∑ i : ι, if i=j then (Fintype.card ι : ℝ) else 0) = Fintype.card ι := by simp

theorem rank_weight (a x : ℝ) :
    (169/100)*(1/40)^4 * (10*a*x)^4 =
     (169/100)*(7*a/8)^4*(x/(7/2))^4 := by ring

theorem bessel :
    let r := (96:ℝ)/1000
    let a := (1-r^2/8)/((1-r^2/12)*(1-r^2/4))
    10*a*r < 962/1000 ∧ 169/100*(7*a/8)^4 < 1 := by norm_num

theorem dimension_tail : 4/(1-4/(40:ℝ)^2)<5 ∧ 1/(1-1/(40:ℝ)^4)<3/2 := by norm_num

theorem support_low_high {a b m x : ℝ} (hl : a ≤ 3/2*m*x^4)
    (hh : b ≤ 1/2*m*x^4) : a+b ≤ 2*m*x^4 := by linarith

theorem geometric_tail {x m : ℝ} (hm : 0 ≤ m)
    (hs : 5*m*x ≤ 1/2) (hc : 5^6*m^5*x^2 ≤ 1/4) :
    (5*m*x)^6/(1-5*m*x) ≤ 1/2*m*x^4 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-5*m*x)]
  have ha := mul_le_mul_of_nonneg_right hc (show 0 ≤ m*x^4 by positivity)
  have hb := mul_le_mul_of_nonneg_right hs (show 0 ≤ (1/2)*m*x^4 by positivity)
  linarith only [ha,hb]

theorem descending_ratios :
    ((1001:ℝ)/1000)^3*(962/1000)^2 < 1 ∧
    ((1001:ℝ)/1000)^15*(962/1000)^4 < 1 := by norm_num

theorem ratio_difference (x y : ℝ) :
    (1+y)^2 - (1+x)^3 = 2*y - 3*x + y^2 - 3*x^2-x^3 := by ring

theorem ratio_error {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/1000) :
    (5*x+4*x^2+x^3)/(1-x)^3 ≤ 6*x := by
  have hp : 0 < 1-x := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (1-x)^3)]
  have ha : x^2 ≤ (1/1000)*x := by nlinarith
  have hc : x^4 ≤ (1/1000)*x^3 := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ x^3 by positivity)]
  linarith only [hx, ha, hc, show 0 ≤ x^3 by positivity]

theorem inverse_range :
    27*(1-(-61/100))/(2*(1-2*(-61/100))^3)-(1:ℝ)<1 ∧
    (4:ℝ)<27*(5-4*(-61/100))/(2*(1-2*(-61/100))^4) ∧
    (27:ℝ)*(36+24*(66/100))/(2*(21/10)^5)<18 ∧
    (66/100:ℝ)^2<1/2 := by norm_num

theorem local_lower {x v : ℝ} (hx : 0 ≤ x) (hd : x ≤ 1/20)
    (h : 4*x-9*x^2 ≤ v) : 3*x ≤ v := by nlinarith

theorem lift_estimate {v x e : ℝ} (h : 3*x ≤ v) (hu : v ≤ 6*e) : 2*x ≤ 4*e := by linarith

theorem compare_exponent {n a b d : ℝ} (hn : 0 ≤ n) (hs : 176/10000 ≤ 4*a-7*b)
    (hd : d ≤ 2*n*(176/10000)) : 14*n*b ≤ 8*n*a-d := by
  linarith only [hd, mul_le_mul_of_nonneg_left hs hn]

theorem improved_side {x n : ℝ} (hx : 0 < x) (hn : (32/35)*x ≤ 4*n) :
    64/10 ≤ 28*n/x := by
  rw [le_div_iff₀ hx]
  linarith

end UnifiedTheory.Audit.WilsonTangentTraces
