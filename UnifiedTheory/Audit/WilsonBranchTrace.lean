/-
Arithmetic for the connected circuit calculation.
The vertex integrations and the census are external inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonBranchTrace

theorem multiplicity {a e p t N : ℝ} (ha : 0 < a) (he : 0 < e)
    (h : 216*t*p = 2*a*e*N) : 216*t*p/(2*a*e) = N := by
  apply (div_eq_iff (by positivity : (2:ℝ)*a*e ≠ 0)).mpr
  rw [h]; ring

theorem tours {e f g : ℝ} (he : 0 < e) (h : f = e*g) : f/e = g := by
  rw [h]; field_simp

theorem one_branch : (2:ℝ)^2/6=2/3 ∧ (2:ℝ)^3/24=1/3 ∧
    (2:ℝ)^4/120=2/15 := by norm_num

theorem graph_counts : (648:ℕ)+3888+6480=11016 ∧
    592920+70632=663552 ∧ 629208+27216+648=657072 := by decide

theorem harmonic_pair {a b X Y : ℝ} :
    2*a*b*X*Y ≤ (a*X)^2+(b*Y)^2 := by
  nlinarith only [sq_nonneg (a*X-b*Y)]

theorem angular {x y : ℝ} :
    (1-x)*(1-y)+3*(x*(1-y)+(1-x)*y)+12*x*y = 1+2*x+2*y+7*x*y := by ring

theorem mixture {a b c x y : ℝ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 12)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1) :
    (1-x)*(1-y)+a*x*(1-y)+b*(1-x)*y+c*x*y ≤ 1+2*x+2*y+7*x*y := by
  rw [← angular]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hx (sub_nonneg.mpr hv)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg (sub_nonneg.mpr hu) hy),
    mul_le_mul_of_nonneg_right hc (mul_nonneg hx hy)]

theorem route_max {x y z : ℝ} (hu : y ≤ 1) (hz : z ≤ x) :
    1+2*(x*y)+2*z+7*(x*y)*z ≤ 1+2*x+2*(y*z)+7*x*(y*z) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz)]

theorem squared {x y : ℝ} : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem last_matrix {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : c ≤ d) (hd : 0 ≤ d) (hh : 0 ≤ b) : a*b*c ≤ a*d := by
  calc
    _ ≤ a*b*d := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hh)
    _ ≤ a*d := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hb ha]) hd

theorem new_degree_ten : (127008:ℕ)+3*2592+41472+72576+18144=266976 := by decide

theorem degree_ten : (124416:ℕ)+2592+4*2592+41472+69984+2592+18144=269568 := by decide

theorem sums :
    (10179361687+4912238512+3771330561+2584716910+1304121912:ℕ) = 22751769582 ∧
    (56116175+128549082+245124221+287466713+264853293:ℕ) = 982109484 := by decide

theorem normalized :
    (0.022751769582:ℝ)*1.080704/0.967086 < 0.025425 ∧
    (0.000982109484:ℝ)*1.080704/0.967086 < 0.001098 := by norm_num

theorem flux :
    2*((0.003045:ℝ)/3+0.003408)+0.000454+0.00241/1.67219 < 0.14998 := by norm_num

theorem budget :
    (0.004811:ℝ)*0.191773+0.000477*0.039705+(0.14998-0.000477)*0.009019+
    0.014935*0.04667+(0.14998-0.014935)*0.005960+
    0.028394*0.012044+(0.14998-0.028394)*0.002065+
    0.14998*(0.00146+0.003352+0.007614+0.025425+(0.00153+0.000876)/1.67219)+
    3*(0.003045/3)^2+2*(0.003045/3)*0.003408+0.003408^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonBranchTrace

