/-
Mixed staple product bounds. The conditional integrations, enumeration and
interval bounds are external to the finite implications below.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
open UnifiedTheory.Audit.WilsonMagneticHexagons
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonStapleProducts

theorem charge (a b s t : ℝ) (ha : 0 ≤ a) (hs : s ≤ 9) (ht : t ≤ 1) :
    (a+b*s)*t ≤ a+b*s-(a/9+b)*s*(1-t) := by
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hs)) (sub_nonneg.mpr ht)
  linarith

theorem four (a b s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : 0 ≤ s) (hs : s ≤ 9) (ht : t^2 ≤ 1) :
    (a+b*s)*t^4 ≤ a+b*s-(a/9+b)*s*(1-t^2) := by
  have h1 : t^4 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)]
  exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (charge a b s (t^2) ha hs ht)

theorem combine {x y s d : ℝ} (h : x ≤ y - d*s)
    {a b : ℝ} (ha : 0 ≤ a-d) (hb : y ≤ a*s + b) {S : ℝ} (hs : s ≤ S) :
    x ≤ (a-d)*S + b := by linarith [mul_le_mul_of_nonneg_left hs ha]

theorem leads {r s f g l : ℝ} (h : r ≤ s) (ha : l ≤ f) :
    f*r + g*s ≤ l*r+(f+g-l)*s := by
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

theorem signs :
    (0:ℝ) ≤ 0.04970+3*0.0364-3*0.39451*(0.0364+0.04970/9) ∧
    (0:ℝ) ≤ 3*0.01229-3*0.39451*0.01229 := by norm_num

theorem row_0 : 7170841*64485+792357*100498+1071640*191171+1678786*1000001 ≤
    37616910*64485 := by decide

theorem row_1 : 10498503*64485+1388812*100498+1697226*191171+2639364*1000001 ≤
    37616910*100498 := by decide

theorem row_2 : 20270923*64485+2432541*100498+3209329*191171+5026080*1000001 ≤
    37616910*191171 := by decide

theorem row_3 : 82302881*64485+7197550*100498+10789075*191171+29523719*1000001 ≤
    37616910*1000001 := by decide

theorem caps :
    (0.0190510545:ℝ) < 0.01992*0.97796^2 ∧
    (0.0037616911:ℝ) < 0.003934*0.97796^2 ∧
    (0.0041488358:ℝ) < 0.004338*0.97796^2 ∧
    (0.0034366912:ℝ) < 0.003594*0.97796^2 ∧
    (0.0022808856:ℝ) < 0.002385*0.97796^2 := by norm_num

theorem vertex_0 : Valid 0.14998 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.14998 0.0207820001 0.0000099130 := by norm_num [Valid]

theorem vertex_2 : Valid 0.14998 0.0472863072 0.0001057481 := by norm_num [Valid]

theorem vertex_3 : Valid 0.14998 0.0549848589 0.0001814540 := by norm_num [Valid]

theorem vertex_4 : Valid 0.14998 0.0871348589 0.0006616142 := by norm_num [Valid]

theorem vertex_5 : Valid 0.14998 0.0962465191 0.0009120556 := by norm_num [Valid]

theorem vertex_6 : Valid 0.14998 0.1055965191 0.0011775395 := by norm_num [Valid]

theorem vertex_7 : Valid 0.14998 0.1145262048 0.0017308430 := by norm_num [Valid]

theorem vertex_8 : Valid 0.14998 0.1206463216 0.0026487818 := by norm_num [Valid]

theorem vertex_9 : Valid 0.14998 0.3185800001 0.0343181704 := by norm_num [Valid]

theorem price :
    (0.004811:ℝ)*0.191773+0.000477*0.039705+(0.14998-0.000477)*0.009019+
    0.014935*0.04667+(0.14998-0.014935)*0.005960+
    0.028394*0.012044+(0.14998-0.028394)*0.002065+
    0.14998*(0.00146+0.003352+0.007614+(0.04414+0.000876)/1.67219)+
    3*(0.003045/3)^2+2*(0.003045/3)*0.00231+0.00231^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonStapleProducts

