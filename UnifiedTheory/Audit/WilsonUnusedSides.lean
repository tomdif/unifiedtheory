/-
Scalar comparisons for WILSON_UNUSED_SIDES.
The integration, tensor product expansion and census are separate.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
open UnifiedTheory.Audit.WilsonMagneticHexagons Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonUnusedSides

theorem fourth (t h : ℝ) (hh : 0 ≤ h) (ht : t^2 ≤ 1) :
    t^4 * h ≤ (h+(4*t^2-1)*h)/4 := by
  have h0 : t^4 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)]
  linarith [mul_le_mul_of_nonneg_right h0 hh]

theorem adjoint_budget {p g s x : ℝ} (hp : p ≤ s) (hg : g ≤ 3*x) :
    (p+g)/4 ≤ (s+3*x)/4 := by linarith

theorem coefficient_sum {ι : Type*} (S : Finset ι) (w b v : ι → ℝ)
    (h : ∀ i ∈ S, |w i| ≤ b i) (g : ∀ i ∈ S, |v i| ≤ 1) :
    |∑ i ∈ S, w i*v i| ≤ ∑ i ∈ S, b i := by
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (g i hi)) (h i hi)

theorem adjoint_product {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem mixed_count :
    1+4*9+6*9^2+4*9^3+9^4=10000 ∧ (1+3+3)^4=2401 := by decide

theorem row_0 : 2970038*126135+251937*184658+319266*317237+385334*1000001 ≤
    7196799*126135 := by decide

theorem row_1 : 4016049*126135+475158*184658+489436*317237+579368*1000001 ≤
    7196799*184658 := by decide

theorem row_2 : 6946506*126135+651481*184658+925352*317237+993034*1000001 ≤
    7196799*317237 := by decide

theorem row_3 : 20227379*126135+1607784*184658+2218749*317237+3644662*1000001 ≤
    7196799*1000001 := by decide

theorem caps :
    (0.0122325625:ℝ) < 0.012791*0.97796^2 ∧
    (0.0007196800:ℝ) < 0.000753*0.97796^2 ∧
    (0.0008408271:ℝ) < 0.000880*0.97796^2 ∧
    (0.0007376823:ℝ) < 0.000772*0.97796^2 ∧
    (0.0005184367:ℝ) < 0.000543*0.97796^2 ∧
    (0.0003040596:ℝ) < 0.000318*0.97796^2 ∧
    (0.0001530884:ℝ) < 0.000161*0.97796^2 ∧
    (0.0000675549:ℝ) < 0.000071*0.97796^2 := by norm_num

theorem vertex_0 : Valid 0.13725 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.13725 0.0180895130 0.0000066001 := by norm_num [Valid]

theorem vertex_2 : Valid 0.13725 0.0201170086 0.0000081543 := by norm_num [Valid]

theorem vertex_3 : Valid 0.13725 0.0223288134 0.0000136033 := by norm_num [Valid]

theorem vertex_4 : Valid 0.13725 0.0406228134 0.0000670949 := by norm_num [Valid]

theorem vertex_5 : Valid 0.13725 0.0428698589 0.0000798422 := by norm_num [Valid]

theorem vertex_6 : Valid 0.13725 0.0750198589 0.0004308237 := by norm_num [Valid]

theorem vertex_7 : Valid 0.13725 0.0768029456 0.0004532388 := by norm_num [Valid]

theorem vertex_8 : Valid 0.13725 0.0861529456 0.0006396965 := by norm_num [Valid]

theorem vertex_9 : Valid 0.13725 0.0873953075 0.0006712014 := by norm_num [Valid]

theorem vertex_10 : Valid 0.13725 0.0880785988 0.0007084194 := by norm_num [Valid]

theorem vertex_11 : Valid 0.13725 0.0884093191 0.0007459347 := by norm_num [Valid]

theorem vertex_12 : Valid 0.13725 0.3185800001 0.0352715368 := by norm_num [Valid]

theorem aggregation :
    (0.025425:ℝ)+0.007968=0.033393 ∧
    (0.00231:ℝ)+0.001098+0.001384=0.004792 ∧
    (0.01094:ℝ)/1.67219 > 0.00654 := by norm_num

theorem price :
    (0.000516:ℝ)*0.191773+0.002924*0.034859+(0.13725-0.002924)*0.007890+
    0.010917*0.04667+(0.13725-0.010917)*0.005960+
    0.019942*0.012044+(0.13725-0.019942)*0.002065+
    0.13725*(0.00146+0.003352+0.007614+0.033393+(0.01094+0.000876)/1.67219)+
    3*(0.003045/3)^2+2*(0.003045/3)*0.004792+0.004792^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonUnusedSides
