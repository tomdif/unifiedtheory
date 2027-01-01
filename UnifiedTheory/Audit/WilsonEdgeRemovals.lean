/-
Partial link integration, angular losses and the fixed-coupling arithmetic
for WILSON_EDGE_REMOVALS. The graph and integral estimates are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonEdgeRemovals

theorem linear_factor (a b t : ℝ) (h : b ≤ 3*a) (ht : t ≤ 1) :
    (1+3*t)*(a+b) ≤ 4*(a+t*b) := by
  linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

theorem harmonic (x t : ℝ) (hx : x ≤ 1) (ht : t ≤ 1) :
    (1+3*t)*(1+3*x) ≤ 4*(1+3*t*x) := by
  have hh := linear_factor 1 (3*x) t (by linarith) ht
  linarith

theorem theta_step (x y t : ℝ) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (ht : t ≤ 1) :
    (1+3*t)*(1+2*x+2*y+7*x*y) ≤ 4*(1+2*t*x+2*y+7*t*x*y) := by
  have hp : x*(2+7*y) ≤ 3*(1+2*y) := by
    linarith [mul_le_mul_of_nonneg_right hx1 (show 0 ≤ 2+7*y by positivity)]
  linarith [linear_factor (1+2*y) (x*(2+7*y)) t hp ht]

theorem theta_sup (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    1+2*x+2*y+7*x*y ≤ 12 := by
  linarith [mul_le_mul_of_nonneg_left hy1 hx]

theorem deleted_one (t x y : ℝ) (ht : 0 ≤ t) (hb : (1+3*t)*x ≤ 4*y) :
    x ≤ 4/(1+3*t)*y := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem iterate (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℕ) :
    1+3*t^a ≤ (4/(1+3*t))^b*(1+3*t^(a+b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    refine ih.trans ?_
    rw [pow_succ, mul_assoc, Nat.add_succ, pow_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply deleted_one _ _ _ ht
    have h := harmonic (t^ (a+b)) t (pow_le_one₀ ht ht1) ht1
    linarith

theorem orientation_weight (E A f : ℝ) (hE : 0 < E) (hA : 0 < A) :
    (2*A*E)*(216*f/(2*A*E)) = 216*f := by field_simp

theorem neutral :
    (1.080704:ℝ)/0.967086 *
       ((8542228962818+4113418595252+2689892294271+1667413566808+1304121912000)/10^15)
       < 0.020470 := by norm_num

theorem odd :
    (1.080704:ℝ)/0.967086 *
       ((36575587319+90764087738+155425133563+158963347612+264853293000)/10^15)
       < 0.000790 := by norm_num

theorem slopes :
    (0.00231:ℝ)+0.000790+0.001384 = 0.004484 ∧
    2*((0.003045:ℝ)/3+0.004484)+0.000454+0.033/1.67219 < 0.12831 ∧
    (0.01889:ℝ)*1.67219 < 0.03160 := by norm_num

theorem budget :
    let m : ℝ := 0.12831
    let x : ℝ := 0.003045/3
    0.000549*0.191773+0.006569*0.034859+(m-0.006569)*0.007890+
    0.002349*0.04667+(m-0.002349)*0.005960+
    0.011239*0.012044+(m-0.011239)*0.002065+
    m*(0.00146+0.003352+0.007614+0.020470+0.007968+(0.03160+0.000876)/1.67219)+
    3*x^2+2*x*0.004484+0.004484^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonEdgeRemovals
