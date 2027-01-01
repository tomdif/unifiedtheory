/-
  Scalar and finite-sum steps in WILSON_CYCLIC_SIGN_TEST.md.
  The Wilson probability estimate, reconstruction and limits are inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonCyclicSignTest
open Real Finset

theorem posterior_overlap_sq {p z u v d : ℝ} (h : z*d=p*u) (g : (1-z)*d=(1-p)*v) :
    4*z*(1-z)*d^2 = 4*p*(1-p)*u*v := by
  calc
    _ = 4*(z*d)*((1-z)*d) := by ring
    _ = _ := by rw [h,g]; ring

theorem affinity_sq {x y u v r s a : ℝ} (hx : x^2=(1+u)*(1+v))
    (hy : y^2=(1-u)*(1-v)) (hxy : x*y=r*s) (ha : 2*a=x+y) :
    2*a^2=1+u*v+r*s := by
  linear_combination hx/2 + hy/2 + hxy + (2*a+x+y)/2*ha

theorem chord {u v r s a : ℝ} (hr : r^2=1-u^2) (hs : s^2=1-v^2)
    (ha : 2*a^2=1+u*v+r*s) :
    4*(1-a^2)=(u-v)^2+(r-s)^2 := by
  linear_combination -hr - hs - 2*ha

theorem other_chord {u v r s a : ℝ} (hr : r^2=1-u^2) (hs : s^2=1-v^2)
    (ha : 2*a^2=1+u*v+r*s) :
    a^2*(u-v)^2=(1-a^2)*(r+s)^2 := by
  linear_combination (a^2-1+s^2)*hr + (a^2-u^2)*hs + (1-u*v+r*s)*ha

theorem affinity_lower {u v r s a : ℝ} (h : 4*(1-a^2)=(u-v)^2+(r-s)^2) :
    (u-v)^2/8 ≤ 1-a := by
  linarith only [h,sq_nonneg (r-s),sq_nonneg (1-a)]

theorem affinity_upper {u v r s a k : ℝ} (h : a^2*(u-v)^2=(1-a^2)*(r+s)^2)
    (ha : 0 < a) (hb : a ≤ 1) (hc : 4*k ≤ (r+s)^2) :
    k*(1-a) ≤ (u-v)^2/8 := by
  have h1 : 2*a^2 ≤ 1+a := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (r+s)))
  have h3 := mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb))
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  linarith only [h,h2,h3]

theorem cost_window {w a k x : ℝ} (hw : 0 ≤ w) (h : k*(1-a) ≤ x)
    (g : x ≤ 1-a) : k*(w*(1-a)) ≤ w*x ∧ w*x ≤ w*(1-a) := by
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hw
  · exact mul_le_mul_of_nonneg_left g hw

theorem loss_sum {n : ℕ} {f c : ℕ → ℝ} (h : ∀ i, c i=f i-f (i+1)) :
    ∑ i ∈ range n, c i = f 0-f n := by
  simp only [h]
  rw [Finset.sum_range_sub']

theorem transfer_deficit {f g h d e c t : ℝ} (hi : 1-f ≤ e) (hs : g-h ≤ d)
    (hl : c=f-g) (hu : c ≤ t) : 1-h ≤ t+e+d := by linarith

theorem stopped_cost {x paid future clipped p l : ℝ} (h : x=paid+future)
    (hp : paid ≤ clipped) (hf : future ≤ p) (hl : clipped ≤ l) :
    x ≤ clipped+p ∧ x ≤ l+p := by constructor <;> linarith

theorem fixed_tail {x p : ℝ} (h : x ≤ 1/4+p) (hp : p ≤ 1/30) :
    x ≤ 17/60 ∧ x < 0.2836 := by constructor <;> linarith

theorem merge_fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4+y^4 ≤ (x+y)^4 := by
  have h : 0 ≤ 4*x^3*y+6*x^2*y^2+4*x*y^3 := by positivity
  linarith only [h]

theorem fourth_mono {x y : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ y) :
    x^4+(1-x)^4 ≤ y^4+(1-y)^4 := by
  have h1 : (x-1/2)^2 ≤ (y-1/2)^2 := by nlinarith
  have h2 := mul_self_le_mul_self (sq_nonneg (x-1/2)) h1
  linarith only [h1,h2]

theorem small_fourth {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    x^4 ≤ x/8 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 3) hx
  linarith only [h]

theorem threshold : (1/(1+0.08698):ℝ)^4+(1-1/(1+0.08698):ℝ)^4 < 1-0.2836 := by
  norm_num

theorem excited_trace {z : ℝ} (hz : 0 < z) (h : 1/(1+0.08698) < 1/z) :
    z-1 < 0.08698 := by
  have hc := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 1+0.08698) hz).mp h
  linarith

end UnifiedTheory.Audit.WilsonCyclicSignTest
