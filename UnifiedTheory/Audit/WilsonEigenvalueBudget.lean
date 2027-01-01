/-
Scalar part of WILSON_EIGENVALUE_BUDGET. The transfer, spin integrals,
moments and outward rounding checks are hypotheses outside this module.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonEigenvalueBudget

theorem shared_edge (l s t c w : ℝ) :
    (l+s+t)^2 + c/3*(3*l+3*s-t)^2 - w*(2*l+2*s)^2 =
    (1+3*c-4*w)*(l+s)^2 + 2*(1-c)*(l+s)*t + (1+c/3)*t^2 := by ring

theorem scalar_and_vector (l s t : ℝ) :
    2*(2*l+2*s) - (l+s+t) = 3*l+3*s-t := by ring

theorem schur (x y a b c : ℝ) (ha : 0 < a) (hd : b^2 ≤ a*c) :
    0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith [sq_nonneg (a*x+b*y), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]

theorem rung_bound (l s t a b c d r e i j k : ℝ)
    (hd : a < d) (hi : 0 < i) (hp : j^2 ≤ i*k)
    (hx : (d-a)*i=(d-a)*(r+e-a)-a^2)
    (hy : (d-a)*j=(d-a)*(r-e-b)-a*b)
    (hz : (d-a)*k=(d-a)*(r+e-c)-b^2) :
    a*(l+s)^2+2*b*(l+s)*t+c*t^2 ≤ d*l^2+r*(s+t)^2+e*(s-t)^2 := by
  have ht := sub_pos.mpr hd
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_nonneg ht.le (schur s t i j k hi hp),
    sq_nonneg ((d-a)*l-a*s-b*t), congrArg (· * s^2) hx,
    congrArg (· * (2*s*t)) hy, congrArg (· * t^2) hz]

theorem weighted_square (a b u v : ℝ) :
    (a^2+b^2)*(u^2+v^2) - (a*u+b*v)^2 = (a*v-b*u)^2 := by ring

theorem cubic_identity (x y t : ℝ) :
    (1-t)*x^3+t*y^3-((1-t)*x+t*y)^3 =
    t*(1-t)*(x-y)^2*((2-t)*x+(1+t)*y) := by ring

def Good (x y : ℝ) : Prop :=
    0 ≤ x ∧ x^3 ≤ y ∧ 0.31858^3 ≤ y+0.1454*(0.31858-x)

theorem origin : Good 0 0 := by norm_num [Good]
theorem first : Good 0.047062555 0.000177902 := by norm_num [Good]
theorem second : Good 0.067596593 0.000388691 := by norm_num [Good]
theorem third : Good 0.091504849 0.001062520 := by norm_num [Good]
theorem fourth : Good 0.112746630 0.002500707 := by norm_num [Good]
theorem fifth : Good 0.128956393 0.004806677 := by norm_num [Good]
theorem last : Good 0.31858 0.038938926 := by norm_num [Good]

theorem monotone {x y X Y : ℝ} (h : Good X Y) (hx : 0 ≤ x)
    (hX : x ≤ X) (hY : Y ≤ y) : Good x y := by
  obtain ⟨_,hp,hq⟩ := h
  exact ⟨hx,le_trans (pow_le_pow_left₀ hx hX 3) (le_trans hp hY), by linarith⟩

theorem segment {x y X Y : ℝ} (h : Good x y) (k : Good X Y)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Good ((1-t)*x+t*X) ((1-t)*y+t*Y) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ka,kb,kc⟩ := k
  have hh := sub_nonneg.mpr hu
  have hh' : 0 ≤ 2-t := by linarith
  have e : 0 ≤ t*(1-t)*(x-X)^2*((2-t)*x+(1+t)*X) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb hh, mul_le_mul_of_nonneg_left kb ht,
      cubic_identity x X t, e]
  · linarith only [mul_le_mul_of_nonneg_left hc hh, mul_le_mul_of_nonneg_left kc ht]

theorem interpolate {x y z : ℝ} (h : Good x y) (hz : x ≤ z) (hu : z ≤ 0.31858) :
    z^3 ≤ y+0.1454*(z-x) := by
  obtain ⟨hx,hp,hq⟩ := h
  have hz' := le_trans hx hz
  have hl : z^2+z*x+x^2 ≤ 0.31858^2+0.31858*x+x^2 := by
    linarith [pow_le_pow_left₀ hz' hu 2, mul_le_mul_of_nonneg_right hu hx]
  have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hz)
  by_cases he : 0.31858^2+0.31858*x+x^2 ≤ 0.1454
  · linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz)]
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge he))]

theorem per_direction {x y z r : ℝ} (h : Good x y)
    (hz : 0 ≤ z) (hu : z ≤ 0.31858) (hr : 0 ≤ r) (hd : z^2 ≤ z*x+r) :
    (z^2)^2 ≤ z*y+0.1454*r := by
  rcases le_total x z with he|he
  · linarith [mul_le_mul_of_nonneg_left (interpolate h he hu) hz]
  · have k := monotone h hz he (le_refl y)
    linarith [mul_le_mul_of_nonneg_left k.2.1 hz]

theorem sum_charge {ι : Type*} (s : Finset ι) (x y z r : ι → ℝ)
    (h : ∀ i ∈ s, Good (x i) (y i)) (hl : ∀ i ∈ s, 0 ≤ z i)
    (hu : ∀ i ∈ s, z i ≤ 0.31858) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hd : ∀ i ∈ s, (z i)^2 ≤ z i*x i+r i) :
    ∑ i ∈ s, ((z i)^2)^2 ≤ (∑ i ∈ s, z i*y i) + 0.1454*∑ i ∈ s, r i := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => per_direction (h i hi) (hl i hi) (hu i hi)
    (hr i hi) (hd i hi)

theorem raw_bounds :
    (0.01030 : ℝ) < 0.31858^4 ∧
    0.00525*0.191773+0.1454*(0.037443477+0.004532+0.03668/1.67219) < (0.01030 : ℝ) ∧
    0.00525*0.191773+0.1454*(0.037777715+0.004532+0.03612/1.67219) < (0.01030 : ℝ) ∧
    0.00525*0.191773+0.1454*(0.039236529+0.004532+0.03368/1.67219) < (0.01030 : ℝ) := by
  norm_num

theorem flux_bound (b c : ℝ) (hb : 0 ≤ b) (hu : b ≤ 0.045)
    (hv : c ≤ 0.004532/3) :
    (c+b/1.67219)^2 ≤ c^2+0.1454*b/1.67219 := by
  norm_num [div_eq_mul_inv] at *
  nlinarith [mul_le_mul_of_nonneg_right hu hb, mul_le_mul_of_nonneg_right hv hb]

theorem flux_totals :
    0.00525*0.191773+0.1454*(0.037443477+0.04418/1.67219)+0.004532^2/3 < (0.01030 : ℝ) ∧
    0.00525*0.191773+0.1454*(0.037777715+0.04362/1.67219)+0.004532^2/3 < (0.01030 : ℝ) ∧
    0.00525*0.191773+0.1454*(0.039236529+0.04118/1.67219)+0.004532^2/3 < (0.01030 : ℝ) ∧
    0.04030+0.00087455 < (0.04118 : ℝ) := by
  norm_num

end UnifiedTheory.Audit.WilsonEigenvalueBudget
