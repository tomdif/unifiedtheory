/-
  Scalar and geometric deductions for WILSON_STAPLE_SIGN.md.
  The Wilson conditional law and the probabilistic estimates are inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonStapleSign
open Finset Real

theorem count_design (m n N h : ℝ) :
    (m-2)*3*n + 3*N + 6*4*N + 3*2*h = 3*(m-2)*n + 27*N + 6*h := by ring

theorem residual_density {j d t K m : ℝ}
    (hd : 4*(m+8) < d) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hj : j = d*t) (hk : 2*K ≤ j) :
    t/2 ≤ (j-K)/(d-4*(m+8)) := by
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  nlinarith only [hj,hk,ht,mul_nonneg hm ht]

theorem squared_weight {c N : ℝ} (hc : 0 < c) (hn : 0 < N) (H D : ℝ) :
    2*H*D ≤ c*N*D^2 + H^2/(c*N) := by
  have hp : 0 < c*N := mul_pos hc hn
  field_simp
  nlinarith only [sq_nonneg (c*N*D-H)]

theorem weighted_bad {x z q Z B p : ℝ} (hz : 0 < z)
    (hp : 0 ≤ p) (he : x*z = q)
    (hs : q^2 ≤ Z*p) (hn : Z ≤ B*z^2) : x^2 ≤ B*p := by
  apply (mul_le_mul_iff_left₀ (pow_pos hz 2)).mp
  calc
    x^2*z^2 = q^2 := by rw [← he,mul_pow]
    _ ≤ Z*p := hs
    _ ≤ (B*z^2)*p := mul_le_mul_of_nonneg_right hn hp
    _ = B*p*z^2 := by ring

theorem score {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) (p h : ℝ) :
    p/(2+x) - (h-p)/(2-x) = (2*(2*p-h)-h*x)/(4-x^2) := by
  have hp : 0 < 2+x := by linarith
  have hm : 0 < 2-x := by linarith
  have hd : 0 < 4-x^2 := by nlinarith only [mul_pos hp hm]
  field_simp
  ring

theorem score_error (x p h v : ℝ) :
    2*(2*p-h)-h*x - (h*v/2)*(4-x^2) =
    4*(p-h*(1+v)/2)-h*x+h*v*x^2/2 := by ring

theorem curvature {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1)
    {p h : ℝ} (hp : 0 ≤ p) (hu' : p ≤ h) :
    0 ≤ p/(2+x)^2 + (h-p)/(2-x)^2 ∧ p/(2+x)^2 + (h-p)/(2-x)^2 ≤ h := by
  have a : 1 ≤ (2+x)^2 := by nlinarith
  have b : 1 ≤ (2-x)^2 := by nlinarith
  have c := sub_nonneg.mpr hu'
  constructor
  · positivity
  · have e := div_le_div_of_nonneg_left hp zero_lt_one a
    have f := div_le_div_of_nonneg_left c zero_lt_one b
    linarith

theorem cap_identity (u v : ℝ) : u*v = (u^2 + v^2 - (u-v)^2)/2 := by ring

theorem radial_cancel (a b g s t r : ℝ) :
    (b*t+g)*s-(b*s+a)*t + (b*r)*s - (b*s)*r = g*s-a*t := by ring

/-- One imaginary coordinate of (b S + g) * conjugate S. -/
theorem imaginary_component (b w x y z a u v k : ℝ) :
    -(b*w+a)*x + (b*x+u)*w - (b*y+v)*z + (b*z+k)*y =
      -a*x+u*w-v*z+k*y := by ring

theorem scale_displacement {b h A S g : ℝ}
    (hA : 0 < A) (hh : 0 < h) :
    (2*b/h) * (g*S/A) = (b*S/A)*(2*g/h) := by
  field_simp

theorem transported_dot (s t x y z u v w : ℝ) (hs : s^2 = 1) (ht : t^2 = 1) :
    x*((s*t)^2*u) + y*((s*t)^2*v) + z*((s*t)^2*w) = x*u+y*v+z*w := by
  rw [mul_pow,hs,ht]
  ring

theorem read_sign {x y : ℝ} (h : x^2+y^2=1) (s : ℝ) :
    x*(s*x)+y*(s*y) = s := by
  linear_combination s * h

theorem clip_sign {a x : ℝ} (ha : -1 ≤ a) (hb : a ≤ 1) :
    |a - max (-1) (min 1 x)| ≤ |a-x| := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    rw [abs_of_nonpos (by linarith : a-1 ≤ 0),abs_of_nonpos (by linarith : a-x ≤ 0)]
    linarith
  · rw [min_eq_right h]
    rcases le_total (-1) x with k | k
    · rw [max_eq_right k]
    · rw [max_eq_left k,abs_of_nonneg (by linarith : 0 ≤ a- -1),
          abs_of_nonneg (by linarith : 0 ≤ a-x)]
      linarith

theorem centered_loss {v m e w δ : ℝ}
    (h₁ : 1-δ ≤ v) (h₂ : |m| ≤ δ) (h₃ : e ≤ δ)
    (hp : v-m^2-e ≤ w) : 1-2*δ-δ^2 ≤ w := by
  have h := pow_le_pow_left₀ (abs_nonneg m) h₂ 2
  rw [sq_abs] at h
  linarith

theorem rayleigh_scale {m w δ : ℝ} (hm : 0 ≤ m) (hw : 1-δ ≤ w) :
    (1-δ)*m ≤ (Real.sqrt m)^2*w := by
  rw [Real.sq_sqrt hm,mul_comm (1-δ)]
  exact mul_le_mul_of_nonneg_left hw hm

theorem exponent_window {a η : ℝ} (ha : 0 < a)
    (he : 0 < η) (hw : η*(4+a) < a) :
    -a < 4-(1-η)*(4+a) ∧ 4-(1-η)*(4+a) < 0 := by
  constructor
  · nlinarith only [he,mul_pos he ha]
  · linarith

theorem union_floor {p q r s : ℝ} (h : 2*q ≤ p)
    (hg : p-q ≤ r) (hs : 2*s ≤ p) : s ≤ r := by linarith

theorem log_powers (l : ℝ) : l^12*l = l^13 ∧ (l^2)^2*l^2 = l^6 ∧
    (l^2*l^3)^2=l^10 := by
  refine ⟨?_,?_,?_⟩ <;> ring

end UnifiedTheory.Audit.WilsonStapleSign
