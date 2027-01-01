/-
  Finite steps for WILSON_SHORT_BOX_GAUSSIAN.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShortBoxGaussian
open Real Finset


theorem good_intersection {a b c p : ℝ} (ha : p ≤ a)
    (hb : b ≤ p / 2) (hc : a-b ≤ c) : p / 2 ≤ c := by linarith

theorem curl_error (L r : ℝ) :
    L^4*(L*r)^2 + 2*L^3*(L^2*r)*(L*r) + L^2*(L^2*r)^2 =
      4*L^6*r^2 := by ring

theorem price_squares {x y u d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ u) (hd : |x-y| ≤ d) :
    |x^2/2-y^2/2| ≤ d*u/2 := by
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), sq_sub_sq,
    abs_mul, abs_of_nonneg (add_nonneg hx hy), mul_comm d]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  exact mul_le_mul hu hd (abs_nonneg _) ((add_nonneg hx hy).trans hu)

theorem chart_volume (v : ℕ) : 3*(4*v+1) = 3*v+(9*v+3) := by omega

theorem determinant_exponents (p V : ℝ) :
    (3/2)*(p-V) - (9/2)*p = -3*p-(3/2)*V := by ring

theorem precision_exponents (v : ℝ) :
    9*(v-1)/2+6 = (9*v+3)/2 := by ring

theorem frequency_ratio {r : ℝ} (hle : r < 1) :
    (1-r^2)^2 / ((1-r)^2)^2 = ((1+r)/(1-r))^2 := by
  have hh : 0 < 1-r := by linarith
  field_simp
  ring

theorem ratio_deviation {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hh : c ≤ 1-r) :
    (1+r)/(1-r) - 1 ≤ 2*r/c := by
  have h : 0 < 1-r := by linarith
  rw [div_sub_one h.ne']
  have he : 1+r-(1-r) = 2*r := by ring
  rw [he]
  exact div_le_div_of_nonneg_left (by positivity) hc hh

theorem gaussian_cancellation {a v p q f e r : ℝ}
    (ha : |a - (v*f - 3*p)| ≤ e) (hb : |r - (2*v*f - 3*q)| ≤ e) :
    |(2*a-r)-3*(q-2*p)| ≤ 3*e := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem comparison_clock {a l m F G H U : ℝ}
    (h : 2*F ≤ (m/a)*G) (hh : (m/a)*G-H ≤ (m/a-1)*U)
    (h2 : l = 2*F-H) : l ≤ (m/a-1)*U := by
  linarith only [h,hh,h2]

theorem scale_cost (u v : ℝ) (hu : 0 < u) :
    (u^12*v)*u^6*(1/u^6)^3 = v := by
  field_simp

end UnifiedTheory.Audit.WilsonShortBoxGaussian
