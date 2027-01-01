/-
Finite reductions for WILSON_SEAM_CONTRAST.md.
The transfer representation and the sphere integrals are separate arguments.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSeamContrast
open Real Finset

theorem opposite_ratio {f g z Z c : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hz : 0 < z) (hZ : 0 < Z) (hc : 0 < c) (a : ℝ) :
    (c^2*f*a/Z)^2/((c^2*f^2/z)*(c*g/Z)^2) = z*(a/g)^2 := by
  field_simp

theorem opposite_short {g z c : ℝ} (hg : 0 < g) (hz : 0 < z)
    (hc : 0 < c) (f : ℝ) :
    (c^2*f^2/z)/(c*g/z)^2 = z*(f/g)^2 := by
  field_simp

theorem diagonal_moment {ι : Type*} (s : Finset ι) (a u : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, u i ≤ 1) {p q : ℕ} (h : p ≤ q) :
    ∑ i ∈ s, a i*(u i)^q ≤ ∑ i ∈ s, a i*(u i)^p := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (hu i hi) (hv i hi) h) (ha i hi)

theorem diagonal_upper {f g z : ℝ} (hg : 0 < g) (hf : g ≤ f) (hz : 0 ≤ z) :
    z ≤ z*(f/g)^2 := by
  apply le_mul_of_one_le_right hz
  exact one_le_pow₀ ((one_le_div hg).mpr hf)

theorem padded_error {f g z : ℝ} (hg : 0 < g) (hf : 0 < f) (hz : 0 < z) :
    Real.log (z*(f/g)^2) - Real.log z = 2*(Real.log f - Real.log g) := by
  rw [Real.log_mul hz.ne' (by positivity), Real.log_pow, Real.log_div hf.ne' hg.ne']
  norm_num

theorem log_chord {a c d t B : ℝ} (ht : 0 ≤ t) (h : c ≤ t*a+(1-t)*d)
    (ha : a-d ≤ 2*B) : 2*(c-d) ≤ 4*B*t := by
  linarith only [h, mul_le_mul_of_nonneg_left ha ht]

theorem integral_difference (xx xy yy : ℝ) :
    2*((yy-xy)-(yy-xx)/2) = xx+yy-2*xy := by ring

theorem double_integral_difference (xx yy uv vv uw : ℝ) :
    2*((yy-xx)/2 + (vv-uv) - (vv-uw)) =
      2*(uw-vv) - (xx-yy) - 2*(uv-vv) := by ring

theorem seam_error {w p q lo hi s c : ℝ} (h : s ≤ w)
    (hp : 2*(c+lo) ≤ p) (hq : q ≤ c+hi) :
    s ≤ w+p-2*q+2*(hi-lo) := by
  linarith only [h,hp,hq]

theorem root_path_loss {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (h : r ≤ 3*b) :
    16*r^5 ≤ 4000*b^5 := by
  linarith only [pow_le_pow_left₀ hr h 5, pow_nonneg hb 5]

theorem log_lower_pow {t a : ℝ} (n : ℕ) (ht : 0 < t) (ha : t^n ≤ a) :
    (n : ℝ)*(1-t⁻¹) ≤ Real.log a := by
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hx
  have hy := Real.log_le_log (pow_pos ht n) ha
  rw [Real.log_pow] at hy
  exact (mul_le_mul_of_nonneg_left (show 1-t⁻¹ ≤ Real.log t by linarith only [hx])
    (Nat.cast_nonneg n)).trans hy

theorem mass_threshold :
    (32 : ℝ)*0.002903 < Real.log 1.097382 := by
  apply lt_of_lt_of_le _ (log_lower_pow (t := (1.00036306 : ℝ)) 256
    (by norm_num) (by norm_num))
  norm_num

theorem stronger_threshold :
    (32 : ℝ)*0.002898 < Real.log 1.09720 := by
  apply lt_of_lt_of_le _ (log_lower_pow (t := (1.00036241 : ℝ)) 256
    (by norm_num) (by norm_num))
  norm_num

end UnifiedTheory.Audit.WilsonSeamContrast
