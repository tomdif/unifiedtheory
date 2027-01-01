/-
Finite inequalities in WILSON_LINE_GAP.md. The one-link convolution,
path couplings, compact spectral argument and limiting forms are analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonLineGap

/-- Finite partial series gives exp(3) > 20. -/
theorem exponential_partial :
    (20 : ℝ) < 1 + 3 + 3^2/2 + 3^3/6 + 3^4/24 + 3^5/120 +
      3^6/720 + 3^7/5040 + 3^8/40320 := by norm_num

theorem character_tail :
    (1 + 1/20 : ℝ) / (1 - 1/20)^3 - 1 < 9/40 := by norm_num

/-- Chord bound for a normalized likelihood ratio with endpoints u,v.
    h is the square root of an upper bound on v/u. -/
theorem likelihood (u v h : ℝ) (hu1 : u ≤ 1)
    (hv : 1 ≤ v) (huv : u < v) (hh : 1 ≤ h) (hr : v ≤ h ^ 2 * u) :
    (1 - u) * (v - 1) / (v - u) ≤ (h - 1) / (h + 1) := by
  rw [div_le_div_iff₀ (by linarith : 0 < v - u) (by linarith : 0 < h + 1)]
  by_cases ht : 0 ≤ 2 - (h + 1) * u
  · have h1 := mul_nonneg ht (sub_nonneg.mpr hr)
    have h2 := mul_nonneg (show 0 ≤ h + 1 by linarith) (sq_nonneg (h * u - 1))
    linarith
  · have h1 := mul_nonneg (show 0 ≤ (h + 1) * u - 2 by linarith) (sub_nonneg.mpr hv)
    have h2 := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu1)
    linarith

noncomputable def tilt (d z : ℝ) := (d + z) / (1 + d * z)

/-- Increasing the convolution deviation or the interior tilt increases the bound. -/
theorem tilt_bound (d z D Z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hdD : d ≤ D) (hzZ : z ≤ Z) (hD : D ≤ 1) (hZ : Z ≤ 1) :
    tilt d z ≤ tilt D Z := by
  have hd' : 0 ≤ D := hd.trans hdD
  have hz' : 0 ≤ Z := hz.trans hzZ
  unfold tilt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a := mul_nonneg (sub_nonneg.mpr hdD)
    (sub_nonneg.mpr (show z * Z ≤ 1 from
      (mul_le_mul_of_nonneg_left hZ hz).trans (by linarith)))
  have b := mul_nonneg (sub_nonneg.mpr hzZ)
    (sub_nonneg.mpr (show d * D ≤ 1 from
      (mul_le_mul_of_nonneg_left hD hd).trans (by linarith)))
  linarith

theorem wide_tilt : tilt (9/40) (4*(3/112)) ≤ 13/40 := by
  norm_num [tilt]

theorem fast_tilt : tilt (9/40) (4*(1/56)) ≤ 3/10 := by
  norm_num [tilt]

/-- Convexity step after summing the chord on each length-q interval. -/
theorem trapezoid (a b q : ℝ) (hab : a ≤ b) :
    (q + 1) / 2 * a + (q - 1) / 2 * b ≤ q * ((a + b) / 2) := by
  linarith

noncomputable def row (u r L : ℝ) :=
  12 * u * ((1 + L) / 2) * (1 / (1 - r * L) + 1 / (L - r))

theorem wide_row :
    row (3/112) (13/40) (5/4) = 19683/19684 ∧
    row (3/112) (13/40) (5/4) < 1 := by norm_num [row]

theorem fast_row :
    row (1/56) (3/10) 2 = 135/136 ∧
    row (1/56) (3/10) 2 < 1 := by norm_num [row]

/-- Close the comparison at a link maximizing weighted expected disagreement. -/
theorem close_line (D B c : ℝ) (hc : c < 1) (h : D ≤ B + c * D) :
    D ≤ B / (1 - c) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - c)]
  linarith

theorem isotropic_escape (b q : ℝ) (hb : 1 ≤ b) (hq : 2 * b ≤ q) :
    3/112 < b * q := by
  nlinarith

end UnifiedTheory.Audit.WilsonLineGap
