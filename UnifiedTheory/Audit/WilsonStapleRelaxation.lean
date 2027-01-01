/-
Finite inequalities in WILSON_STAPLE_RELAXATION.md.
The Wilson measure, disintegration and gradient comparison are analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Audit.WilsonStapleRelaxation

theorem acceleration :
    1 + 3 * 5 * (1 / 3 : ℝ) ^ 2 = 8 / 3 := by norm_num

theorem rotation_gain (x : ℝ) :
    (3 * x / 8) * x - (4 / 3) * (3 * x / 8) ^ 2 = 3 / 16 * x ^ 2 := by
  ring

theorem tangent_estimate {norm interaction R : ℝ}
    (h : 0 ≤ norm - 4 / 3 * interaction + 4 / 9 * R) :
    -(3 / 16) * norm ≤ -(1 / 4) * interaction + R / 12 := by
  linarith

theorem chord_square (l d R : ℝ) :
    l ^ 2 - 2 * l * R / 4 + d * l * R / 16 =
      l ^ 2 - (1 / 2 - d / 16) * l * R := by ring

theorem average_chord (s d : ℝ) :
    (1 - s) * (s * d) + s * ((1 - s) * d) = 2 * s * (1 - s) * d := by
  ring

theorem weighted_root {a b : ℝ} (x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x + b * y) ^ 2 ≤ (a + b) * (a * x ^ 2 + b * y ^ 2) := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem averaged_radical (d : ℝ) :
    1 - (1 / 2 - d / 16) * (d / 2) = 1 - d / 4 + d ^ 2 / 32 := by ring

theorem chord_max {d : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2) :
    d ^ 2 * (1 - d / 4 + d ^ 2 / 32) ≤ 5 / 2 := by
  have h3 : 0 ≤ d ^ 3 - 6 * d ^ 2 + 20 * d + 40 := by
    nlinarith [pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.mpr h2)]
  linarith [mul_nonneg (sub_nonneg.mpr h2) h3]

theorem endpoint_rounding {x : ℝ} (hx : x ^ 2 ≤ 5 / 2) :
    x + 1 / 6 < 7 / 4 := by
  nlinarith [sq_nonneg (x - 19 / 12)]

theorem path_budget {s d x : ℝ} (hx : 0 ≤ x) (hx' : x ^ 2 ≤ 5 / 2) (hd : d ^ 2 ≤ 4) :
    s * (1 - s) * (4 * x + d ^ 2 / 6) < 7 / 4 := by
  have h : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h' : 0 ≤ 4 * x + d ^ 2 / 6 := by nlinarith [sq_nonneg d]
  linarith [mul_le_mul_of_nonneg_right h h', endpoint_rounding hx']

theorem sweep_loss {S D A : ℝ} (hs : 0 ≤ S) (hd : 0 ≤ D) (h : A ^ 2 ≤ D * S) :
    2 * A - D ≤ S := by
  by_contra! hh
  have hpos : 0 < (2 * A - D - S) * (2 * A + D + S) :=
    mul_pos (by linarith) (by linarith)
  linarith [sq_nonneg (D - S)]

end UnifiedTheory.Audit.WilsonStapleRelaxation
