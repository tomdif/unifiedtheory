/-
Scalar steps of WILSON_PATH_SIGN.md and WILSON_TOTAL_GRADIENT.md.
The orbit continuation, Haar identities and transfer estimates are analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonPathSign

theorem alternating_pair {g g' j j' : ℝ} (h : g' = -g) :
    g * j + g' * j' = g * (j - j') := by rw [h]; ring

theorem endpoint_cost {t h : ℝ} (hh : 0 ≤ h) :
    h * t * (1 - t) ≤ h / 4 := by
  nlinarith [mul_nonneg hh (sq_nonneg (t - 1 / 2))]

theorem orbit_cost {a b c d : ℝ} :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem contour_gain {u r : ℝ} (hu : 0 ≤ u) (hr : r ≤ 32 / 31) :
    -u / 18 + r * u / 36 ≤ -u / 38 := by
  linarith [mul_le_mul_of_nonneg_right hr hu]

theorem band_projection {p q g r e : ℝ} (he : 0 < e)
    (hp : e * p ≤ q) (hq : q ≤ r * g) :
    p ≤ r * g / e := by
  apply (le_div_iff₀ he).mpr
  linarith

theorem midpoint_identity (a b f : ℝ) :
    (f - (a + b) / 2) ^ 2 = ((f - a) ^ 2 + (f - b) ^ 2) / 2 - (a - b) ^ 2 / 4 := by ring

theorem sphere_cost {s v q : ℝ} (hv : 0 ≤ v)
    (hq : v + s ^ 2 = q) :
    3 * v + (3 * s ^ 2 - v) ≤ 3 * q := by linarith

theorem gradient_constant {t d n b : ℝ}
    (h : t ^ 2 ≤ b ^ 2 / 4 * (8 * n * (3 + 18 * b) * d) * (d / 2)) :
    t ^ 2 ≤ b ^ 2 * n * (3 + 18 * b) * d ^ 2 := by
  convert h using 1
  ring

end UnifiedTheory.Audit.WilsonPathSign
