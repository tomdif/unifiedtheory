/-
Scalar and incidence checks for WILSON_THERMAL_BOUND.md.
Conditional disintegration, information identities and Haar integration
are analytic inputs to these checks.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonThermalBound

/-- A square in axes i and i+1, with coordinate parities after the offset. -/
theorem one_hidden_edge (x y z : Bool) :
    (if !y && z then 1 else 0) + (if y && z then 1 else 0) +
    (if !z && x then 1 else 0) + (if !z && !x then 1 else 0) = 1 := by
  cases x <;> cases y <;> cases z <;> decide

/-- Vary the two transverse offsets. The third is fixed by even parity. -/
theorem four_colors (y z : Bool) :
    (if !y && z then 1 else 0) + (if y && z then 1 else 0) +
    (if !y && !z then 1 else 0) + (if y && !z then 1 else 0) = 1 := by
  cases y <;> cases z <;> decide

/-- t is the projection length. The Bessel inequality is for two
orthogonal unit vectors in the quaternion representation. -/
theorem projection_bound {t x y : ℝ} (ht : 0 ≤ t)
    (hp : t ^ 2 = 1 - y ^ 2) (hb : x ^ 2 + y ^ 2 ≤ 1) : x ≤ t := by
  by_contra! hh
  nlinarith

/-- Mixed terms from rotating the two interior differences cancel on
averaging the two choices of sign. -/
theorem rotation_loss (D C P M : ℝ) (hd : D ≤ 2) (hc : C ≤ 1) (hp : C ≤ P) :
    2 * (D + C) - (D - C / 2 + 3 * P / 2 + M) ≤ 3 ∨
    2 * (D + C) - (D - C / 2 + 3 * P / 2 - M) ≤ 3 := by
  by_cases hm : 0 ≤ M
  · left
    linarith
  · right
    linarith

/-- The loss of expected exponent per three-tick path is at most
beta times ten single-endpoint losses plus one two-endpoint loss. -/
theorem cap_loss {b t : ℝ} (hb : 0 ≤ b) (hu : t ≤ 1)
    (hc : (1 - t) * (1 + 2 * b) ≤ 1 / 2) :
    b * (10 * (1 - t) + (1 - t ^ 2)) ≤ 3 := by
  have h : 1 - t ^ 2 ≤ 2 * (1 - t) := by nlinarith [sq_nonneg (1 - t)]
  nlinarith [mul_le_mul_of_nonneg_left h hb]

/-- Maximum total variation under a bound on the likelihood-ratio range.
h is the square root of the allowed maximal ratio. -/
theorem likelihood_range {u v h : ℝ} (h1 : u ≤ 1)
    (hv : 1 ≤ v) (hd : u < v) (hh : 1 < h) (hr : v ≤ h ^ 2 * u) :
    (1 - u) * (v - 1) / (v - u) ≤ (h - 1) / (h + 1) := by
  have hp : 0 < v - u := by linarith
  have hq : 0 < h + 1 := by linarith
  rw [div_le_div_iff₀ hp hq]
  by_cases hsmall : 0 ≤ 2 - u * (h + 1)
  · have he := mul_le_mul_of_nonneg_right hr hsmall
    have hs := mul_nonneg hq.le (sq_nonneg (h * u - 1))
    nlinarith only [he, hs]
  · have he := mul_le_mul_of_nonpos_right hv (le_of_not_ge hsmall)
    have hs := mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr h1)
    nlinarith only [he, hs]

/-- Change the middle record of a conditional information identity.
Each argument after base and observed represents a conditional information. -/
theorem conditioning_change {base observed joint x y z w : ℝ}
    (h₁ : joint - base = x - y) (h₂ : observed - joint = z - w) :
    observed - base = x - y + z - w := by linarith

/-- Scalar closure of the three-slab comparison. t = h J(r-2h,1),
e bounds one independent family of hidden paths. -/
theorem slab_sandwich {j jhat raw full t e : ℝ}
    (hl : j - raw ≤ 2 * t + 2 * e)
    (hr : raw - jhat ≤ 4 * e)
    (hu : jhat ≤ full)
    (hf : full - j ≤ 3 * t + 2 * e) :
    j - (2 * t + 6 * e) ≤ jhat ∧ jhat ≤ j + (3 * t + 2 * e) := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonThermalBound
