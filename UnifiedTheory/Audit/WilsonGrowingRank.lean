/-
Finite steps in WILSON_QUANTITATIVE_COVARIANCE.md, WILSON_LOCAL_JACOBIAN.md
and WILSON_GROWING_RANK.md. The analytic estimates enter as hypotheses.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonGrowingRank

theorem box_residual {v r a g e : ℝ} (hr : |r - g| ≤ e) (ha : |a - g| ≤ e)
    (hv : 0 ≤ v + r - 2 * a) :
    g - 3 * e ≤ v ∧ v + r - 2 * a ≤ v - g + 3 * e := by
  obtain ⟨_, h⟩ := abs_le.mp hr
  obtain ⟨h', _⟩ := abs_le.mp ha
  constructor <;> linarith

theorem signed_angle {H h u k v g f e d r : ℝ} (hH : 0 ≤ H)
    (hshift : h - u ≤ H * (v - k)) (hu : u ≤ g + e + d)
    (hv : v ≤ f + e + d) (hk : f - r ≤ k) :
    h ≤ g + e + d + H * (e + d + r) := by
  have h' : v - k ≤ e + d + r := by linarith
  linarith [mul_le_mul_of_nonneg_left h' hH]

theorem residual_entry {x y z e : ℝ} (hx : x ≤ e) (hy : y ≤ e)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (h : z ^ 2 ≤ x * y) : |z| ≤ e := by
  have he := hx'.trans hx
  have hs : z ^ 2 ≤ e ^ 2 := by
    rw [sq e]
    exact h.trans (mul_le_mul hx hy hy' he)
  apply abs_le.mpr
  constructor
  · by_contra! hz
    nlinarith [mul_pos (show 0 < -z - e by linarith) (show 0 < -z + e by linarith)]
  · by_contra! hz
    nlinarith [mul_pos (show 0 < z - e by linarith) (show 0 < z + e by linarith)]

theorem patch_overlap {ι : Type*} (s : Finset ι) (w p : ι → ℝ) {B E : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, p i ≤ E) (he : 0 ≤ E)
    (hB : ∑ i ∈ s, w i ≤ B) : ∑ i ∈ s, w i * p i ≤ B * E := by
  calc
    _ ≤ ∑ i ∈ s, w i * E := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)
    _ ≤ B * E := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hB he

theorem bad_patch_mass {m a u : ℝ} (hu : 0 < u)
    (hp : u ^ 2 * (1 - a) ≤ 297 * m) (hm : m ≤ u ^ 2 / 1188) : 1 / 2 ≤ a := by
  by_contra! h
  nlinarith [mul_pos (sq_pos_of_pos hu) (show 0 < 1 / 2 - a by linarith)]

theorem cutoff_divergence {u v k : ℝ} (hs : u ^ 2 ≤ k * v ^ 2) :
    (u * v) ^ 2 ≤ k * (v ^ 2) ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  nlinarith

theorem smooth_balance {s t d : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) :
    (t * d / s) * (s ^ 3 / t ^ 2) + (s * d ^ 2) / (t * d / s) = 2 * s ^ 2 * d / t := by
  field_simp
  ring

theorem rate_arithmetic :
    (4 * 3 / 20 - 40 * (3 / 20 - 1 / 8) : ℚ) = -2 / 5 ∧
    (4 * 3 / 20 - 7 / 8 : ℚ) = -11 / 40 ∧
    (1 / 16 - 16 / 272 : ℚ) = 1 / 272 ∧
    (16 / 272 / 16 / 29 : ℚ) = 1 / 7888 ∧
    (1 - 32 / 35 / 16 : ℚ) = 33 / 35 ∧
    (1 / 2 + 32 / 35 * (31 / 32 - 31 / 64) : ℚ) = 33 / 35 ∧
    (1 / 16 - 4 / 35 * (31 / 32 - 31 / 64) : ℚ) = 1 / 140 ∧
    (1 / 140 / (33 / 35) / 29 : ℚ) = 1 / 3828 := by norm_num

end UnifiedTheory.Audit.WilsonGrowingRank
