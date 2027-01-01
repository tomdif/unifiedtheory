/-
Tree counting, extraction of a norm bound from repeated slabs, and tests
on unit states. The marked-face and trace formulas are analytic inputs.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace UnifiedTheory.Audit.WilsonSlabTruncation

def radius : ℝ := 1 / 18 * (18 / 19) ^ 19

def branch : ℕ → ℝ
  | 0 => 0
  | k + 1 => radius * (1 + branch k) ^ 19

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem branch_fixed : radius * (1 + 1 / 18) ^ 19 = 1 / 18 := by
  norm_num [radius]

theorem branch_range (n : ℕ) : 0 ≤ branch n ∧ branch n ≤ 1 / 18 := by
  induction n with
  | zero => norm_num [branch]
  | succ k ih =>
    rw [branch]
    have h : 0 ≤ 1 + branch k := by linarith [ih.1]
    exact ⟨mul_nonneg radius_pos.le (pow_nonneg h _),
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h
        (show 1 + branch k ≤ 1 + 1 / 18 by linarith [ih.2]) 19)
        radius_pos.le).trans_eq branch_fixed⟩

theorem rooted_sum (n : ℕ) :
    radius * (1 + branch n) ^ 20 ≤ 19 / 324 := by
  obtain ⟨hl, hu⟩ := branch_range n
  have h : 0 ≤ 1 + branch n := by linarith
  calc
    _ ≤ radius * (1 + 1 / 18) ^ 20 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (by linarith) _) radius_pos.le
    _ = _ := by norm_num [radius]

/-- Every sufficiently long even power is bounded by a fixed multiple of
    the corresponding power of the proposed norm bound. -/
theorem repeated_bound {x a c : ℝ} (ha : 0 < a) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → x ^ (2 * n) ≤ c * a ^ (2 * n)) :
    x ≤ a := by
  by_contra! hx
  have hr : 1 < x / a := (one_lt_div ha).mpr hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c hr
  have hbig := pow_le_pow_right₀ hr.le (show k ≤ 2 * (k + n₀) by omega)
  have he := hk.trans_le hbig
  rw [div_pow, lt_div_iff₀ (by positivity)] at he
  exact he.not_ge (h (k + n₀) (by omega))

/-- No assumptions on the sign of the bad kernel's eigenvalues. -/
theorem repeated_events {x a c : ℝ} (ha : 0 < a)
    (n₀ : ℕ) (trace prob : ℕ → ℝ)
    (ht : ∀ n ≥ n₀, trace n ≤ c)
    (hp : ∀ n ≥ n₀, 0 ≤ prob n ∧ prob n ≤ a ^ (2 * n))
    (hc : 0 ≤ c)
    (he : ∀ n ≥ n₀, x ^ (2 * n) ≤ trace n * prob n) :
    x ≤ a := by
  apply repeated_bound (c := c) ha n₀
  intro n hn
  exact (he n hn).trans (mul_le_mul (ht n hn) (hp n hn).2 (hp n hn).1 hc)

section States

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_matrix_error {x a b : E} {ε : ℝ} (hx : ‖x‖ = 1)
    (hab : ‖a - b‖ ≤ ε) : |⟪x, a⟫ - ⟪x, b⟫| ≤ ε := by
  rw [← inner_sub_right]
  have h := abs_real_inner_le_norm x (a - b)
  rw [hx, one_mul] at h
  exact h.trans hab

theorem retained_weight {x a b : E} {ε w : ℝ} (hx : ‖x‖ = 1)
    (hab : ‖a - b‖ ≤ ε) (hw : w ≤ ⟪x, a⟫) :
    w - ε ≤ ⟪x, b⟫ := by
  linarith only [hw, (abs_le.mp (unit_matrix_error hx hab)).2]

theorem restricted_exclusion {x a b : E} {ε w : ℝ} (hx : ‖x‖ = 1)
    (hab : ‖a - b‖ ≤ ε) (hlow : w ≤ ⟪x, a⟫) (hsmall : ⟪x, b⟫ < w - ε) :
    False :=
  hsmall.not_ge (retained_weight hx hab hlow)

end States
end UnifiedTheory.Audit.WilsonSlabTruncation
