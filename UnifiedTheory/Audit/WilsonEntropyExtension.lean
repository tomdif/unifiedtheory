/-
Finite parts of WILSON_ENTROPY_EXTENSION.md and WILSON_FINITE_ENTROPY.md.
The operator theory, finite kernel inputs and Arb enclosures remain separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonEntropyExtension

/-- Recenter two one-link conditional means at the joint conditional mean. -/
theorem pair_projection {a b ab joint one pair C : ℝ} (hc : 0 ≤ C)
    (hc' : C ≤ 1) (ha : a ≤ one) (hb : b ≤ one) (hj : joint ≤ pair)
    (hm : ab - joint ≤ C * ((a + b) / 2 - joint)) :
    ab ≤ C * one + (1 - C) * pair := by
  linarith [mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hc')]

/-- Four diagonal and twelve ordered cross contributions. -/
theorem residual_average {diag cross one pair : ℝ} (hd : diag ≤ 4 * one)
    (hx : cross ≤ 12 * ((199 / 1000) * one + (801 / 1000) * pair))
    (ho : one ≤ 346 / 1000) (hp : pair ≤ 121 / 1000) :
    (diag + cross) / 16 < 212 / 1000 := by
  linarith

/-- The comparison of the tilted numerator with its own normalizer. -/
theorem joint_character_bound {num den m err tail : ℝ} (hd : 0 < den)
    (hn : num - m * den ≤ err + 3 * tail) (ht : err + 3 * tail < 0) :
    1 + num / den < 1 + m := by
  apply add_lt_add_right
  exact (div_lt_iff₀ hd).mpr (by linarith)

/-- Combining the two moment comparisons at the next integer clock. -/
theorem clock_change {s w small large old middle late : ℝ} (hw : 0 ≤ w)
    (hs : s * old - middle ≤ small) (hl : large ≤ s * w * old - late) :
    large - w * small ≤ w * middle - late := by
  linarith [mul_le_mul_of_nonneg_left hs hw]

/-- One step of the tail with a reserve for all future enlargements. -/
theorem reserve_step {t a b g : ℝ} (ht : 1 < t)
    (ha : g + (3003 / 1000) / (t - 1) ≤ a / t)
    (hb : a / t - (3003 / 1000) / t ^ 2 ≤ b / (t + 1)) :
    g + (3003 / 1000) / t ≤ b / (t + 1) := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t - 1 := by linarith
  have h : (3003 / 1000 : ℝ) / t + (3003 / 1000) / t ^ 2 ≤ (3003 / 1000) / (t - 1) := by
    field_simp
    linarith
  linarith

/-- The hypothesis on the new rate is needed only while z(t) ≥ 15.
The induction verifies that condition for every integer t ≥ 120. -/
theorem infinite_tail (z : ℕ → ℝ) (g : ℝ) (hg : 1 / 10 ≤ g)
    (start : g + (3003 / 1000) / 119 ≤ z 120 / 120)
    (step : ∀ j : ℕ, 120 ≤ j → 15 ≤ z j →
      z j / j - (3003 / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 120 ≤ n) :
    g + (3003 / 1000) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at start ⊢; exact start
  | succ j hj ih =>
    have hj' : (120 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (3 : ℝ) / j ≤ (3003 / 1000 : ℝ) / ((j : ℝ) - 1) := by
      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]
      linarith
    have h : (1 / 10 : ℝ) * j + 3 ≤ z j := by
      have h' : (1 / 10 : ℝ) + 3 / j ≤ z j / j := by linarith
      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne'] at h'
      exact h'
    have hr := reserve_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hr

/-- Transport the old cost through j enlargements and one more pressure drop. -/
theorem shape_step {u v E R U : ℝ} (h : R ≤ u * E + (u - 1) * U)
    (hv : 0 ≤ v) : v * R + (v - 1) * U ≤ v * u * E + (v * u - 1) * U := by
  linarith [mul_le_mul_of_nonneg_left h hv]

/-- Endpoint tangents bound the cost between two bare coefficients. -/
theorem coupling_cover {x a b w p q fa fb ga gb f g M : ℝ}
    (hx : x = a + w * (b - a)) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hf : f ≤ (1 - w) * fa + w * fb)
    (hl : ga + p * (x - a) ≤ g) (hr : gb + q * (x - b) ≤ g)
    (ha : fa - ga ≤ M) (hb : fb - gb ≤ M) (h : 0 ≤ (b - a) * (q - p)) :
    f - g ≤ M + (b - a) * (q - p) / 4 := by
  subst x
  have h1 := sub_nonneg.mpr hw'
  linarith [mul_le_mul_of_nonneg_left hl h1, mul_le_mul_of_nonneg_left hr hw,
    mul_le_mul_of_nonneg_left ha h1, mul_le_mul_of_nonneg_left hb hw,
    mul_nonneg h (sq_nonneg (w - 1 / 2))]

end UnifiedTheory.Audit.WilsonEntropyExtension
