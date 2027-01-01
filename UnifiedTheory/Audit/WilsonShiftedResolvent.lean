/-
Algebraic and inductive steps of WILSON_SHIFTED_RESOLVENT.md.
The Wilson projection and analytic operator inequalities are hypotheses.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonShiftedResolvent

theorem shifted_cost {s mu eta excess cut cost : ℝ}
    (hc : cost = 4 * (1 - mu) * eta + excess - cut) :
    s + 4 * (1 - mu) * (eta - s) + excess =
      cost + cut + (1 - 4 * (1 - mu)) * s := by
  rw [hc]
  ring

/-- A secant of the inverse cube is an upper bound between the endpoints. -/
theorem inverse_chord {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : a ≤ x) (hu : x ≤ b) :
    1 / x ^ 3 ≤ (1 / a ^ 3) - ((1 / a ^ 3) - (1 / b ^ 3)) / (b - a) * (x - a) := by
  have hb := ha.trans hab
  have hx := ha.trans_le hl
  have hba := sub_pos.mpr hab
  have h : (1 / a ^ 3) - ((1 / a ^ 3) - (1 / b ^ 3)) / (b - a) * (x - a)
      - 1 / x ^ 3 = (x - a) * (b - x) *
        ((a ^ 2 + a * b + b ^ 2) * x ^ 2 + a * b * (a + b) * x + a ^ 2 * b ^ 2) /
        (a ^ 3 * b ^ 3 * x ^ 3) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hu
  positivity

theorem chord_expectation {a b x f v : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : a ≤ x) (hu : x ≤ b) (hf : f ≤ x)
    (hv : 1 / a ^ 3 - (1 / a ^ 3 - 1 / b ^ 3) / (b - a) * (f - a) ≤ v) :
    1 / x ^ 3 ≤ v := by
  have h : 1 / b ^ 3 ≤ 1 / a ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hab.le 3)
  have h' := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab.le)
  linarith [inverse_chord ha hab hl hu, mul_le_mul_of_nonneg_left hf h']

/-- Removing a constant can only improve a contraction ratio below one. -/
theorem centered_contraction {R E C d : ℝ} (h : R ≤ d * E) (hd : d ≤ 1) (hc : 0 ≤ C) :
    R - C ≤ d * (E - C) := by
  linarith [mul_le_mul_of_nonneg_right hd hc]

theorem layer_pairs {m k pairs : ℝ} (hk : 0 ≤ k) (hs : 2 * k ≤ m)
    (hp : 4 * pairs ≤ k ^ 2) : 2 * pairs ≤ (m / 4) * k := by
  linarith [mul_le_mul_of_nonneg_right hs hk]

theorem missing_pairs {m ordered : ℝ} (h : 4 * ordered ≤ 3 * m ^ 2) :
    m ^ 2 / 4 - m ≤ m * (m - 1) - ordered := by
  linarith

theorem tail_step {t a b g : ℝ} (ht : 1 < t)
    (ha : g + (33 / 10) / (t - 1) ≤ a / t)
    (hb : a / t - (33 / 10) / t ^ 2 ≤ b / (t + 1)) :
    g + (33 / 10) / t ≤ b / (t + 1) := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t - 1 := by linarith
  have h : (33 / 10 : ℝ) / t + (33 / 10) / t ^ 2 ≤ (33 / 10) / (t - 1) := by
    field_simp
    linarith
  linarith

theorem tail_814 (z : ℕ → ℝ)
    (start : 1 / 25 + (33 / 10) / 139 ≤ z 140 / 140)
    (step : ∀ j : ℕ, 140 ≤ j → 6 ≤ z j →
      z j / j - (33 / 10) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 140 ≤ n) :
    1 / 25 + (33 / 10) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at start ⊢; exact start
  | succ j hj ih =>
    have hj' : (140 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (3 : ℝ) / j ≤ (33 / 10 : ℝ) / ((j : ℝ) - 1) := by
      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]
      linarith
    have h : (1 / 25 : ℝ) * j + 3 ≤ z j := by
      have h' : (1 / 25 : ℝ) + 3 / j ≤ z j / j := by linarith
      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne'] at h'
      exact h'
    have hr := tail_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hr

end UnifiedTheory.Audit.WilsonShiftedResolvent
