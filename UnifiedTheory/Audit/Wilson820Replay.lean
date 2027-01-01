/-
Scalar steps for the revised 41/50 sector estimate.
The spectral comparisons and path bounds are analytic inputs.
-/
import UnifiedTheory.Audit.WilsonEntropyExtension
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.Wilson820Replay

def ratio (N d k h : ℝ) : ℝ := N * h / (d * h + k)

def weight (h : ℝ) : ℝ := (1 - h / 4) ^ 2

def slope (N d k t : ℝ) : ℝ :=
  (1 - t / 4) * (d * t + k) ^ 2 / (2 * N * k)

theorem tangent_identity {N d k t h : ℝ} (hn : 0 < N) (hd : 0 < d)
    (hk : 0 < k) (ht : 0 < t) (hh : 0 < h) :
    (d * h + k) * (weight h - weight t +
      slope N d k t * (ratio N d k h - ratio N d k t)) =
    (h - t) ^ 2 * (d * (h - 8 + 2 * t) + k) / 16 := by
  unfold weight slope ratio
  have ha : 0 < d * h + k := by positivity
  have hb : 0 < d * t + k := by positivity
  field_simp
  ring

/-- The rational lower line on the whole relevant half-line. -/
theorem tangent_bound {N d k t h γ : ℝ} (hn : 0 < N) (hd : 0 < d)
    (hk : 0 < k) (ht : 0 < t) (hg : 0 < γ) (hh : γ ≤ h)
    (hc : 8 - k / d - 2 * t ≤ γ) :
    weight t + slope N d k t * (ratio N d k t - ratio N d k h) ≤ weight h := by
  have hp : 0 < h := hg.trans_le hh
  have hf : 8 - h - 2 * t ≤ k / d := by linarith
  have hm : 0 ≤ d * (h - 8 + 2 * t) + k := by
    have := (le_div_iff₀ hd).mp hf
    linarith
  have hi := tangent_identity hn hd hk ht hp
  have hnn : 0 ≤ weight h - weight t +
      slope N d k t * (ratio N d k h - ratio N d k t) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < d * h + k)
    rw [hi]
    positivity
  linarith

theorem inverse_cubic_tangent {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    1 / u ^ 3 - 3 * (x - u) / u ^ 4 ≤ 1 / x ^ 3 := by
  have hn : 0 ≤ (x - u) ^ 2 * (3 * x ^ 2 + 2 * u * x + u ^ 2) := by
    positivity
  field_simp
  linarith

/-- Checking both endpoints suffices on one linear segment of the envelope. -/
theorem segment {x y u a b p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : u = (1 - p) * x + p * y)
    (hl : 1 / x ^ 3 ≤ a + b * x) (hr : 1 / y ^ 3 ≤ a + b * y) :
    1 / u ^ 3 ≤ a + b * u := by
  have h0 : 0 < u := by
    rcases hp.eq_or_lt with he | hpos
    · rw [← he] at hu
      simpa [hu] using hx
    · rw [hu]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq) hx.le) (mul_pos hpos hy)
  have ha := mul_le_mul_of_nonneg_left ((inverse_cubic_tangent hx h0).trans hl)
    (sub_nonneg.mpr hq)
  have hb := mul_le_mul_of_nonneg_left ((inverse_cubic_tangent hy h0).trans hr) hp
  have hz : (1 - p) * (3 * (x - u) / u ^ 4) + p * (3 * (y - u) / u ^ 4) = 0 := by
    field_simp
    rw [hu]
    ring
  linarith [congrArg (b * ·) hu]

theorem terminal_start {z : ℝ} (hz : 11276062778 / 100000000 ≤ z) :
    (6097553 : ℝ) / 100000000 + (3003 / 1000) / 1799 ≤ z / 1800 := by
  linarith

theorem tail (z : ℕ → ℝ)
    (start : 11276062778 / 100000000 ≤ z 1800)
    (step : ∀ j : ℕ, 1800 ≤ j → 15 ≤ z j →
      z j / j - (3003 / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 1800 ≤ n) :
    (6097553 : ℝ) / 100000000 + (3003 / 1000) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at *; linarith
  | succ j hj ih =>
    have hj' : (1800 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (0 : ℝ) < 3003 / 1000 / ((j : ℝ) - 1) :=
      div_pos (by norm_num) (sub_pos.mpr hj1)
    have hz : (6097553 : ℝ) / 100000000 ≤ z j / j := by linarith
    have hz' := (le_div_iff₀ hj0).mp hz
    have ht := WilsonEntropyExtension.reserve_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ht

theorem extended_start {z : ℝ} (hz : 22861495417 / 100000000 ≤ z) :
    (6266975 : ℝ) / 100000000 + (3003 / 1000) / 3599 ≤ z / 3600 := by
  linarith

theorem extended_tail (z : ℕ → ℝ)
    (start : 22861495417 / 100000000 ≤ z 3600)
    (step : ∀ j : ℕ, 3600 ≤ j → 15 ≤ z j →
      z j / j - (3003 / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 3600 ≤ n) :
    (6266975 : ℝ) / 100000000 + (3003 / 1000) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at *; linarith
  | succ j hj ih =>
    have hj' : (3600 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (0 : ℝ) < 3003 / 1000 / ((j : ℝ) - 1) :=
      div_pos (by norm_num) (sub_pos.mpr hj1)
    have hz : (6266975 : ℝ) / 100000000 ≤ z j / j := by linarith
    have hz' := (le_div_iff₀ hj0).mp hz
    have ht := WilsonEntropyExtension.reserve_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ht

/-- A branch taken before increasing the time already pays for the spatial sides. -/
theorem before_clock {z u t g c : ℝ} (ht : 1 < t) (hc : 0 ≤ c)
    (h : g + c / (t - 1) ≤ z / t) (hu : z - c / t ≤ u) :
    g * t + c ≤ u := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have h1 := (le_div_iff₀ ht0).mp h
  have h2 : c + c / t ≤ c / (t - 1) * t := by
    field_simp
    linarith
  linarith

/-- Optimize the thermal entropy contribution for one energy against an earlier trace. -/
theorem entropy_weight {q : ℝ} (hq : 1 < q) (v : ℝ) :
    (1 + q * v) * Real.exp (-(q - 1) * v) ≤
      q / (q - 1) * Real.exp (-(1 / q)) := by
  have h0 : 0 < q := by linarith
  have hp : 0 < q - 1 := sub_pos.mpr hq
  have h1 : 1 + q * v ≤ q / (q - 1) * Real.exp ((q - 1) * v - 1 / q) := by
    calc
      _ = q / (q - 1) * (((q - 1) * v - 1 / q) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

end UnifiedTheory.Audit.Wilson820Replay
