/-
Finite estimates in WILSON_BRIDGE_PATHS.md. The two-slice Wilson
disintegration, Fourier and operator identities are external inputs.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonBridgePaths

/-- The reciprocal chord used in the conditional density iteration. -/
theorem reciprocal_chord {w d : ℝ} (lo : -d ≤ w) (hi : w ≤ d)
    (small : d < 1) : 1 / (1 + w) ≤ (1 - w) / (1 - d ^ 2) := by
  have hp : 0 < 1 + w := by linarith
  have hq : 0 < 1 - d ^ 2 := by
    nlinarith [mul_pos (show 0 < 1-d by linarith) (show 0 < 1+d by linarith)]
  rw [div_le_div_iff₀ hp hq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ d+w by linarith)]

/-- Recover the variance fraction from the conditional estimate. -/
theorem variance_fraction {a signal total : ℝ} (ha : a < 1)
    (h : signal ≤ a / (1 - a) * (total - signal)) :
    signal ≤ a * total := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ha)] at h
  linarith

theorem product_loss (m : ℕ) {x : ℝ} (hu : x ≤ 1) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

/-- A slow eigenvector keeps a quarter of its variance after conditioning. -/
theorem conditional_floor {a l : ℝ} (ha : a ≤ 1 / 8) (hl : 1 / 2 ≤ l) :
    1 / 4 ≤ l - a / l := by
  have hp : 0 < l := by linarith
  have h : a / l ≤ 1 / 4 := by rw [div_le_iff₀ hp]; linarith
  linarith

def tail (x : ℝ) := (1 + x) / (1 - x) ^ 3 - 1

theorem tail_bounds {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1 / 100) :
    0 ≤ tail x ∧ tail x ≤ 5 * x := by
  have he : 0 < (1 - x) ^ 3 := pow_pos (by linarith) _
  have hd : (99 / 100 : ℝ) ^ 3 ≤ (1 - x) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hl : (1 - x) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ 1 - x by linarith)
      (show 1 - x ≤ 1 by linarith) 3
  unfold tail
  constructor
  · rw [sub_nonneg, le_div_iff₀ he]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ he]
    have hb : 0 ≤ (3 - x) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hd hx]

theorem path_rate :
    (80 / 83 : ℝ) ^ 2048 ≤ 2 / 10 ^ 33 := by
  have h : (80 / 83 : ℝ) ^ 128 ≤ 9 / 1000 := by norm_num
  rw [show 2048 = 128 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 16).trans (by norm_num)

theorem exp_two : Real.exp 2 < 8 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

/-- A certified bound for b = 4, n = 8192, spacing = 2048 and threshold = 1.
Use the already proved linear bound instead of expanding 804520128 powers. -/
theorem numerical_upper {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (80 / 83 : ℝ) ^ 2048) :
    Real.exp 2 * (804520128 * (tail x) ^ 2) < 1 / 10 ^ 54 := by
  have hb := h.trans path_rate
  have hd := tail_bounds hx (hb.trans (by norm_num))
  have hu : tail x ≤ 10 / 10 ^ 33 := by linarith [hd.2]
  have hq := pow_le_pow_left₀ hd.1 hu 2
  exact lt_of_le_of_lt (mul_le_mul exp_two.le
    (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity) (by norm_num)) (by norm_num)

end UnifiedTheory.Audit.WilsonBridgePaths
