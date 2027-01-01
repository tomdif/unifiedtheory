/-
Scalar and finite - support steps in WILSON_WINDOW_INFORMATION.md.
The disintegration, Wilson integrals and spectral inputs are separate.
-/
import UnifiedTheory.Audit.WilsonMkColumn

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonWindowInformation

open Real Finset

/-- Remainder after completing the square in the binary experiment. -/
theorem binary_identity (p q r : ℝ) :
    let a := r + 1 / 2
    let b := 3 / 2 - r
    let m := r * p + (1 - r) * q
    let z := r * (1 - r) * (p - q) ^ 2
    8 * m ^ 2 * (a * p ^ 2 + b * q ^ 2) - (2 * m * (a * p + b * q) + z) ^ 2 =
      (p - q) ^ 2 * (r ^ 3 * (4 - r) * p ^ 2 + (1 - r) ^ 3 * (3 + r) * q ^ 2 +
        2 * r * (1 - r) * (2 - r) * (1 + r) * p * q) := by
  dsimp
  ring

theorem binary_channel {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : 0 < r * p + (1 - r) * q) :
    r * (1 - r) * (p - q) ^ 2 / (r * p + (1 - r) * q) ≤
      (r + 1 / 2) * (p - 1) ^ 2 + (3 / 2 - r) * (q - 1) ^ 2 := by
  let a := r + 1 / 2
  let b := 3 / 2 - r
  let m := r * p + (1 - r) * q
  let z := r * (1 - r) * (p - q) ^ 2
  let H := a * p ^ 2 + b * q ^ 2
  have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr'
  have h2 : 0 ≤ 2 - r := by linarith
  have h4 : 0 ≤ 4 - r := by linarith
  have hL : 0 ≤ (p - q) ^ 2 * (r ^ 3 * (4 - r) * p ^ 2 +
      (1 - r) ^ 3 * (3 + r) * q ^ 2 +
      2 * r * (1 - r) * (2 - r) * (1 + r) * p * q) := by positivity
  have hsq : (2 * m * (a * p + b * q) + z) ^ 2 ≤ 8 * m ^ 2 * H := by
    apply sub_nonneg.mp
    exact (binary_identity p q r).symm ▸ hL
  have hh : 0 ≤ H := by
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have ha : 0 ≤ a := by dsimp [a]; positivity
    unfold H
    positivity
  have hm' : 0 < m := hm
  have hle : 2 * m * (a * p + b * q) + z ≤ m * (H + 2) := by
    by_contra! hbad
    have hlt := sq_lt_sq' (by linarith [show 0 < m * (H + 2) by positivity] :
        -(2 * m * (a * p + b * q) + z) < m * (H + 2)) hbad
    linarith only [hlt, hsq, sq_nonneg (m * (H - 2))]
  rw [div_le_iff₀ hm]
  dsimp [H, a, b, m, z] at hle
  linarith only [hle]

/-- The mass constraint on the short arc gives a one - sided information bound. -/
theorem mass_budget {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : ∑ i, y i ≤ ∑ i, x i) :
    0 ≤ ∑ i, x i * log (x i / y i) := by
  have ha : ∑ i, (x i - y i) ≤ ∑ i, x i * log (x i / y i) := by
    apply sum_le_sum
    intro i _
    have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (hy i) (hx i))) (hx i).le
    rw [log_div (hy i).ne' (hx i).ne'] at hu
    rw [log_div (hx i).ne' (hy i).ne']
    rw [mul_sub (x i) (y i / x i) 1, mul_div_cancel₀ _ (hx i).ne'] at hu
    linarith
  rw [sum_sub_distrib] at ha
  exact le_trans (sub_nonneg.mpr h) ha

theorem two_arc_identity {p w q h : ℝ}
    (hp : 0 < p) (hw : 0 < w) (hq : 0 < q) (hh : 0 < h) :
    log (p / q) = 2 * log (p / w) +
       log (p / (q * (p / w) ^ 2 * h)) + log h := by
  simp only [log_div hp.ne' hq.ne', log_div hp.ne' hw.ne',
    log_div hp.ne' (show q * (p / w) ^ 2 * h ≠ 0 by positivity),
    log_mul (show q * (p / w) ^ 2 ≠ 0 by positivity) hh.ne',
    log_mul hq.ne' (show (p / w) ^ 2 ≠ 0 by positivity), log_pow]
  norm_num
  ring

theorem conditional_chain (i a b c d z : ℝ) :
    i = (i - a) + (a - b) + (b - c) + (c - d) + (d - z) + z := by ring

theorem projected_budget {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 7014 / 10 ^ 7) :
    2 * x * log (1 + x) < 984 / 10 ^ 9 := by
  have hu := log_le_sub_one_of_pos (by positivity : 0 < 1 + x)
  have h := mul_le_mul_of_nonneg_left hu hx
  nlinarith [mul_self_le_mul_self hx hm]

theorem full_budget {i z : ℝ} (hi : i - z ≤ 65 / 1000)
    (hz : z < 984 / 10 ^ 9) :
    i < 65001129 / 10 ^ 9 := by linarith

end UnifiedTheory.Audit.WilsonWindowInformation
