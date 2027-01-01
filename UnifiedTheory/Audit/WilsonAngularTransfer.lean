/-
Finite algebra used in WILSON_ANGULAR_TRANSFER.md.
The conditional expectation identities, analytic comparisons, computer
enclosures and propagation in volume are separate arguments.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonAngularTransfer

theorem radial_split {z w b s y : ℝ} (hs : 0 < s) (hb : b * s = z - 3 * w - 1/4) :
    w + (z - 4 * w) * y / s =
      1/4 + b * y + (w - 1/4) * (s - y) / s := by
  field_simp
  linarith only [congrArg (fun r : ℝ => r * y) hb]

theorem radial_slack {s y w : ℝ} (hs : 0 < s) (hy : y ≤ s)
    (hw : 1/4 + s / 48 ≤ w) :
    (s - y) / 48 ≤ (w - 1/4) * (s - y) / s := by
  rw [le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hy)]

/-- Integrated comparison using an upper bound for the axial
    component and a lower bound for the orthogonal component. -/
theorem conditional_ratio {n d r u v a b y t : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a - r * b) (hu : u ≤ y) (hv : t ≤ v)
    (localBound : n - r * d ≤ (a - r * b) * u - r / 4 - r * v / 48)
    (budget : a * y ≤ r * (1/4 + b * y + t / 48)) :
    n ≤ r * d := by
  linarith only [localBound, budget, mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_left hv hr]

theorem centering {n d μ r : ℝ} (h : n ≤ r * d) (hr : r ≤ 1) :
    n - μ ^ 2 ≤ r * (d - μ ^ 2) := by
  linarith only [h, mul_le_mul_of_nonneg_right hr (sq_nonneg μ)]

/-- The two orders of a commuting pair give a diagonal charge. -/
theorem paired {a b x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ≤ a * y) (k : z ≤ b * x) :
    2 * z ≤ a * x + b * y := by
  by_contra! bad
  have hz : 0 < z := by
    linarith only [bad, mul_nonneg ha hx, mul_nonneg hb hy]
  have d := mul_lt_mul_of_pos_right bad hz
  have f := mul_lt_mul_of_pos_left bad (show 0 < a * x + b * y by
    by_contra! h0
    have fx : a * x = 0 := by linarith only [h0, mul_nonneg ha hx, mul_nonneg hb hy]
    rcases mul_eq_zero.mp fx with e | e
    · rw [e, zero_mul] at h
      linarith
    · rw [e, mul_zero] at k
      linarith)
  have g := mul_le_mul h k hz.le (mul_nonneg ha hy)
  linarith only [d, f, g, sq_nonneg (a*x - b*y)]

theorem spectral_shift {h d g : ℝ} (lo : g ≤ h) (hi : h ≤ 4) (hd : 4 ≤ d) :
    ((4 - h) * (d - g)) ^ 2 ≤ ((4 - g) * (d - h)) ^ 2 := by
  have e : (4 - h) * (d - g) ≤ (4 - g) * (d - h) := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hd)]
  have nn : 0 ≤ (4 - h) * (d - g) :=
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (lo.trans (hi.trans hd)))
  simpa only [pow_two] using mul_le_mul e e nn (nn.trans e)

theorem shifted_square (x m t y : ℝ) :
    (m * x)^2 - 2 * m * x * y + t * y = (m * x)^2 + (t - 2 * m * x) * y := by
  ring

theorem positive_part {t y r : ℝ} (hy : 0 ≤ y) (hr : y ≤ r) :
    t * y ≤ max t 0 * r :=
  mul_le_mul (le_max_left _ _) hr hy (le_max_right _ _)

theorem repeated_use {k : ℝ} (first : k = 1 ∨ 2 ≤ k) :
    2 * (k - 1) ≤ k * (k - 1) := by
  rcases first with h|h
  · rw [h]
    norm_num
  · exact mul_le_mul_of_nonneg_right h (by linarith)

/-- Summing the affine bound over the support uses ordered marks. -/
theorem support_cost {m n v a b d j C E : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hj : j ≤ C) (he : 2 * (n - m) ≤ E)
    (bound : n * v ≤ m * n * a + m * b * j + m * (n - m) * d) :
    v / m ≤ a + (b * C + d * E / 2) / n := by
  field_simp
  linarith only [bound, mul_le_mul_of_nonneg_left hj (mul_nonneg hm.le hb),
    mul_le_mul_of_nonneg_left he (mul_nonneg hm.le hd)]

/-- An exponential majorant after the chosen last exact degree. -/
theorem after_cut {n l h c v : ℝ}
    (hl : h ≤ l) (hn : l ≤ n) (slope : 1 ≤ (l - h) * c)
    (expo : 1 + c * (n - l) ≤ v) :
    n ≤ h + (l - h) * v := by
  linarith only [mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left expo (sub_nonneg.mpr hl)]

theorem vacuum_case {h v d : ℝ} (hd : d ≤ h) (hv : 0 ≤ v) :
    0 ≤ h + v - d := by linarith

theorem mixture_powers {q r y : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) (hy : 0 ≤ y) :
    q ^ 4 * y ≤ r ^ 2 * (q ^ 2 * y) := by
  have z : q ^ 2 ≤ r ^ 2 := by
    simpa only [pow_two] using mul_le_mul hr hr hq (hq.trans hr)
  linarith only [mul_le_mul_of_nonneg_right z (mul_nonneg (sq_nonneg q) hy)]

def fourth (x : ℝ) : ℝ :=
  (x * 12264018 ^ 3 + 3 * 11702611 * 8215959 ^ 3 +
     3 * 6409631 * 6125286 ^ 3 + 5102727 * 4286636 ^ 3) / 109551078 ^ 4

theorem endpoint_sum : fourth 55177424 ≤ 87529 / 10^8 := by
  norm_num [fourth]

theorem interval_sum : fourth 71018698 ≤ 107816 / 10^8 := by
  norm_num [fourth]

end UnifiedTheory.Audit.WilsonAngularTransfer

