/-
Finite inequalities in WILSON_ENTROPY_SEED.md. The limiting pressures,
entropy comparison, interval arithmetic and transfer inputs are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonEntropySeed

theorem entropy_balance {r G ht hx h0 hshort hlong slope deriv : ℝ}
    (hr : 0 ≤ r) (hs : hshort ≤ ht) (hl : h0 ≤ hlong)
    (heq : -slope * deriv = 4 * G - r * ht - 3 * r * hx + 4 * h0) :
    3 * r * hx - (4 * G - r * hshort + 4 * hlong) ≤ slope * deriv := by
  linarith [mul_le_mul_of_nonneg_left hs hr]

/-- The second shape still has a normalization term at the middle clock. -/
theorem second_shape {r a R y₀ y₁ y₂ early F P₀ P₁ P₂ : ℝ}
    (hr : 0 < r) (h₀ : P₀ - P₁ ≤ y₀) (h₁ : r * (P₁ - P₂) ≤ y₁)
    (hF : R + y₀ ≤ F) (he : early - a * y₂ ≤ r * (P₀ + R - P₂)) :
    early ≤ r * F + y₁ + a * y₂ := by
  linarith [mul_le_mul_of_nonneg_left h₀ hr.le, mul_le_mul_of_nonneg_left hF hr.le]

theorem third_clock {r u early late cost : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) (hl : 0 ≤ late)
    (h : cost ≤ r * (early - (u / r) * late)) : cost / r ≤ early := by
  rw [div_le_iff₀ hr, mul_comm early]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr.le)

/-- Extrapolate log convexity of the excited sum from two one-sided data. -/
theorem log_interpolation {a u r X Y Z lo hi : ℝ}
    (ha : a < u) (hu : u < r) (hx : X ≤ hi) (hy : lo ≤ Y)
    (h : (r - a) * Y ≤ (r - u) * X + (u - a) * Z) :
    lo + ((r - u) * (lo - hi)) / (u - a) ≤ Z := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr ha)]
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (ha.trans hu).le)]

theorem dyadic_step {old next : ℝ} (h : next ≤ (70 * old) ^ 2) :
    4900 * next ≤ (4900 * old) ^ 2 := by
  linarith

theorem dyadic_power (u : ℕ → ℝ) (hn : ∀ j, 0 ≤ u j)
    (h : ∀ j, u (j + 1) ≤ (70 * u j) ^ 2) (j : ℕ) :
    4900 * u j ≤ (4900 * u 0) ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (dyadic_step (h j)).trans
      (pow_le_pow_left₀ (by have := hn j; positivity) ih 2)

theorem cube_cost {q k c p R G d : ℝ} (hk : 0 < k)
    (hR : G ≤ R) (h : c * (1 - q ^ 4 / k ^ 4) ≤ p - R / k ^ 4) (hd : k ^ 4 * p ≤ d) :
    G + (k ^ 4 - q ^ 4) * c ≤ d := by
  have hpos : 0 < k ^ 4 := by positivity
  field_simp at h
  linarith

theorem projected_purity {long short err : ℝ} (hl : -(36 * (2 * err)) ≤ long)
    (hs : short ≤ 36 * err) : -(144 * err) ≤ long - 2 * short := by
  linarith

theorem projected_cubes {small big err : ℝ} (hs : small ≤ 36 * err)
    (hb : -(36 * (16 * err)) ≤ big) : 16 * small - big ≤ 1152 * err := by
  linarith

/-- All diagonal entries lie in the band, so its quadratic loss is
minimized by the thermal mean. The off-diagonal term is unchanged. -/
theorem band_center {ι : Type*} (s : Finset ι) (w A B : ι → ℝ) (m t off : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∑ i ∈ s, w i * (A i - m * B i) * B i = 0) :
    off + ∑ i ∈ s, w i * (A i - m * B i) ^ 2 ≤
      off + ∑ i ∈ s, w i * (A i - t * B i) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, w i * ((m-t) * B i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have he : ∑ i ∈ s, w i * (A i - t * B i) ^ 2 =
      (∑ i ∈ s, w i * (A i - m * B i) ^ 2) +
      2 * (m - t) * (∑ i ∈ s, w i * (A i - m * B i) * B i) +
      ∑ i ∈ s, w i * ((m - t) * B i) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, hm]
  linarith

/-- After recentering at the Perron entry, only excited columns remain. -/
theorem excited_columns {ι : Type*} (s : Finset ι) (w col : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, col i ≤ 4)
    {mass Z tail : ℝ} (hz : 1 ≤ Z) (hm : 0 ≤ mass)
    (he : Z * mass ≤ ∑ i ∈ s, w i * col i) (ht : ∑ i ∈ s, w i ≤ tail) :
    mass ≤ 4 * tail := by
  have h : ∑ i ∈ s, w i * col i ≤ ∑ i ∈ s, w i * 4 :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
  rw [← sum_mul] at h
  linarith [mul_le_mul_of_nonneg_right hz hm]

/-- Shorter-period second moments can be used for unbounded readings. -/
theorem shorter_period {a b t : ℝ} :
    (a + b * t) ^ 2 ≤ (1 + t ^ 2) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (t*a-b)]

end UnifiedTheory.Audit.WilsonEntropySeed
