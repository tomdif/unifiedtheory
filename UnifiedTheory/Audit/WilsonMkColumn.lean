/-
Finite response argument in WILSON_MK_COLUMN.md and scalar window bounds.
The gauge reductions, analytic kernel inputs and numerical witnesses are external.
-/
import UnifiedTheory.Audit.WilsonStarGap
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMkColumn

open Finset Filter Real

/-- Total boundary influence after n iterations of the comparison matrix. -/
def accumulated {ι κ : Type*} [Fintype ι] (P : ι → ι → ℝ) (Q : ι → κ → ℝ) :
    ℕ → ι → κ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun i j => Q i j + ∑ k, P i k * accumulated P Q n k j

theorem response_nonneg {ι κ : Type*} [Fintype ι] {P : ι → ι → ℝ} {Q : ι → κ → ℝ}
    (hp : ∀ i k, 0 ≤ P i k) (hq : ∀ i j, 0 ≤ Q i j)
    (n : ℕ) (i : ι) (j : κ) : 0 ≤ accumulated P Q n i j := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [accumulated]
    exact add_nonneg (hq i j) (sum_nonneg fun k _ => mul_nonneg (hp i k) (ih k))

/-- A single supersolution pays for all visits to the boundary. -/
theorem response_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → ι → ℝ} {Q : ι → κ → ℝ} {v : ι → ℝ} {w : κ → ℝ}
    (hp : ∀ i k, 0 ≤ P i k) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, (∑ j, Q i j * w j) + (∑ k, P i k * v k) ≤ v i)
    (n : ℕ) (i : ι) : ∑ j, accumulated P Q n i j * w j ≤ v i := by
  induction n generalizing i with
  | zero => simpa [accumulated] using hv i
  | succ n ih =>
    simp only [accumulated, add_mul, sum_add_distrib, sum_mul]
    rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
    apply le_trans _ (h i)
    refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih k) (hp i k)

/-- The same budget passes to any entrywise limit on finite sets. -/
theorem limiting_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → ι → ℝ} {Q : ι → κ → ℝ} {v : ι → ℝ} {w : κ → ℝ}
    {R : ι → κ → ℝ}
    (hp : ∀ i k, 0 ≤ P i k) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, (∑ j, Q i j * w j) + (∑ k, P i k * v k) ≤ v i)
    (hlim : ∀ i j, Tendsto (fun n => accumulated P Q n i j) atTop (nhds (R i j)))
    (i : ι) : ∑ j, R i j * w j ≤ v i := by
  have ht : Tendsto (fun n => ∑ j, accumulated P Q n i j * w j) atTop
      (nhds (∑ j, R i j * w j)) :=
    tendsto_finset_sum _ fun j _ => (hlim i j).mul_const (w j)
  exact le_of_tendsto ht (Eventually.of_forall fun n => response_budget hp hv h n i)

/-- Bound on a pair of links after independent gauge fixing on a common tree. -/
theorem tree_budget {V : ℝ} (hv : 1000 < V) :
    2 * (1 - (V - 1) / (3 * V)) < 1334 / 1000 := by
  have hp : 0 < V := by linarith
  field_simp
  linarith

/-- Combine the two response rows for one output link. -/
theorem paired_rows {ι : Type*} [Fintype ι] {A B : ι → ℝ} {D : ι → ι → ℝ}
    {u v c : ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ B j)
    (hd : ∀ i j, D i j ≤ c) (hc : 0 ≤ c)
    (hu : ∑ i, A i ≤ u) (hv : ∑ j, B j ≤ v) :
    (∑ i, ∑ j, A i * B j * D i j) ≤ u * v * c := by
  calc
    _ ≤ ∑ i, ∑ j, A i * B j * c :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (ha i) (hb j))
    _ = (∑ i, A i) * (∑ j, B j) * c := by simp only [← sum_mul, ← mul_sum]
    _ ≤ _ := by
      have hA := sum_nonneg (s := univ) fun i _ => ha i
      have hB := sum_nonneg (s := univ) fun j _ => hb j
      exact mul_le_mul_of_nonneg_right (mul_le_mul hu hv hB (hA.trans hu)) hc

theorem two_sides {p r : ℝ} (h : p * (r + 1 / r) < 2)
    (x y : ℝ) (hxy : 0 < x + y) :
    p / 2 * ((x / r + y * r) + (x * r + y / r)) < x + y := by
  have h' := mul_lt_mul_of_pos_right h hxy
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

theorem finite_price :
    (3 : ℝ) * (1334 / 1000) * (502 / 1000) * (431 / 1000) * 81920 ^ 3 *
      (590 / 10 ^ 10) * (170 / 10 ^ 10) < 48 / 100 := by norm_num

theorem six_changes {a b : ℝ} (ha : |a| ≤ 48 / 100) (hb : |b| < 12 / 1000) :
    |a - b| < 492 / 1000 := by
  calc
    _ ≤ |a| + |b| := abs_sub _ _
    _ < _ := by linarith

/-- The antisymmetrized terminal cost for an odd, unit-bounded score. -/
theorem odd_budget {η : ℝ} (he : 0 ≤ η) (h : η ≤ 7014 / 10000000) :
    η + η ^ 2 / 2 < 702 / 1000000 := by
  nlinarith [mul_self_le_mul_self he h]

theorem five_changes {a b : ℝ} (ha : a - b ≤ 622 / 10000) (hb : |b| < 702 / 1000000) :
    a < 62902 / 1000000 := by linarith [(abs_lt.mp hb).2]

/-- One positive resolvent in the angular estimate for the six neighbors. -/
theorem slope_remainder {r d t z : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (h : 13 * d ≤ 5 * r) (ht : -1 ≤ t) (hz : -1 ≤ z) :
    1 / (r + d * z) ≤ 1 / (r + d * t) - d / (r + d * t) ^ 2 * (z - t) +
      (5 / 8) * d / (r + d * t) ^ 2 * (z - t) ^ 2 := by
  have h₁ : 0 < r + d * t := by nlinarith
  have h₂ : 0 < r + d * z := by nlinarith
  have h₃ : 0 ≤ 5 * (r + d * z) - 8 * d := by nlinarith
  field_simp
  linarith only [mul_nonneg (mul_nonneg hd h₃) (sq_nonneg (z - t))]

/-- The quadratic loss from the angular derivative, after Cauchy–Schwarz. -/
theorem angular_cost {a t u v S : ℝ} (ht : 0 < t) (hv : v ^ 2 ≤ 12 * S) :
    a / 2 * v * u - t / 2 * u ^ 2 ≤ 3 * a ^ 2 * S / (2 * t) := by
  field_simp
  linarith only [sq_nonneg (2 * t * u - a * v),
    mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

end UnifiedTheory.Audit.WilsonMkColumn
