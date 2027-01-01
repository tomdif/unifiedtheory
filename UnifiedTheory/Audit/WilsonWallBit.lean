/-
Comparisons used for balanced wall observations. No sampling or physical
reconstruction hypothesis is verified by this module.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonWallBit

/-- The d-step interiors are separated by two s-step connectors. -/
theorem clocks (s h ell : ℕ) :
    let d := ell + 2 * h
    let T := 2 * d + 2 * s
    let w := 2 * s + 4 * h
    T = 2 * ell + w ∧ T + w = 2 * (T - ell) := by
  dsimp
  omega

def defect (F : ℕ → ℝ) (j : ℕ) :=
  F j - 2 * F (j + 1) + F (j + 2)

theorem telescope (F : ℕ → ℝ) (l m : ℕ) :
    ∑ i ∈ range m, defect F (l + i) =
      F l - F (l + 1) + F (l + m + 1) - F (l + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold defect
    simp only [← Nat.add_assoc]
    ring

theorem first_drop (F : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, F m - F (m + 1) ≤ F i - F (i + 1)) :
    (m : ℝ) * (F m - F (m + 1)) ≤ F 0 - F m := by
  have he : ∑ i ∈ range m, (F i - F (i + 1)) = F 0 - F m := by
    clear h
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have hh := sum_le_sum (s := range m)
    (f := fun _ => F m - F (m + 1)) (g := fun i => F i - F (i + 1))
    (fun i hi => h i (mem_range.mp hi))
  rw [he, sum_const, card_range, nsmul_eq_mul] at hh
  exact hh

theorem average_budget (F : ℕ → ℝ) (m k : ℕ)
    (h : ∀ i < m, F m - F (m + 1) ≤ F i - F (i + 1))
    (hfin : F (m + k + 1) ≤ F (m + k)) (hm : 0 ≤ F m) :
    (m : ℝ) * (∑ i ∈ range k, defect F (m + i)) ≤ F 0 := by
  rw [telescope]
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb := mul_le_mul_of_nonneg_left hfin hn
  linarith [first_drop F m h]

/-- The two-cut density ratio squared, multiplied by the reference weight. -/
theorem likelihood_square {u v z w : ℝ} (hu : u ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    (u ^ 2 / z) * (v * z / (u * w)) ^ 2 = v ^ 2 * z / w ^ 2 := by
  field_simp

theorem cap_fraction {N k B C : ℝ} (hb : k * B ≤ C * N) (hp : 0 < B) :
    k ≤ C * N / B :=
  (le_div_iff₀ hp).2 hb

/-- Radial projection to the unit ball. -/
theorem clip_loss {x : ℝ} (hx : 1 ≤ x) : (x - 1) ^ 2 ≤ x ^ 2 - 1 := by
  nlinarith

theorem pair_error {a b c d E : ℝ} (hf : |a - b| ≤ E)
    (hi : |c - d| ≤ E) : |(a - c) - (b - d)| ≤ 2 * E := by
  rw [abs_le] at hf hi ⊢
  constructor <;> linarith

theorem predicted_bit (p : ℝ) :
    2 * p * (1 - p) = 1 / 2 - 2 * (p - 1 / 2) ^ 2 := by ring

theorem balanced_cost {a b : ℝ} (ha : a = 1 / 2) :
    1 - 2 * (2 * a - 2 * b) = 4 * (b - a ^ 2) := by
  rw [ha]; ring

theorem pad_to_balance {x y v w : ℝ} (h1 : |x - y| ≤ v)
    (h2 : |y - 1 / 2| ≤ w) : |x - 1 / 2| ≤ v + w := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Diagonal majorants work with a mean bound on the diagonal. -/
theorem diagonal_charge {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, z i ≤ 1) :
    ∑ i ∈ s, w i * z i ≤ ∑ i ∈ s, w i := by
  apply sum_le_sum
  intro i hi
  simpa using mul_le_mul_of_nonneg_left (hz i hi) (hw i hi)

theorem residual_pair {x y a : ℝ} :
    2 * a * x * y ≤ |a| * (x ^ 2 + y ^ 2) := by
  rcases le_total a 0 with h|h
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x + y))]
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (x - y))]

end UnifiedTheory.Audit.WilsonWallBit
