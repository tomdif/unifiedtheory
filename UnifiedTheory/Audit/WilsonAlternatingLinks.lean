/-
Finite algebra for WILSON_ALTERNATING_LINKS.md. No integration or compiler
correctness is assumed to be formalized here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonAlternatingLinks

theorem neighbor_young (x y v w : ℝ) (hv : 0 < v) (hw : 0 < w) :
    2*x*y ≤ 2*v*w+(w/v)*(x^2-v^2)+(v/w)*(y^2-w^2) := by
  field_simp
  nlinarith [sq_nonneg (w*x-v*y)]

theorem fixed_neighbor (x v z : ℝ) (hv : 0 < v) (hz : 0 ≤ z) :
    2*z*x ≤ 2*z*v+(z/v)*(x^2-v^2) := by
  field_simp
  nlinarith [mul_nonneg hz (sq_nonneg (x-v))]

-- Cauchy allocation for one step of the square of the sum.
theorem add_square (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp
  nlinarith [sq_nonneg (x*v-y*u)]

theorem linear_allocation (x v c r : ℝ) (hv : 0 < v) :
    c^2 + r + (v+c)*(x^2/v-v) - (x^2-v^2) =
    c^2 + r + (c/v)*(x^2-v^2) := by
  field_simp
  ring

theorem scaled_chord (a f g d : ℝ) (ha : 0 ≤ a)
    (hc : g ≤ (1-5*a/2)+(5*a/2)*f) (hf : f ≤ 1+2*d) :
    g ≤ 1+5*a*d := by
  nlinarith [mul_le_mul_of_nonneg_left hf ha]

theorem start_row (x y d : ℝ) (hy : 0 < y) (hx : x ≤ y+d) :
    x/y ≤ 1+d/y := by
  rw [div_le_iff₀ hy]
  field_simp
  linarith

theorem column_bound {ι : Type*} [Fintype ι] (a w : ι → ℝ) (b c : ℝ)
    (hb : 0 ≤ b) (ha : ∀ i, a i ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ c) :
    ∑ i, a i * w i ≤ b*c := by
  calc
    _ ≤ ∑ i, b * w i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (ha i) (hw i)
    _ = b * (∑ i, w i) := (mul_sum _ _ _).symm
    _ ≤ b*c := mul_le_mul_of_nonneg_left hs hb

theorem alternating_bound (x : ℕ → ℝ) (hx : x 0 ≤ 2/5)
    (hs : ∀ i, x (i+1) ≤ x i / 3) :
    ∀ n, x n ≤ (2/5)*(1/3 : ℝ)^n := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ]
    linarith [hs n]

theorem return_action {ι : Type*} [Fintype ι] (k w v : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (h : ∀ i, w i ≤ a * v i)
    (hk : ∀ i, 0 ≤ k i) (hv : ∑ i, k i * v i ≤ b) :
    ∑ i, k i * w i ≤ a*b := by
  calc
    _ ≤ ∑ i, a * (k i * v i) := sum_le_sum fun i _ => by
      rw [mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (h i) (hk i)
    _ = a * (∑ i, k i * v i) := (mul_sum _ _ _).symm
    _ ≤ a*b := mul_le_mul_of_nonneg_left hv ha

theorem visit_price :
    (2/3:ℝ)*(1024/1000) < 683/1000 ∧
    (105/100:ℝ)^3 * (3/4) < 1 ∧ (105/100:ℝ)*(3/5)<1 := by norm_num

theorem even_rate :
    (4899331028/1000000000:ℝ)*(20355/100000)<998/1000 := by norm_num
theorem five_rate :
    (4860369309/1000000000:ℝ)*(20529/100000)<998/1000 := by norm_num
theorem four_rate :
    (4809326891/1000000000:ℝ)*(20770/100000)<999/1000 := by norm_num

end UnifiedTheory.Audit.WilsonAlternatingLinks
