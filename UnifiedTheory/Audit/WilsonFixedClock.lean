/-
Finite pieces of WILSON_FIXED_CLOCK.md.
This does not assume or establish a Wilson pressure rate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonFixedClock

section Midpoint
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

def filterAt (w : I → ℝ) (a : I → G) (f : G → ℝ) (p : G) : ℝ :=
  ∑ i, w i * f (p + a i + a i)

def midpoint (f : G → ℝ) (r : G) : ℝ := ∑ p, f (p+r) * f (p-r)

theorem shift_pair (f : G → ℝ) (x y : G) :
    ∑ p, f (p+x+x) * f (p+y+y) = midpoint f (x-y) := by
  unfold midpoint
  convert (Equiv.sum_comp (Equiv.addRight (x+y))
    (fun p => f (p+(x-y)) * f (p-(x-y)))) using 1
  refine sum_congr rfl ?_
  intro p _
  change _ = f (p+(x+y)+(x-y)) * f (p+(x+y)-(x-y))
  congr 2 <;> abel

/-- Any real stencil and any number of coordinates, using their product group. -/
theorem sum_of_squares (w : I → ℝ) (a : I → G) (f : G → ℝ) :
    ∑ p, filterAt w a f p ^ 2 =
    ∑ i, ∑ j, w i * w j * midpoint f (a i - a j) := by
  simp only [filterAt, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← shift_pair, mul_sum]
  refine sum_congr rfl ?_
  intro p _
  ring

theorem point_cost (w : I → ℝ) (a : I → G) (f : G → ℝ) (p : G) :
    filterAt w a f p ^ 2 ≤
    ∑ i, ∑ j, w i * w j * midpoint f (a i - a j) := by
  rw [← sum_of_squares]
  exact single_le_sum (f := fun x => filterAt w a f x ^ 2)
    (fun x _ => sq_nonneg _) (mem_univ p)

end Midpoint

section Bounds
variable {I : Type*} [Fintype I]

/-- Append a node b and its weight c. The rescaled old weights v obey
    (b - x_i) v_i = b w_i. Cancelling the new constant term then
    increases the order of vanishing by one. -/
theorem append_node (w v x : I → ℝ) (b c : ℝ) (n : ℕ)
    (hprior : ∀ k < n, ∑ i, w i * x i ^ k = 0)
    (hscale : ∀ i, (b - x i) * v i = b * w i)
    (hzero : (∑ i, v i) + c = 0) :
    ∀ k ≤ n, (∑ i, v i * x i ^ k) + c * b ^ k = 0 := by
  intro k
  induction k with
  | zero => intro _; simpa using hzero
  | succ k ih =>
    intro hk
    have old := hprior k hk
    have prev := ih (Nat.le_of_succ_le hk)
    have term (i : I) :
        v i * x i ^ (k+1) = b * (v i * x i ^ k) - b * (w i * x i ^ k) := by
      rw [pow_succ]
      linear_combination -(x i ^ k) * hscale i
    simp_rw [term, sum_sub_distrib, ← mul_sum, old, pow_succ]
    linear_combination b * prev

/-- The nonzero nodes have total absolute weight at most three.
    The constant term is one and the full normalization is four. -/
theorem surviving_multiplier (w z : I → ℝ) (hw : ∑ i, |w i| ≤ 3)
    (hz : ∀ i, |z i| ≤ 1 / 6) :
    (1:ℝ)/8 ≤ (1 + ∑ i, w i * z i) / 4 := by
  have h : |∑ i, w i * z i| ≤ 3 * (1 / 6 : ℝ) := by
    calc
      _ ≤ ∑ i, |w i * z i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * (1 / 6 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw (by norm_num)
  linarith [(abs_le.mp h).1]

omit [Fintype I] in
theorem band_lower (s : Finset I) (mass heat stencil : I → ℝ) (t : ℝ)
    (hm : ∀ i, 0 ≤ mass i) (ht : 0 ≤ t) (hh : ∀ i ∈ s, t ≤ heat i)
    (hs : ∀ i ∈ s, 1 / 8 ≤ stencil i) :
    (t / 64) * ∑ i ∈ s, mass i ≤ ∑ i ∈ s, mass i * heat i * stencil i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have ha : 1 / 64 ≤ stencil i ^ 2 := by nlinarith [hs i hi]
  rw [show t / 64 * mass i = mass i * t * (1 / 64) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hh i hi) (hm i)) ha
    (by norm_num) (mul_nonneg (hm i) (ht.trans (hh i hi)))

/-- Pay the loss in a single clock step per physical volume. -/
theorem volume_cost {x err j M V step c : ℝ} (hm : 0 < M) (hv : 0 < V)
    (hs : 0 ≤ step) (hj : 0 ≤ j) (hgrid : V ≤ c * M)
    (h : x ^ 2 ≤ err + 2 * step * j / M) :
    x ^ 2 ≤ err + 2 * step * c * (j / V) := by
  apply h.trans
  apply add_le_add_right
  rw [← mul_div_assoc, div_le_div_iff₀ hm hv]
  convert mul_le_mul_of_nonneg_left hgrid
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs) hj) using 1
  ring

end Bounds
end UnifiedTheory.Audit.WilsonFixedClock
