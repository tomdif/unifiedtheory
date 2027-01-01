/-
Finite tail comparison from WILSON_SPIN_RESOLVENT.md, including
monotonicity for a quadratic nonnegative kernel. The spin networks, operator
construction and finite recursion that supplies the inputs are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSpinResolvent

open Finset

def tail (n : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range n, if j ≤ i then x i else 0

def Covered (n : ℕ) (x y : ℕ → ℝ) := ∀ j, tail n x j ≤ tail n y j

theorem total_of_cover {n : ℕ} {x y : ℕ → ℝ} (h : Covered n x y) :
    ∑ i ∈ range n, x i ≤ ∑ i ∈ range n, y i := by
  simpa [tail] using h 0

theorem cover_shift {n : ℕ} {x y : ℕ → ℝ} (h : Covered (n+1) x y) :
    Covered n (fun i => x (i+1)) (fun i => y (i+1)) := by
  intro j
  simpa [tail, sum_range_succ'] using h (j+1)

theorem split_first_weight {n : ℕ} (x f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), x i*f i =
      (∑ i ∈ range (n+1), x i)*f 0 +
        ∑ i ∈ range n, x (i+1)*(f (i+1)-f 0) := by
  rw [sum_range_succ',sum_range_succ']
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Every increasing nonnegative test is controlled by the upper tails. -/
theorem test_of_cover {n : ℕ} {x y f : ℕ → ℝ} (h : Covered n x y)
    (hf : ∀ i, 0 ≤ f i) (hm : Monotone f) :
    ∑ i ∈ range n, x i*f i ≤ ∑ i ∈ range n, y i*f i := by
  induction n generalizing x y f with
  | zero => simp
  | succ n ih =>
    rw [split_first_weight, split_first_weight y]
    refine add_le_add (mul_le_mul_of_nonneg_right (total_of_cover h) (hf 0)) ?_
    apply ih (x := fun i => x (i+1)) (y := fun i => y (i+1))
      (f := fun i => f (i+1)-f 0) (cover_shift h)
    · intro i
      exact sub_nonneg.mpr (hm (Nat.zero_le _))
    · intro i j hij
      exact sub_le_sub (hm (Nat.succ_le_succ hij)) (le_refl _)

theorem prefix_tail {n : ℕ} (x : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range n, if i < j then x i else 0) + tail n x j =
        ∑ i ∈ range n, x i := by
  unfold tail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < j
  · simp [hi, not_le.mpr hi]
  · simp [hi, le_of_not_gt hi]

/-- The last index n contains all sizes beyond the block. -/
theorem down_prefix_cover {n : ℕ} {x y : ℕ → ℝ}
    (h : ∑ i ∈ range (n+1), x i ≤ ∑ i ∈ range (n+1), y i)
    (hp : ∀ i < n, y i ≤ x i) : Covered (n+1) x y := by
  intro j
  by_cases hj : j ≤ n
  · have hb : (∑ i ∈ range (n+1), if i < j then y i else 0) ≤
        ∑ i ∈ range (n+1), if i < j then x i else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i < j
      · simpa [hi] using hp i (lt_of_lt_of_le hi hj)
      · simp [hi]
    linarith only [h,hb,prefix_tail (n:=n+1) x j,prefix_tail (n:=n+1) y j]
  · have h0 (z : ℕ → ℝ) : tail (n+1) z j = 0 := by
      apply sum_eq_zero
      intro i hi
      have : i < j := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) (lt_of_not_ge hj)
      simp [not_le.mpr this]
    rw [h0,h0]

/-- This applies to the kernel evaluated at any fixed tail threshold. -/
theorem quadratic_test {n : ℕ} {x y : ℕ → ℝ} (h : Covered n x y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {K : ℕ → ℕ → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    (hl : ∀ j, Monotone (fun i => K i j)) (hr : ∀ i, Monotone (K i)) :
    (∑ i ∈ range n, x i * ∑ j ∈ range n, x j*K i j) ≤
     ∑ i ∈ range n, y i * ∑ j ∈ range n, y j*K i j := by
  calc
    _ ≤ ∑ i ∈ range n, x i * ∑ j ∈ range n, y j*K i j := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (test_of_cover h (hk i) (hr i)) (hx i)
    _ ≤ _ := by
      apply test_of_cover h
      · intro i
        exact sum_nonneg fun j _ => mul_nonneg (hy j) (hk i j)
      · intro i l hil
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j hil) (hy j)

/-- Arbitrary iteration depth. The comparison kernel is evaluated on
upper tails and the last mark is the overflow bin. -/
theorem all_iterates {n : ℕ} {m S : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (F : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ)
    (hk : ∀ a i j, 0 ≤ K a i j) (hl : ∀ a j, Monotone (fun i => K a i j))
    (hr : ∀ a i, Monotone (K a i))
    (hn : ∀ l i, 0 ≤ F l i) (h0 : Covered n (F 0) m)
    (step : ∀ l a, tail n (F (l+1)) a ≤
        S a + ∑ i ∈ range n, F l i * ∑ j ∈ range n, F l j*K a i j)
    (supersol : ∀ a, S a + (∑ i ∈ range n, m i * ∑ j ∈ range n, m j*K a i j) ≤
        tail n m a) :
    ∀ l, Covered n (F l) m := by
  intro l
  induction l with
  | zero => exact h0
  | succ l ih =>
    intro a
    apply (step l a).trans
    apply le_trans _ (supersol a)
    exact add_le_add (le_refl _) (quadratic_test ih (hn l) hm (hk a) (hl a) (hr a))

theorem kernel_coordinate {r s a b : ℝ} (h : r ≤ s) (g : a ≤ b) :
    min r a ≤ min s b :=
  min_le_min h g

theorem fundamental_squared {m : ℝ} (hm : 1 ≤ m) :
    (m/(2*m+2))^2+((m+2)/(2*m+2))^2 ≤ 5/8 := by
  have hm0 : 0 < m := by linarith
  field_simp
  nlinarith

theorem two_high {m : ℝ} (hm : 2 ≤ m) :
    3*(m+3)/(8*(m+2)) ≤ 15/32 := by
  have hm0 : 0 < m := by linarith
  field_simp
  linarith

theorem pair_excess {m : ℝ} (hm : 2 ≤ m) :
    2*(m*(m+2))/(m+1) ≤ 3*m-2*(m-1)/3 := by
  have hm0 : 0 < m := by linarith
  field_simp
  nlinarith

theorem channel_fraction {p k c w : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k ≤ p)
    (hc : 0 < c) (hw : w ≤ 3*p-2*k/3) (he : 8*k/3 ≤ c-w) :
    w/c ≤ (9*p-2*k)/(9*p+6*k) := by
  have hden : 0 < 9*p+6*k := by positivity
  rw [div_le_div_iff₀ hc hden]
  have hpos : 0 ≤ 9*p-2*k := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right he hpos, mul_le_mul_of_nonneg_right hw hk]

theorem endpoint_comparison {S R : ℝ} (hs : S ≤ 25692618718/100000000000)
    (hr : 812217328/100000000000 ≤ R) :
    S+(47/100)^2-R ≤ (47/100 : ℝ)-29598610/100000000000 := by
  linarith

theorem endpoint_gap :
    161182/1000000 < (18 : ℝ)*(31042591/104000000)*(1/2-47/100) ∧
    161182/1000000 < (12 : ℝ)*(31042591/104000000)*(1/2-47/100) +
      12*(1-161/208)*(287/1000) := by norm_num

end UnifiedTheory.Audit.WilsonSpinResolvent

