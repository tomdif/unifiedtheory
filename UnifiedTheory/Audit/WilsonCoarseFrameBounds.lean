/-
  Telescoping square errors and gradients of a partition average.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonCoarseFrameBounds
open Finset
open scoped RealInnerProductSpace


section Metric
variable {E : Type*} [PseudoMetricSpace E]

theorem step_error (R S : E → E) (u v : E)
    (h : ∀ x y, dist (R x) (R y) = dist x y) (a : ℝ)
    (hs : dist (R u) (S u) ≤ a) :
    dist (S u) (R v) ≤ a+dist u v := by
  apply (dist_triangle _ (R u) _).trans
  rw [h,dist_comm (S u)]
  exact add_le_add hs le_rfl

theorem square_moves (x : ℕ → E) (a : ℝ) (n : ℕ)
    (h : ∀ j, j < n → dist (x j) (x (j+1)) ≤ a) :
    dist (x 0) (x n) ≤ n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (dist_triangle _ (x n) _).trans
    have ht := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ht (h n (Nat.lt_succ_self n))

theorem shared_frame (x y w : E) (u : E → E) (r : ℝ)
    (hi : ∀ a b, dist (u a) (u b) = dist a b)
    (h : dist x y ≤ r) : dist (u x) w ≤ r+dist (u y) w := by
  apply (dist_triangle _ (u y) _).trans
  rw [hi]
  exact add_le_add h le_rfl

end Metric

section Partition
variable {ι : Type*}

theorem partition_diff (s : Finset ι) (u v x y : ι → ℝ) (r : ℝ)
    (hu : ∑ i ∈ s, u i = 1) (hv : ∑ i ∈ s, v i = 1) :
    (∑ i ∈ s, v i*y i) - (∑ i ∈ s, u i*x i) =
      ∑ i ∈ s, ((v i-u i)*(x i-r)+v i*(y i-x i)) := by
  have hn : (∑ i ∈ s, v i*r) = ∑ i ∈ s, u i*r := by
    rw [← Finset.sum_mul,← Finset.sum_mul,hu,hv]
  simp only [sub_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith

theorem bounded_average (s : Finset ι) (u x : ι → ℝ) (r : ℝ)
    (hv : ∑ i ∈ s, u i = 1) (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, |x i| ≤ r) :
    |∑ i ∈ s, u i*x i| ≤ r := by
  apply (Finset.abs_sum_le_sum_abs _ s).trans
  calc
    _ ≤ ∑ i ∈ s, u i*r := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hu i)]
      exact mul_le_mul_of_nonneg_left (hx i) (hu i)
    _ = r := by rw [← Finset.sum_mul,hv,one_mul]

end Partition

theorem nonzero_norm (a b : ℝ) (ha : 1 ≤ a+b) (hb : b ≤ 1/2) :
    1/2 ≤ a := by linarith

end UnifiedTheory.Audit.WilsonCoarseFrameBounds

