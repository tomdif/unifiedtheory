import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting part of the threshold argument.
    d = L-1, k = b-1, a t = count of internal tree edges changing
    corner at common threshold t+1. Geometry and the tree are on paper. -/
open Finset
namespace UnifiedTheory.Audit.WilsonSupportGeometry

theorem split_internal {ι : Type} (E : Finset ι)
    (threshold : ι → ℕ) (d : ℕ) (h : ∀ e ∈ E, threshold e < d) :
    ∑ t ∈ range d, (∑ e ∈ E, if threshold e = t then 1 else 0 : ℕ)
      = E.card := by
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ E, (1 : ℕ) := by
      refine sum_congr rfl fun e he => ?_
      simp [mem_range.mpr (h e he)]
    _ = E.card := by simp

theorem corner_excess (d k : ℕ) (a : ℕ → ℕ)
    (ha : ∀ t ∈ range d, k ≤ a t) : d*k ≤ ∑ t ∈ range d, a t := by
  calc
    _ = ∑ _t ∈ range d, k := by simp
    _ ≤ _ := sum_le_sum ha

theorem tree_bound {ι : Type} (E : Finset ι)
    (threshold : ι → ℕ) (d k n m : ℕ)
    (h : ∀ e ∈ E, threshold e < d)
    (ht : ∀ t ∈ range d, k ≤ ∑ e ∈ E, if threshold e = t then 1 else 0)
    (hc : m + E.card ≤ n) : m + d*k ≤ n := by
  apply le_trans _ hc
  refine Nat.add_le_add_left ?_ m
  rw [← split_internal E threshold d h]
  exact corner_excess d k _ ht

theorem covered (m k : ℕ) (hm : m ≤ 16 + 8*k)
    (hk : 1 ≤ k) : m ≤ 24*k := by omega

theorem bridge_ratio (n m d k : ℕ) (ht : m + d*k ≤ n)
    (hm : m ≤ 16 + 8*k) (hk : 1 ≤ k) : (24+d)*m ≤ 24*n := by
  have h := Nat.mul_le_mul_left d (covered m k hm hk)
  nlinarith

theorem long_ratio (n m d k : ℕ) (ht : m + d*k ≤ n)
    (hm : m ≤ 16 + 8*k) : (8+d)*m ≤ 8*n + 16*d := by
  have h := Nat.mul_le_mul_left d hm
  nlinarith

theorem sharp_counts (d : ℕ) : (24+d)*24 = 24*(24+d) := by ring

theorem corner_nonexact (m n : ℕ) (hm : m ≤ 16)
    (hn : m < n) : 17*m ≤ 16*n := by omega

theorem repeated_stages (d h : ℕ) :
    (8+d)*(16+8*h) = 8*(16+(8+d)*h)+16*d := by ring

end UnifiedTheory.Audit.WilsonSupportGeometry
