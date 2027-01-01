import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite arithmetic used in WILSON_MARKED_FLUCTUATIONS.
The energy comparisons, geometry, compact measure and locality are on paper. -/
open Finset
namespace UnifiedTheory.Audit.WilsonMarkedFluctuations

theorem split_pair (u v w : ℝ) (hw : 0 ≤ w) :
    2*w*u*v ≤ w*u^2+w*v^2 := by
  nlinarith [mul_nonneg hw (sq_nonneg (u-v))]

theorem crossing_count (a b j : ℕ)
    (h : a ≤ j ∧ j < b) : j - a < b - a := by omega

theorem crossing_bound {ι : Type} (pairs : Finset ι)
    (w n d : ι → ℝ) (L M : ℝ)
    (hw : ∀ x ∈ pairs, 0 ≤ w x)
    (hn : ∀ x ∈ pairs, n x ≤ d x)
    (hr : ∑ x ∈ pairs, w x * d x ≤ L * M) :
    ∑ x ∈ pairs, w x * n x ≤ L * M := by
  refine le_trans ?_ hr
  exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hn x hx) (hw x hx))

theorem surface_sum {ι : Type} (cuts : Finset ι)
    (e : ι → ℝ) (C A : ℝ) (h : ∀ j ∈ cuts, e j ≤ C*A) :
    ∑ j ∈ cuts, e j ≤ cuts.card * (C*A) := by
  calc
    _ ≤ ∑ _j ∈ cuts, C*A := sum_le_sum h
    _ = _ := by simp

theorem tilted_pivot (h z x : ℝ) (hz : 4*z ≤ h) :
    h*x^2/2 ≤ h*x^2-2*z*x^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg x)]

theorem moment_bound (h S D M : ℝ) (hM : M ≤ S)
    (hh : 0 ≤ h) (hbound : h*S/4-D ≤ 3*D) : h*M ≤ 16*D := by
  linarith [mul_le_mul_of_nonneg_left hM hh]

theorem surface_split (Z A B C D : ℝ) (hs : Z+B-A ≤ C)
    (hi : -B ≤ D) : Z ≤ A+C+D := by linarith

theorem per_cut (e c M T q I F u v p d : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hc : c ≤ e/2) (hc' : c ≤ e*q/16)
    (hI : q*T/4 ≤ I) (hi : u ≤ e*I/4)
    (hd : e*(M+I)+F-p-e*M/4 ≤ d) :
    c*(M+T) + e/2*I+F-v + (u+v-p) ≤ d := by
  have h1 := mul_le_mul_of_nonneg_right hc hM
  have h2 := mul_le_mul_of_nonneg_right hc' hT
  have h3 := mul_le_mul_of_nonneg_left hI he
  nlinarith [mul_nonneg he hM]

theorem cut_average {ι : Type} (cuts : Finset ι)
    (e c M T q d : ℝ) (I F u v p : ι → ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hc : c ≤ e/2) (hc' : c ≤ e*q/16)
    (hI : ∀ j ∈ cuts, q*T/4 ≤ I j)
    (hi : ∀ j ∈ cuts, u j ≤ e*I j/4)
    (hd : ∀ j ∈ cuts, e*(M+I j)+F j-p j-e*M/4 ≤ d)
    (havg : ∑ j ∈ cuts, p j ≤ ∑ j ∈ cuts, (u j+v j)) :
    cuts.card * (c*(M+T)) + (∑ j ∈ cuts, (e/2*I j+F j-v j))
       ≤ cuts.card * d := by
  have hsum : (∑ j ∈ cuts, (c*(M+T)+(e/2*I j+F j-v j)+(u j+v j-p j)))
      ≤ ∑ _j ∈ cuts, d := by
    refine sum_le_sum (fun j hj => ?_)
    calc
      _ = c*(M+T) + e/2*I j+F j-v j + (u j+v j-p j) := by ring
      _ ≤ d := per_cut e c M T q (I j) (F j) (u j) (v j) (p j) d he hM hT
         hc hc' (hI j hj) (hi j hj) (hd j hj)
  have hx : (∑ j ∈ cuts, (u j + v j - p j)) =
      (∑ j ∈ cuts, (u j+v j)) - ∑ j ∈ cuts, p j := by rw [sum_sub_distrib]
  rw [sum_add_distrib, sum_add_distrib, hx,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  linarith

theorem price_absorption (b e A n : ℝ)
    (hn : 0 ≤ n) (hl : 2*A ≤ b*e) :
    -(b*e)*n+A*n ≤ -(b*e)*n/2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl hn]

end UnifiedTheory.Audit.WilsonMarkedFluctuations
