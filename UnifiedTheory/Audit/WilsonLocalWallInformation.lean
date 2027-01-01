/-
  Entropy identities for removing the extra padding and summing patch costs.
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
namespace UnifiedTheory.Audit.WilsonLocalWallInformation
open Finset
open scoped RealInnerProductSpace

theorem two_expansions (z a b c d : ℝ)
    (h1 : z = a+b) (h2 : z = c+d) (h3 : 0 ≤ d) :
    c-a ≤ b := by linarith

theorem increment_identity (X Y W D XW XY YW XYW : ℝ) :
    ((XW+YW-XYW-W)-(X+Y-XY-D)) =
       (XW+XY-XYW-X)-(W+Y-YW-D) := by ring

theorem chain_cost (A B C D I J : ℝ)
    (h1 : A-B = I-J) (h2 : 0 ≤ J)
    (h3 : 0 ≤ C) (h4 : C+I ≤ D) : A ≤ B+D := by linarith

theorem drop_padding (A B C D E : ℝ)
    (h : A=B+C+D+E) (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E) :
    B ≤ A := by linarith

theorem patch_sum (a b : ℕ → ℝ) (h : ∀ i, a (i+1) ≤ a i+b i) (n : ℕ) :
    a n ≤ a 0 + ∑ i ∈ Finset.range n, b i := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    linarith only [h i,ih]

theorem local_clock (a d : ℝ) (h : a+3 < d) : 9+a < d+6 := by linarith

theorem long_wall (a d η : ℝ)
    (h : 8+a < (1-η)*(d+5)) : 9+a+η*(d+5) < d+6 := by linarith

theorem cell_radius (x D : ℝ) (h : x ≤ D) : 2*D ≤ 3*D-x := by linarith

theorem farther_end (x L : ℝ) (h : 20 ≤ L) : 10 ≤ max x (L-x) := by
  by_cases h' : 10 ≤ x
  · exact h'.trans (le_max_left _ _)
  · exact (show 10 ≤ L-x by linarith).trans (le_max_right _ _)

end UnifiedTheory.Audit.WilsonLocalWallInformation
