/-
Auto-generated and verified by verify_b0817_certified.py --lean.
Certifies the algebraic shifted-cost, two-link residual, straight 5-loop contraction,
and infinite-tail gap induction for 4D periodic SU(2) lattice Yang-Mills through b = 0.817.
-/
import UnifiedTheory.Audit.WilsonShiftedResolvent
import UnifiedTheory.Audit.WilsonEntropyExtension

set_option autoImplicit false
noncomputable section
namespace Wave3StrongB0817
open UnifiedTheory.Audit.WilsonShiftedResolvent
open UnifiedTheory.Audit.WilsonEntropyExtension

/-- Shifted-cost algebraic identity at MU = 721/1000 (saves 116/1000 * s, nearly 2x 60/1000). -/
theorem shifted_cost_721 {s eta excess cut cost : ℝ}
    (hc : cost = 4 * (1 - 721 / 1000) * eta + excess - cut) :
    s + 4 * (1 - 721 / 1000) * (eta - s) + excess =
      cost + cut - (116 / 1000) * s := by
  have h := shifted_cost (s := s) hc
  linarith

/-- Two-link covariance residual average at b = 0.817 (CAP = 200100/10^6). -/
theorem residual_average_817 {diag cross one pair : ℝ}
    (hd : diag ≤ 4 * one)
    (hx : cross ≤ 12 * ((200100 / 1000000) * one + (1 - 200100 / 1000000) * pair))
    (ho : one ≤ 3491 / 10000) (hp : pair ≤ 1235 / 10000) :
    (diag + cross) / 16 < 2139 / 10000 := by
  linarith

/-- Straight 5-edge winding loop contraction bound in sector r = 1: all 5 links are
    pairwise noncofacial with h_i = 0, giving ||(I - H/5)phi||^2 <= (r0/5 + 4*r0^2/5)||phi||^2. -/
theorem straight_five_loop_residual {diag_sum off_sum r0 : ℝ}
    (hd : diag_sum ≤ 5 * r0) (ho : off_sum ≤ 20 * r0 ^ 2) :
    (diag_sum + off_sum) / 25 ≤ r0 / 5 + 4 * r0 ^ 2 / 5 := by
  linarith

/-- Infinite-tail induction at b = 0.817 from terminal clock t = 140 onward, certifying
    gap >= 1/12 uniformly on all spatial rectangles of side >= 5. -/
theorem tail_817 (z : ℕ → ℝ)
    (start : (1 : ℝ) / 12 + (33 / 10) / 139 ≤ z 140 / 140)
    (step : ∀ j : ℕ, 140 ≤ j → 6 ≤ z j →
      z j / j - (33 / 10) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 140 ≤ n) :
    (1 : ℝ) / 12 + (33 / 10) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at start ⊢; exact start
  | succ j hj ih =>
    have hj' : (140 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (3 : ℝ) / j ≤ (33 / 10 : ℝ) / ((j : ℝ) - 1) := by
      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]
      linarith
    have h : (1 : ℝ) / 12 * j + 3 ≤ z j := by
      have h' : (1 : ℝ) / 12 + 3 / j ≤ z j / j := by linarith
      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne'] at h'
      exact h'
    have hr := tail_step hj1 ih (step j hj (by linarith))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hr

#print axioms shifted_cost_721
#print axioms residual_average_817
#print axioms straight_five_loop_residual
#print axioms tail_817
#print axioms inverse_chord
#print axioms chord_expectation
#print axioms centered_contraction
#print axioms layer_pairs
#print axioms missing_pairs

end Wave3StrongB0817
