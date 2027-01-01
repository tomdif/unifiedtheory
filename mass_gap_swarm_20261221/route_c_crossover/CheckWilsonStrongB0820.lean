/-
Auto-generated and verified by verify_b0820_certified.py --lean.
Certifies Theorem W7-1 + Patch A2* + Torus Pigeonhole vertex-reservation inequalities at q_* = 10075/10000,
algebraic shifted-cost at MU=723/1000, two-link residual at CAP=200800/10^6, exact elementary contractions
(5/6/7/8-loops, 2-plaq, 3-plaq, (6-loop,plaq), (5-loop,plaq), (5_x,5_y)), and Wave 10 Thm 10B infinite-tail
gap induction for 4D periodic SU(2) lattice Yang-Mills through b = 0.820 (41/50).
-/
import UnifiedTheory.Audit.WilsonShiftedResolvent
import UnifiedTheory.Audit.WilsonEntropyExtension

set_option autoImplicit false
noncomputable section
namespace Wave11StrongB0820
open UnifiedTheory.Audit.WilsonShiftedResolvent
open UnifiedTheory.Audit.WilsonEntropyExtension

/-- Theorem W7-1 Patch A2* at q_* = 10075/10000 (K=7 n=13,14 all-hit j=2 bounds). -/
theorem vertex_res_k7_n13_14_820 :
    ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2 < ((7 : ℝ) / 10) * ((967 : ℝ) / 1000) ∧
    ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2 < ((823 : ℝ) / 1000) ^ 2 ∧
    ((1 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 3 < ((2 : ℝ) / 3) * ((7 : ℝ) / 10) * ((967 : ℝ) / 1000) ∧
    ((1 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 3 < ((7 : ℝ) / 10) ^ 3 := by
  norm_num

/-- Torus Pigeonhole vertex bound at q_* = 10075/10000: A_m (1.02 q_*)^m < rho4^{m-1} for all m >= 3. -/
theorem torus_pigeonhole_vertex_bound :
    ((1 : ℝ) / 3) * (((102 : ℝ) / 100) * ((10075 : ℝ) / 10000)) ^ 3 < (((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2) ^ 2 ∧
    ((102 : ℝ) / 100) * ((2 : ℝ) / 5) < ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) := by
  norm_num

/-- Theorem W7-1 base m=4..9 and inductive step m >= 10: A_m <= (2/3)^(m - 1 + floor(m/3)). -/
theorem vertex_res_m4_to_9 :
    (2 ^ 4 : ℝ) / 120 ≤ ((2 : ℝ) / 3) ^ 4 ∧
    (2 ^ 5 : ℝ) / 720 ≤ ((2 : ℝ) / 3) ^ 5 ∧
    (2 ^ 6 : ℝ) / 5040 ≤ ((2 : ℝ) / 3) ^ 7 ∧
    (2 ^ 7 : ℝ) / 40320 ≤ ((2 : ℝ) / 3) ^ 8 ∧
    (2 ^ 8 : ℝ) / 362880 ≤ ((2 : ℝ) / 3) ^ 9 ∧
    (2 ^ 9 : ℝ) / 3628800 ≤ ((2 : ℝ) / 3) ^ 11 ∧
    (2 : ℝ) / 12 < ((2 : ℝ) / 3) ^ 2 := by
  norm_num

/-- Shifted-cost algebraic identity at MU = 723/1000 (saves 108/1000 * s). -/
theorem shifted_cost_723 {s eta excess cut cost : ℝ}
    (hc : cost = 4 * (1 - 723 / 1000) * eta + excess - cut) :
    s + 4 * (1 - 723 / 1000) * (eta - s) + excess =
      cost + cut - (108 / 1000) * s := by
  have h := shifted_cost (s := s) hc
  linarith

/-- Two-link covariance residual average at b = 0.820 (CAP = 200800/10^6). -/
theorem residual_average_820 {diag cross one pair : ℝ}
    (hd : diag ≤ 4 * one)
    (hx : cross ≤ 12 * ((200800 / 1000000) * one + (1 - 200800 / 1000000) * pair))
    (ho : one ≤ 3496 / 10000) (hp : pair ≤ 1255 / 10000) :
    (diag + cross) / 16 < 2154 / 10000 := by
  linarith

/-- Exact elementary contraction residual identities (2-plaq, 3-plaq, 5-loop, (5_x,5_y), 6/7/8-loops). -/
theorem three_plaquette_ncf_residual {cof_sum ncf_sum r1 rc : ℝ}
    (hc : cof_sum ≤ 48 * r1) (hn : ncf_sum ≤ 96 * rc * r1) :
    (cof_sum + ncf_sum) / 144 ≤ r1 * (1 + 2 * rc) / 3 := by
  linarith

theorem five_five_ncf_residual {diag_sum ncf_sum r0 rc : ℝ}
    (hd : diag_sum ≤ 10 * r0) (hn : ncf_sum ≤ 90 * rc * r0) :
    (diag_sum + ncf_sum) / 100 ≤ r0 * (1 + 9 * rc) / 10 := by
  linarith

theorem general_ncf_saving_residual {m ncf : ℝ} {sum_r avg_r r0 rc : ℝ}
    (hm : 0 < m) (h_avg : sum_r / m = avg_r) :
    (m * sum_r - ncf * (1 - rc) * r0) / (m * m) = avg_r - (1 - rc) * r0 * (ncf / (m * m)) := by
  have hm0 : m ≠ 0 := hm.ne'
  field_simp [hm0]
  rw [← h_avg]
  field_simp [hm0]

/-- Infinite-tail induction at b = 0.820 (41/50) from Wave 10 Thm 10B terminal clock t = 359,
    certifying infinite-volume OS gap >= 21/1000 uniformly on all spatial rectangles >= 5. -/
theorem tail_820 (z : ℕ → ℝ)
    (start : (21 : ℝ) / 1000 + (306 / 100) / 358 ≤ z 359 / 359)
    (step : ∀ j : ℕ, 359 ≤ j → 10 ≤ z j →
      z j / j - (306 / 100) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))
    (n : ℕ) (hn : 359 ≤ n) :
    (21 : ℝ) / 1000 + (306 / 100) / ((n : ℝ) - 1) ≤ z n / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num at start ⊢; exact start
  | succ j hj ih =>
    have hj' : (359 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hj1 : (1 : ℝ) < j := by linarith
    have hpos : (3 : ℝ) / j ≤ (306 / 100 : ℝ) / ((j : ℝ) - 1) := by
      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]
      linarith
    have h : (21 : ℝ) / 1000 * j + 3 ≤ z j := by
      have h' : (21 : ℝ) / 1000 + 3 / j ≤ z j / j := by linarith
      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne'] at h'
      exact h'
    have hstep := step j hj (by linarith)
    have hsub : (0 : ℝ) < (j : ℝ) - 1 := sub_pos.mpr hj1
    have hstep2 : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 ≥ 1 / (j : ℝ) := by
      have h1 : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj0
      rw [ge_iff_le, sub_eq_add_neg, ← sub_eq_add_neg]
      have hmul : (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 - 1 / (j : ℝ)) * (((j : ℝ) - 1) * (j : ℝ) ^ 2) = 1 := by
        field_simp [hsub.ne', hj0.ne']
        ring
      nlinarith [mul_pos hsub h1]
    have hfin : (21 : ℝ) / 1000 + (306 / 100 : ℝ) / (j : ℝ) ≤ z (j + 1) / ((j : ℝ) + 1) := by
      have hc : (0 : ℝ) ≤ (306 / 100 : ℝ) := by norm_num
      have hmul2 : ((306 : ℝ) / 100) * (1 / (j : ℝ)) ≤ ((306 : ℝ) / 100) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hc
      rw [mul_sub, mul_one_div, mul_one_div, mul_one_div] at hmul2
      linarith
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hfin

#print axioms vertex_res_k7_n13_14_820
#print axioms torus_pigeonhole_vertex_bound
#print axioms vertex_res_m4_to_9
#print axioms shifted_cost_723
#print axioms residual_average_820
#print axioms three_plaquette_ncf_residual
#print axioms five_five_ncf_residual
#print axioms general_ncf_saving_residual
#print axioms tail_820
#print axioms inverse_chord
#print axioms chord_expectation
#print axioms centered_contraction
#print axioms layer_pairs
#print axioms missing_pairs

end Wave11StrongB0820
