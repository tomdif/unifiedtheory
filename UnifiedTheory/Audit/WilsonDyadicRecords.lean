/-
  Finite deductions used in WILSON_DYADIC_RECORDS.md.
  This file does not formalize the Wilson measure or the limiting argument.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonDyadicRecords
open Real Finset

theorem doubled_triangle (a u v : ℝ) :
    a - (a/2 + u/4 + v/4) = (2*a-u-v)/4 := by ring

theorem dyadic_split (a b c d : ℝ) :
    a*b - c*d = (a-c)*b + c*(b-d) := by ring

theorem product_telescope (x : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, (x i - x (i+1))) + x m = x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih]

theorem variance_summed {ι : Type*} (s : Finset ι)
    (m u v : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hv : ∀ i ∈ s, v i ≤ 2 * u i) :
    ∑ i ∈ s, m i*(u i + v i) ≤ 3*∑ i ∈ s, m i*u i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (hv i hi) (hm i hi)]

theorem dyadic_strength {a V T N B : ℝ} (hV : 0 < V) (hN : 0 < N)
    (m t : ℝ) :
    (m*B)*(T*V/N)*(t*(a/V))^2 = t^2*a^2*B*T/(N*V)*m := by
  field_simp

theorem balanced_charges {b q H N : ℝ} (hq : 0 < q) (hN : 0 < N)
    (h : H^9*b^2=N*q^2) (P : ℝ) :
    P^2*b^2*H^7/N = (P*q/H)^2 := by
  have hh : H ≠ 0 := by
    intro hz
    rw [hz] at h
    rw [zero_pow (by decide : 9 ≠ 0), zero_mul] at h
    exact (ne_of_gt (show 0 < N*q^2 by positivity)) h.symm
  field_simp
  linear_combination P^2*h

theorem gain_scale : (21 : ℚ)/8 + 1/72 = 95/36 := by norm_num

theorem nine_trial_single : (3 : ℚ) - 9*(13/36) = -1/4 := by norm_num

theorem nine_trial_two : (3 : ℚ) - 9*(13/36) + 3/9 = 1/12 := by norm_num

theorem ten_trial_two : (3 : ℚ) - 10*(13/36) + 3/9 = -5/18 := by norm_num

theorem twelve_trial_three : (3 : ℚ) - 12*(13/36) + 6/9 = -2/3 := by norm_num

theorem six_cycle_remainder : (3 : ℚ) - 6*(13/36) + 1/9 - 23/24 = -1/72 := by norm_num

theorem six_cycle_quadratic : (3 : ℚ) - 12*(13/36) + 1/9 + 23/24 = -19/72 := by norm_num

theorem low_term : (4 : ℚ)/9 - 1/2 = -1/18 := by norm_num

theorem dyadic_support : (1 : ℚ)/9 + 1/2 < 1 := by norm_num

theorem grid_error : (3 : ℚ)/9 - 1 + 1/2 = -1/6 := by norm_num

theorem center_cost : (5 : ℚ)/9 - 2 + 1/2 < 0 := by norm_num

theorem dense_prefix_gap : (3 : ℚ) - 95/36 = 13/36 := by norm_num

end UnifiedTheory.Audit.WilsonDyadicRecords
