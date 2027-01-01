/-
  Finite deductions for WILSON_REPLICA_MOMENTS.md.
  The transfer and probability arguments are written separately.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonReplicaMoments
open Real Finset

theorem positive_residual {ι : Type*} [Fintype ι] (p q : ι → ℝ) (K d : ℝ)
    (h : ∀ A : Finset ι, ∑ i ∈ A, p i ≤ K * ∑ i ∈ A, q i + d) :
    ∑ i, max (p i - K*q i) 0 ≤ d := by
  classical
  let A := (univ : Finset ι).filter fun i => 0 < p i - K*q i
  have hh := h A
  calc
    ∑ i, max (p i - K*q i) 0 = ∑ i ∈ A, (p i - K*q i) := by
      unfold A
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _
      split
      · rename_i ha
        exact max_eq_left ha.le
      · rename_i ha
        exact max_eq_right (le_of_not_gt ha)
    _ ≤ d := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith

theorem product_discard {u d : ℝ} (n : ℕ) (hu : 0 ≤ u) (h : 1-d ≤ u) :
    1-u^n ≤ (n:ℝ)*d := by
  have hx : -2 ≤ u-1 := by linarith
  have h1 := one_add_mul_le_pow hx n
  rw [show 1 + (u-1) = u by ring] at h1
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem conditioned_coefficient {x y z : ℝ}
    (hx : x^2 ≤ 4) (hy : y^2 ≤ 4) :
    (z*(x+y))^2 ≤ 16*z^2 := by
  have h : (x+y)^2 ≤ 16 := by nlinarith [sq_nonneg (x-y)]
  rw [mul_pow, mul_comm 16]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem arc_comparison {x J a r : ℝ} (h : x^2 ≤ J*r) (ha : J ≤ a)
    (hr : 0 ≤ r) : x^2 ≤ a*r :=
  h.trans (mul_le_mul_of_nonneg_right ha hr)

theorem repeated_geometry {t s : ℚ} (ht : s = 2*t) :
    (s/4)*2 = t ∧ s-2*(s/4) = t := by constructor <;> linarith

theorem existing_margins :
    2*(1/80:ℚ) < 0.026 ∧ (0.026:ℚ) < 0.027 ∧
    (0.027:ℚ)*1.02 < 0.028 ∧ (0.052:ℚ)/2-2/80 = 0.001 := by norm_num

theorem diagonal_margins :
    (0.15625:ℚ)-0.11575-0.03825 ≥ 0.002 ∧
    (0.197:ℚ)-0.15625-0.03825 ≥ 0.002 ∧
    (0.318:ℚ)-0.2764-0.0394 ≥ 0.002 ∧
    (0.3595:ℚ)-0.318-0.0394 ≥ 0.002 := by norm_num

theorem accuracy_margins :
    2*(0.019:ℚ) < 0.03825 ∧ (0.03825:ℚ) < 0.0385 ∧
    (0.0385:ℚ)*1.02 < 0.0394 ∧
    (0.5:ℚ)+0.197-1.5*0.3595-3*0.0394 > 0.039 ∧
    (0.0775:ℚ)/2-2*0.019 = 0.00075 ∧
    (1.5:ℚ)-6*0.197-3*0.019 = 0.261 := by norm_num

theorem adjacent_pairs {S m c : ℝ} (hs : 0 < S) (hm : 0 ≤ m)
    (h : S*c = m) : 0 ≤ c := by
  exact nonneg_of_mul_nonneg_right (h.symm ▸ hm) hs

theorem cycle_second_moment {x y m c : ℝ}
    (h : y = 4*x + 8*c + 4*m^2) :
    y-4*x = 8*c+4*m^2 := by linarith

theorem cycle_error {x y q r a b t : ℝ}
    (hx : |x-t^2*q/2| ≤ a) (hy : |y-t^2*r/2| ≤ a)
    (hr : |r-4*q| ≤ b) : |y-4*x| ≤ 5*a+t^2*b/2 := by
  rw [abs_le] at hx hy hr ⊢
  constructor <;> linarith only [hx, hy,
    mul_le_mul_of_nonneg_left hr.1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left hr.2 (sq_nonneg t)]

theorem fourth_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (y / x^4) = log y - 4*log x := by
  rw [Real.log_div hy.ne' (by positivity : x^4 ≠ 0), Real.log_pow]
  norm_num

theorem orthogonal_square {a b c r : ℝ}
    (h : r = (1+a)^2+2*b+c) (hb : 0 ≤ b) :
    2*a + c ≤ r-1 := by nlinarith [sq_nonneg a]

theorem positive_block {t u v w : ℝ}
    (h : w = t+2*u+v^2) (hu : 0 ≤ u) : t ≤ w := by
  nlinarith [sq_nonneg v]

end UnifiedTheory.Audit.WilsonReplicaMoments
