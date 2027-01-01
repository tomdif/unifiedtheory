/-
  Finite estimates for WILSON_CLOCK_DIFFERENCES.md.
  The analytic continuations and the path decomposition are separate.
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
namespace UnifiedTheory.Audit.WilsonClockDifferences
open Real Finset

theorem signed_linearization {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    exp (t*x) ≤ 1 + t*x + t^2 := by
  have hu : |t*x| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hu.trans ht))
  have k := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, sq_abs] at k
  linarith only [h,k]

theorem large_coefficient {t e : ℝ} (he : 0 < e) (ht : e ≤ |t|) :
    |t| ≤ t^2/e := by
  rw [le_div_iff₀ he, ← sq_abs t, sq]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem separated_disks {d x y w : ℝ} (hd : 0 < d) (hx : |x| ≤ d/8)
    (hy : |y| ≤ d/8) (hw : w ≤ d/8) :
    d - 2*w + x-y > 0 := by
  linarith only [hd, (abs_le.mp hx).1, (abs_le.mp hy).2,hw]

theorem second_difference_constants (a c s : ℝ) :
    (2*(a+c*s)-(a+c*(s+1))-(a+c*(s-1)))/4 = 0 := by ring

theorem edge_endpoint (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by
  linarith only [sq_nonneg (x-y)]

theorem summable_edge {n : ℝ} (hn : 1 ≤ n) :
    1/n^2 ≤ 2*(1/n-1/(n+1)) := by
  have hp : 0 < n := by linarith
  field_simp
  linarith only [hn]

theorem path_extension {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    {A B : ℝ} (ha : 0 ≤ A) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hh : ∀ i ∈ s, h i ≤ A) (hb : ∑ i ∈ s, w i ≤ B) :
    ∑ i ∈ s, w i * h i ≤ B*A := by
  calc
    _ ≤ ∑ i ∈ s, w i * A :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (hw i hi))
    _ ≤ B*A := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hb ha

theorem path_sum_bound {ι : Type*} (s : Finset ι) (w : ι → ι → ℝ)
    (b : ι → ℝ) {K : ℝ} (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ K)
    (hc : ∀ j ∈ s, ∑ i ∈ s, w i j ≤ K) :
    ∑ i ∈ s, ∑ j ∈ s, w i j*(b i*b j) ≤ K*∑ i ∈ s, (b i)^2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, w i j*(b i)^2 ≤ K*∑ i ∈ s, (b i)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi =>
      path_extension s (w i) (fun _ => (b i)^2) (sq_nonneg _) (hn i hi)
        (fun _ _ => le_rfl) (hr i hi)
  have h2 : ∑ i ∈ s, ∑ j ∈ s, w i j*(b j)^2 ≤ K*∑ i ∈ s, (b i)^2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun j hj =>
      path_extension s (fun i => w i j) (fun _ => (b j)^2) (sq_nonneg _)
        (fun i hi => hn i hi j hj) (fun _ _ => le_rfl) (hc j hj)
  have h3 : ∑ i ∈ s, ∑ j ∈ s, w i j*(b i*b j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (w i j*(b i)^2 + w i j*(b j)^2)/2 := by
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
      rw [←mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (edge_endpoint _ _) (hn i hi j hj)
  simp_rw [div_eq_mul_inv, ←sum_mul, sum_add_distrib] at h3
  linarith only [h1,h2,h3]

theorem block_square {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, |f i|)^2 ≤ (s.card : ℝ)*∑ i ∈ s, (f i)^2 := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |f i|)

theorem zero_mean_tilt {x Z : ℝ} (hz : 1 ≤ Z) :
    1 + Z*(exp x-1) ≤ exp (Z*x) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((Z-1)*x)) (exp_pos x).le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (sub_nonneg.mpr hz)
  rw [← exp_add, show x+(Z-1)*x = Z*x by ring] at h1
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos x).le
  rw [mul_assoc (Z-1) (exp (-x)), ← exp_add, neg_add_cancel, exp_zero] at h3
  linarith only [h1,h3]

end UnifiedTheory.Audit.WilsonClockDifferences
