/-
Scalar and finite-sum steps for WILSON_GRADE_RESPONSE.md and
WILSON_ACTIVE_DETOURS.md. No analytic transfer statements are formalized here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonGradeResponse

theorem mark_price :
    (648 : ℝ) * (1090420 / 10^6) * (178532 / 10^6)^4 *
    (1 + 3*(967413 / 10^6)^4) < 261/100 := by
  norm_num

theorem mark_comparison {ι : Type*} (s : Finset ι) (f q : ι → ℝ) (c : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hq : ∀ i ∈ s, c ≤ q i) :
    c * ∑ i ∈ s, f i ≤ ∑ i ∈ s, q i * f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hq i hi) (hf i hi))

theorem advance_in_both_marks (u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 ≤ (u^2-v^2)*(a-b)) :
    u*v*(a+b) ≤ u^2*a + v^2*b := by
  nlinarith [mul_nonneg (sq_nonneg (u-v)) (add_nonneg ha hb)]

theorem sector_sum {ι : Type*} (s : Finset ι) (v : ι → ℝ) (k t : ℝ) (hk : 0 ≤ k)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ k) (ht : ∑ i ∈ s, v i ≤ t) :
    ∑ i ∈ s, (v i)^2 ≤ k*t := by
  calc
    _ ≤ ∑ i ∈ s, k*v i := Finset.sum_le_sum (by
      intro i hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hv i hi).2 (hv i hi).1)
    _ = k * ∑ i ∈ s, v i := (Finset.mul_sum _ _ _).symm
    _ ≤ k*t := mul_le_mul_of_nonneg_left ht hk

theorem hinge_split (x c : ℝ) : x ≤ c+max (x-c) 0 := by
  linarith [le_max_left (x-c) (0 : ℝ)]

theorem grade_to_fourth (r w c k : ℝ) (hr : r^2 ≤ k) :
    r^4*w ≤ c*r^4 + k*r^2*max (w-c) 0 := by
  have h := mul_le_mul_of_nonneg_right hr (mul_nonneg (sq_nonneg r) (le_max_right (w-c) 0))
  have g := mul_le_mul_of_nonneg_left (le_max_left (w-c) (0 : ℝ)) (sq_nonneg (r^2))
  linarith

theorem grade_to_slope (n d : ℝ) (hn : n ≤ 56.134522) (hd : 1.020 ≤ d) :
    n / (648*d) < 0.084929 := by
  have h : 0 < 648*d := by linarith
  rw [div_lt_iff₀ h]
  linarith

theorem marked_ratio (x : ℝ) (hx : 948 ≤ x) :
    (6507601/6502500)*(x+1) < (1075/1000)*x := by linarith

theorem riccati_upper (h r y : ℝ) (hh : 0 < h) (hy : y = 5/2) :
    -3*y/h + r*(5-2*y) < 0 := by
  rw [hy]
  have q : r*(5-2*(5/2)) = 0 := by ring
  rw [q, add_zero]
  exact div_neg_of_neg_of_pos (by norm_num) hh

theorem variance_identity (s v y t : ℝ) (h : (4+s)*v=1)
    (hy : y = t - s*(5+s)) :
    1-3*v-t*v^2 = (4-y)*v^2 := by
  rw [hy]
  have p := congrArg (fun a : ℝ => a^2) h
  have q := congrArg (fun a : ℝ => a*v) h
  dsimp at p q
  linarith

theorem radial_derivative (v w u : ℝ) (hu : u ≤ 5/2)
    (h : w = (4-u)*v^2) : 3/2*v^2 ≤ w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg v)]


theorem arm_cost (u v a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 - 2*((a-u)+(b-v)) ≤ u^2+v^2 := by
  nlinarith [sq_nonneg (1-u), sq_nonneg (1-v)]

theorem radial_loss (h r y c : ℝ) (hr : 0 ≤ r)
    (hy : 0 ≤ y) (hc : r^3 ≤ c*h) :
    (y*r^2)^2 ≤ y^2*(c*h*r) := by
  have f : r^4 ≤ c*h*r := by nlinarith [mul_le_mul_of_nonneg_right hc hr]
  have j : 0 ≤ y^2 := pow_nonneg hy 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) j

theorem reduction_transfer (x w p s y : ℝ) (hp : p ≤ w)
    (hx : x ≤ p-s) (hs : y*w ≤ s) (hy : 0 ≤ y) :
    x ≤ (1-y)*p := by
  nlinarith [mul_le_mul_of_nonneg_left hp hy]

theorem field_deficit (D t y a m : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (h : 2*y*D ≤ m*a) :
    (D-m*t)*(a+y*t)^2 ≤ D*a^2 := by
  have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg ha ht)
  have h2 := mul_le_mul_of_nonneg_right h (mul_nonneg hy (sq_nonneg t))
  have h3 : 0 ≤ m*a*y*t^2 := by positivity
  have h4 : 0 ≤ m*y^2*t^3 := by positivity
  linarith

theorem exponent_split (d a s e m h : ℝ)
    (hd : 0 ≤ d) (hs : s ≤ e*d) (ha : a ≤ m*d)
    (ht : e+m ≤ h) : s+a ≤ h*d := by
  nlinarith [mul_le_mul_of_nonneg_right ht hd]

theorem rate_addition :
    (84767505:ℝ)/10^9 + 159823589/10^9 = 244591094/10^9 := by
  norm_num

end UnifiedTheory.Audit.WilsonGradeResponse

