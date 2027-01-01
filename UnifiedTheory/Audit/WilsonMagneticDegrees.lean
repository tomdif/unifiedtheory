/-
Scalar majorization for WILSON_MAGNETIC_PAIRS and WILSON_MAGNETIC_DEGREES.
The geometry, integral bounds and operator reduction are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMagneticDegrees

-- Symmetric positive weights in the four classes.
theorem first_row :
    23337481*100+2604643*195+3458616*441+3578229*1462 < 96000000*100 := by norm_num

theorem second_row :
    35952137*100+4611813*195+6934031*441+7607191*1462 < 96000000*195 := by norm_num

theorem third_row :
    67959079*100+9355672*195+14943634*441+18526491*1462 < 96000000*441 := by norm_num

theorem fourth_row :
    170803463*100+21060300*195+41236315*441+69015056*1462 < 96000000*1462 := by norm_num

theorem weight_cost (a b x y : ℝ) :
    2*(x*a)*(y*b) ≤ x^2*b^2+y^2*a^2 := by
  nlinarith [sq_nonneg (x*b-y*a)]

theorem cap_sum {ι : Type*} (s : Finset ι) (x u k : ι → ℝ)
    (m : ℝ) (hk : ∀ i ∈ s, k i ≤ m) (hu : ∀ i ∈ s, x i ≤ u i) :
    m*(∑ i ∈ s, x i) ≤ (∑ i ∈ s, k i*x i) + ∑ i ∈ s, (m-k i)*u i := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_left (hu i hi) (sub_nonneg.mpr (hk i hi))]

theorem price_floor {ι : Type*} (s : Finset ι) (x k : ι → ℝ)
    (m : ℝ) (hk : ∀ i ∈ s, m ≤ k i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    m*(∑ i ∈ s, x i) ≤ ∑ i ∈ s, k i*x i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hk i hi) (hx i hi)

theorem convex_step (a b p q t e : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hp : a^2 ≤ e*p) (hq : b^2 ≤ e*q) :
    ((1-t)*a+t*b)^2 ≤ e*((1-t)*p+t*q) := by
  have h0 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b))
  have h1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hq ht
  linarith

theorem nonprincipal {ι : Type*} (s : Finset ι) (x p : ι → ℝ)
    (e : ℝ) (h : ∀ i ∈ s, (x i)^2 ≤ e*p i) :
    ∑ i ∈ s, (x i)^2 ≤ e*∑ i ∈ s, p i := by
  rw [mul_sum]
  exact sum_le_sum h

theorem combine (C b x q k e : ℝ)
    (hx : 0 ≤ x) (he : 0 ≤ e)
    (hq : q ≤ k*(C-x)) (h : x ≤ C) (hc : e*k ≤ C+2*b) :
    (b+x)^2 + e*q ≤ (b+C)^2 := by
  have h1 := mul_le_mul_of_nonneg_left hq he
  have h2 := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

theorem final_hs (x q : ℝ)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hp : q ≤ 15*(0.025892-x)) :
    (0.07558+x)^2 + 0.0114*q < 0.01030 := by
  have h := combine 0.025892 0.07558 x q 15 0.0114 hx
    (by norm_num) hp (by linarith) (by norm_num)
  linarith

theorem strong_test (x q : ℝ)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hp : q ≤ 15*(0.025892-x)) :
    (0.07558+x)^2 + 0.0114*q < 0.1014889^2 := by
  have h := combine 0.025892 0.07558 x q 15 0.0114 hx
    (by norm_num) hp (by linarith) (by norm_num)
  linarith

theorem rescale (y c : ℝ) (hc : 0 ≤ c) (hy : c ≤ y) :
    c^2 ≤ c*y := by nlinarith

theorem rescale_target : (0.1014889:ℝ) < 0.31858^2 := by norm_num

theorem original_reserve :
    (0.11076:ℝ)+1.67219*0.009337 < 1.67219*0.07558 := by norm_num

theorem extended_reserve :
    (0.09404:ℝ)+1.67219*0.019336 < 1.67219*0.07558 := by norm_num

end UnifiedTheory.Audit.WilsonMagneticDegrees
