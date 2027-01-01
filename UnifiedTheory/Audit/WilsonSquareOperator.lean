/-
Algebra used in WILSON_SQUARE_PRODUCTS, WILSON_RECTANGLE_PATHS and
WILSON_SQUARE_OPERATOR. Group integrations, geometry, spectral calculus
and interval input bounds are external to these finite inequalities.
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
namespace UnifiedTheory.Audit.WilsonSquareOperator

theorem rotate (x y w a : ℝ) :
    (1+w*x*y) * (1+w*a^2) =
      (1+a*w*x)*(1+a*w*y)+w*(x-a)*(y-a) := by ring

theorem interpolate (x y w a t : ℝ) :
    (1-t)*(1+a*w*x)*(1+a*w*y) + t*(1+w*x*y)*(1+w*a^2) =
    (1+a*w*x)*(1+a*w*y) + t*w*(x-a)*(y-a) := by ring

theorem reference (a w c : ℝ) (hc : c=1+a^2*w) :
    (1+a*w*a)^2 = c^2 := by rw [hc]; ring

theorem bernoulli_loss (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 0.0008563) :
    6*648*r^2 + 625*648*r^5 < 0.002852 := by
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ h0 h1 5
  norm_num at h2 h5
  linarith

theorem reference_projection (b x y : ℝ) (hx : x ≤ b)
    (h : b ≤ y) :
    (y - b)^2 ≤ (y - x)^2 := by
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left hx y) 2

theorem relative_deletion (d e p q t : ℝ) (he : 0 < e)
    (hp : p ≤ 1) (hq : q ≤ 1) (h : 2*t ≤ p+q) (hr : d = t*e) :
    d ≤ e := by
  have ht : t ≤ 1 := by linarith
  rw [hr]
  exact mul_le_of_le_one_left he.le ht

theorem cross_price (f g : ℝ) : 2*f*g ≤ f^2+g^2 := by
  nlinarith [sq_nonneg (f-g)]

theorem variance_loss (m v a c r : ℝ) (h₁ : m ≤ a+r)
    (h₂ : v ≤ c+2*r) :
    1-a-c-3*r ≤ 1-m-v := by linarith

theorem perpendicular (n x y u v h : ℝ) (hn : 0 ≤ n)
    (hx : x ≤ u) (hy : y ≤ u) (hh : h ≤ v) :
    n^2+n*(x+y) + 4*h - 0.33*n*(n+y)
        ≤ n^2 + 2*n*u + 4*v - 0.33*n*(n+u) := by
  nlinarith [mul_le_mul_of_nonneg_left hx hn, mul_le_mul_of_nonneg_left hy hn]

theorem perpendicular_max (n u v : ℝ) (hn : 0 ≤ n)
    (hn4 : n ≤ 4) (hu : 0 ≤ u) :
    n^2 + 2*n*u + 4*v - 0.33*n*(n+u)
        ≤ 16 + 8*u + 4*v - 0.33*4*(4+u) := by
  nlinarith [mul_le_mul_of_nonneg_right hn4 hu]

theorem opposite (x y t : ℝ) (ht : 0 ≤ t) :
    2*(x*y*t) ≤ x^2*t + y^2*t := by
  nlinarith [mul_nonneg (sq_nonneg (x-y)) ht]

theorem per_loop (i j c s t : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : i ≤ c*s) (ht : j ≤ c*t) :
    i*j ≤ c^2*s*t := by
  have h := mul_le_mul hs ht hj (le_trans hi hs)
  nlinarith

theorem symmetric_rows {ι : Type*} (s : Finset ι)
    (k : ι → ι → ℝ) (x : ι → ℝ) (a : ℝ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    (ha : ∀ i ∈ s, ∑ j ∈ s, |k i j| ≤ a) :
    ∑ i ∈ s, ∑ j ∈ s, k i j * x i * x j ≤ a * ∑ i ∈ s, (x i)^2 := by
  have hk : ∀ i ∈ s, ∀ j ∈ s, 2*(k i j*x i*x j) ≤
      |k i j| *(x i)^2 + |k j i| *(x j)^2 := by
    intro i hi j hj
    rw [hs j hj i hi]
    by_cases hp : 0 ≤ k i j
    · rw [abs_of_nonneg hp]
      nlinarith [mul_nonneg hp (sq_nonneg (x i-x j))]
    · have hn := le_of_not_ge hp
      rw [abs_of_nonpos hn]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (x i+x j))]
  have hr : ∑ i ∈ s, ∑ j ∈ s, |k i j| *(x i)^2 ≤ a*∑ i ∈ s, (x i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _)
  have h2 := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) (hk i hi)
  simp only [sum_add_distrib, ← mul_sum] at h2
  have he : ∑ i ∈ s, ∑ j ∈ s, |k j i| *(x j)^2 =
    ∑ i ∈ s, ∑ j ∈ s, |k i j| *(x i)^2 := by rw [sum_comm]
  rw [he] at h2
  linarith

theorem weighted_grades {ι : Type*} (s : Finset ι) (p k : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ p i) (hk : ∀ i ∈ s, 2 ≤ k i) :
    2*(∑ i ∈ s, p i) ≤ ∑ i ∈ s, k i*p i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hk i hi) (h i hi)

theorem hs_cost (a x y d : ℝ) (ha : 0 ≤ a) (hay : a ≤ x) (hy : 0 ≤ y)
    (hd : x+2*y ≤ d) :
    a*x + 2*a*y + y^2 ≤ ((d+a)/2)^2 := by
  have hs : y^2 ≤ ((d-a)/2)^2 :=
    pow_le_pow_left₀ hy (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left hd ha]

theorem extension (a b d x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : 0 ≤ y)
    (hd : x+2*y ≤ d) :
    a*x+2*a*(y+b)+(y+b)^2 ≤ ((d+a)/2+b)^2 := by
  have h := hs_cost a x (y+b) (d+2*b) ha hx (by linarith) (by linarith)
  convert h using 1
  ring

theorem trace_square (u : ℝ) (hu : 0 ≤ u) (ht : u ≤ 0.1014889) :
    u^2 < 0.01030 := by
  have h := pow_le_pow_left₀ hu ht 2
  norm_num at h
  linarith

theorem reserve :
    (0.079108 : ℝ)*1.67219 + 0.03742 < 0.1014889 * 1.67219 := by norm_num

end UnifiedTheory.Audit.WilsonSquareOperator
