/-
  Finite algebra in the midpoint, detour, and spatial form estimates.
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
namespace UnifiedTheory.Audit.WilsonPlaneFormChecks
open Finset
open scoped RealInnerProductSpace


theorem shared_midpoint (x y z : ℝ) :
    (x-y)^2/2 + 2*(z-(x+y)/2)^2 = (z-x)^2+(z-y)^2 := by ring

theorem midpoint_slots {ι : Type*} (s : Finset ι) (x y z : ι → ℝ) :
    (∑ i ∈ s, (x i-y i)^2/2) + (∑ i ∈ s, 2*(z i-(x i+y i)/2)^2) =
    (∑ i ∈ s, (z i-x i)^2) + (∑ i ∈ s, (z i-y i)^2) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => shared_midpoint (x i) (y i) (z i))

theorem twist_linear (b a c d w x y z s : ℝ) (hs : 0 < s) :
   s*((b/s)*w-((-a)/s*x+(-c)/s*y+(-d)/s*z)) = b*w+a*x+c*y+d*z := by
  field_simp
  ring

theorem twist_price (b s a : ℝ) (hb : 0 < b) (hs : 0 ≤ s)
    (ha : s^2 = b^2+a) (hp : 0 ≤ a) :
    b ≤ s ∧ s-b ≤ a/(2*b) := by
  constructor
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s-b)]

theorem twist_kernel (b s r : ℝ) (h : b ≤ s) (hr : r ≤ 1) :
    s*r-b ≤ (s-b)+b*(r-1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

theorem twice_product (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem equal_norm_trace {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hn : ∑ i ∈ s, (x i)^2 = ∑ i ∈ s, (y i)^2) :
    (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, (x i)^2 := by
  have h : 2*(∑ i ∈ s, x i*y i) ≤
      (∑ i ∈ s, (x i)^2)+(∑ i ∈ s, (y i)^2) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => by nlinarith [twice_product (x i) (y i)])
  linarith

theorem detour_square (p x y z : ℝ) :
    (p+x+y+z)^2 ≤ 4*(p^2+x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (p-x), sq_nonneg (y-z), sq_nonneg (p+x-y-z)]

theorem connection_error (x d a : ℝ) :
    (x+2*d*a)^2 ≤ 2*x^2 + 8*d^2*a^2 := by
  nlinarith [sq_nonneg (x-2*d*a)]

theorem budget (e D M : ℝ) (he : 0 ≤ e) (hm : 0 ≤ M) :
    3*((e/12)*(2*D+M)+(e/6)*(D+M)) ≤ e*(D+M) := by
  nlinarith [mul_nonneg he hm]

theorem signed_triple (a b c d e f g h i : ℝ) :
    a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) =
    d*(h*c-i*b)+e*(i*a-g*c)+f*(g*b-h*a) := by ring

theorem symmetric_schur {ι : Type*} (s : Finset ι) (A : ι → ι → ℝ)
    (u : ι → ℝ) (M : ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (hm : ∀ i, ∑ j ∈ s, A i j ≤ M) :
    (∑ i ∈ s, ∑ j ∈ s, A i j*u i*u j) ≤ M*(∑ i ∈ s, (u i)^2) := by
  have h1 : (∑ i ∈ s, ∑ j ∈ s, A i j * (u i)^2) ≤ M*(∑ i ∈ s, (u i)^2) := by
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)
  have h2 : (∑ i ∈ s, ∑ j ∈ s, A i j * (u j)^2) ≤ M*(∑ i ∈ s, (u i)^2) := by
    rw [sum_comm]
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_trans (sum_le_sum (fun j _ => le_of_eq (hs j i))) (hm i)
  have h3 : 2*(∑ i ∈ s, ∑ j ∈ s, A i j*u i*u j) ≤
      (∑ i ∈ s, ∑ j ∈ s, A i j*(u i)^2)+(∑ i ∈ s, ∑ j ∈ s, A i j*(u j)^2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun j _ => ?_)
    nlinarith [mul_nonneg (hn i j) (sq_nonneg (u i-u j))]
  linarith

theorem subgaussian_chernoff (t a c L : ℝ) (ht : 4*c*L*t = a)
    (h : 2*c*L ≤ a) (hp : 0 ≤ t) :
    c*t*L+c*t^2*L-t*a ≤ -t*a/4 := by
  nlinarith [congrArg (fun w : ℝ => w*t) ht, mul_le_mul_of_nonneg_right h hp]

theorem moment_row (L b e k : ℝ) (hk : 0 < k) (h : 2*k*L^2 ≤ e*b) :
    L^2-e*b/k ≤ -(e*b)/(2*k) := by
  field_simp
  nlinarith

theorem signed_margin (m d a c p : ℝ) (hc : 0 ≤ c)
    (h : m+d/2000+c-a ≤ d/4000+p) : m ≤ a-d/4000+p := by
  linarith

theorem averaging_gain (m t a x : ℝ) (hm : 2*m ≤ t+a)
    (ha : a ≤ m+x) : m ≤ t+x := by linarith

end UnifiedTheory.Audit.WilsonPlaneFormChecks
