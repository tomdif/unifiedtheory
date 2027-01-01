/-
  Algebra and constants of the mixed heat information test.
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
namespace UnifiedTheory.Audit.WilsonTwoHeatBounds
open Finset
open scoped RealInnerProductSpace


theorem one_term (p a q b : ℝ) (hp : p ≠ 0) :
    -2*((b*p-a*q)/p^2)*b + 2*(a/p)*((b*p-a*q)/p^2)*q =
      -2*p*((b*p-a*q)/p^2)^2 := by
  field_simp
  ring

theorem mixed_log (p a b c : ℝ) (hp : p ≠ 0) :
    (p*c-a*b)/p^2 = c/p-(a/p)*(b/p) := by
  field_simp


theorem replica_pair (u v p : ℝ) :
    p + p - u*v - v*u = 2*(p-u*v) := by
  ring

theorem four_copies (u v p : ℝ) :
    (p+p-u*v-v*u)^2/4=(p-u*v)^2 := by
  ring

theorem normalize_times (n m a : ℝ) :
    m*n*(24^2*a)/288=2*m*n*a := by
  ring

theorem fourth_coefficient (a b : ℝ) :
    2^4*(a*b/2^4)=a*b := by ring

theorem tensor_coefficient : (16:ℝ)^2*(3/4)^2=144 := by
  norm_num

theorem loop_coefficient (k a b : ℝ) (hk : 0 ≤ k)
    (he : (2*k+1)*(a-b)=3*b) :
    ((2*k+2)*(2*k+1)/2)*(a-b)^2/(18*(k+1)^2)=b^2/((2*k+1)*(2*k+2)) := by
  have hk' : 0 < k+1 := by linarith
  have k1 : 0 < 2*k+1 := by linarith
  have k2 : 0 < 2*k+2 := by linarith
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x^2) he,
    congrArg (fun x : ℝ => x^2*(k+1)^2) he]

theorem loop_derivative (a b z : ℝ) :
    (1+z*a*b)*z-(z*b)*(z*a)=z := by ring

theorem time_integrals (m n k : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 ≤ k) :
    2*m*n/((6*m*(k+1))*(6*n*(k+1)))=1/(18*(k+1)^2) := by
  field_simp
  ring

theorem affinity_comparison (p u a b : ℝ)
    (hp : 0 ≤ p) (ha : 0 < a) (h1 : a ≤ b)
    (h2 : (1+p)*b^2 ≤ 1) (h3 : 1 < (1+u)*a^2) :
    p < u := by
  have h4 : a^2 ≤ b^2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1+p by linarith)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg a)]

theorem noise_cost (x : ℝ) (h : x^2 ≤ 2/10000000000) :
    3*x ≤ 1/20000 := by
  nlinarith [sq_nonneg (x-1/60000)]

def lower (r : ℝ) :=
  let x := r^2/576
  1-x+x^2/2-x^3/6-1/20000

theorem threshold1 :
    (1+8698/100000)*(lower (48/10))^2 > 1 ∧ lower (48/10) > 0 := by
  norm_num [lower]

theorem threshold2 :
    (1+8/100)*(lower (47/10))^2 > 1 ∧ lower (47/10) > 0 := by
  norm_num [lower]

theorem threshold3 :
    (1+7/100)*(lower (44/10))^2 > 1 ∧ lower (44/10) > 0 := by
  norm_num [lower]

theorem cut_count (n : ℝ) (hn : 0 < n) :
    (48/10)/(3*(2*n)^3)=1/(5*n^3) := by
  field_simp
  ring

theorem slab_count (n r : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    (48/10)/(4*(2*n)^3*(2*r+1))=(15/100)/((2*r+1)*n^3) := by
  field_simp
  ring

end UnifiedTheory.Audit.WilsonTwoHeatBounds
