/-
  Separated transfer intervals, changing reference laws and conditional information.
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
namespace UnifiedTheory.Audit.WilsonSeparatedRingInformation
open Finset
open scoped RealInnerProductSpace

theorem psd_kernel_bound (a d k : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : k^2 ≤ a*d) : k ≤ Real.sqrt a*Real.sqrt d := by
  have heq : (Real.sqrt a*Real.sqrt d)^2 = a*d := by
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd]
  nlinarith only [h,heq,show 0 ≤ Real.sqrt a*Real.sqrt d by positivity]

theorem cross_cost (a b c d : ℝ)
    (ha : a^2 ≤ c*d) (hb : b^2 ≤ d*c) : a*b ≤ c*d := by
  nlinarith [sq_nonneg (a-b)]

theorem sum_bridge_bound {ι : Type*} (s : Finset ι) (a b f : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ f i) (hb : ∀ i ∈ s, f i ≤ 1) :
    (∑ i ∈ s, (f i*a i)*b i)^2 ≤
       (∑ i ∈ s, f i*(a i)^2)*(∑ i ∈ s, (b i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i*a i) b
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [ha i hi,hb i hi]) (sq_nonneg _)

theorem simultaneous_product {ι : Type*} (s : Finset ι) (x a b : ι → ℝ)
    (hx : ∀ i ∈ s, x i ^ 2 ≤ a i*b i) :
    (∏ i ∈ s, x i)^2 ≤ (∏ i ∈ s, a i)*(∏ i ∈ s, b i) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => sq_nonneg _) hx

theorem information (XW XY YW full cond : ℝ)
    (h : XW+cond=XY+YW) (ha : 0≤XW) (hb : YW ≤ full) :
    cond ≤ XY+full := by linarith

theorem three_shortenings (A B C x y z w : ℝ)
    (hx : x^2 ≤ A*y) (hy : y^2 ≤ B*z) (hz : z^2 ≤ C*w) :
    x^8 ≤ A^4*B^2*C*w := by
  have h1 := pow_le_pow_left₀ (sq_nonneg x) hx 2
  rw [mul_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  have h3 := pow_le_pow_left₀ (sq_nonneg (x^2)) h2 2
  rw [mul_pow,mul_pow] at h3
  linarith only [h3, mul_le_mul_of_nonneg_left hz
    (show 0 ≤ A^4*B^2 by positivity)]

theorem upper_event (P H m q : ℝ) (hh : 0 < H)
    (hp : m^8 ≤ P*q) (hb : 0 ≤ P) (hc : q*H ≤ 1) :
    m^8 ≤ P/H := by
  rw [le_div_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hp hh.le,
                     mul_le_mul_of_nonneg_left hc hb]

theorem ring_chain (a b c I : ℝ)
    (h0 : a ≤ b) (h1 : I ≤ a + c) : I ≤ b + c := by linarith

theorem lifted_mass (p a b : ℝ) (ha : 0 ≤ a)
    (h : p ≤ a*b) (hc : b ≤ 1) : p ≤ a := by
  linarith [mul_le_mul_of_nonneg_left hc ha]

end UnifiedTheory.Audit.WilsonSeparatedRingInformation
