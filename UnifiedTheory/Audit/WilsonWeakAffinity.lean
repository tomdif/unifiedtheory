/-
Scalar and finite-sum checks for WILSON_WEAK_AFFINITY.md.
No reflection or infinite-volume conclusion is postulated here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonWeakAffinity

theorem tensor_step (n : ℝ) (hn : 0 ≤ n) :
    (n+2)/(2*(n+1))+n/(2*(n+1))=1 := by
  field_simp
  ring

theorem endpoint_variance (p q m : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    p*q ≤ p*m^2 + q*(1-m)^2 := by
  have t : 0 ≤ p*m^2 + q*(1-m)^2 := by positivity
  have h := mul_le_mul_of_nonneg_right hs t
  linarith [sq_nonneg (p*m - q*(1-m))]

theorem variance_identity {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (h : ∑ i, p i = 1) (m : ℝ) (hm : ∑ i, p i * x i = m) :
    (∑ i, p i*(x i - m)^2) = (∑ i, p i*(x i)^2)-m^2 := by
  calc
    (∑ i, p i*(x i-m)^2) =
        ∑ i, (p i * x i^2 - 2*m*(p i*x i) + m^2 * p i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, h]; ring

theorem character_price (p q t g : ℝ)
    (ht : 0 ≤ t) (hp : t ≤ p) (hq : g^4*t^25/64 ≤ q) :
    g^4*t^26/64 ≤ p*q := by
  have h := mul_le_mul hp hq (by positivity) (by linarith : 0 ≤ p)
  linarith

theorem bump_cost (h a d c : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 0 ≤ a) (h1 : a ≤ c*d)
    (h2 : d^2 ≤ 8*(1-h)) : a^2 ≤ 8*c^2*(1-h) := by
  have t := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ c*d+a by positivity)]

theorem exterior (r p : ℝ) (hr : r ≤ 1) (hp : p*(1+r) ≤ r) :
    (1-p)*r^2+p ≤ r := by
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hr)]

theorem posterior (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4*a^2*b^2/(a^2+b^2) ≤ 2*a*b := by
  rw [div_le_iff₀ (by positivity : 0 < a^2+b^2)]
  linarith [mul_nonneg (by positivity : 0 ≤ a*b) (sq_nonneg (a-b))]

theorem joint_chord (n k a t : ℝ) (hn : n ≤ k) (ht : 0 ≤ t)
    (h : a ≤ n*t) : a ≤ k*t :=
  le_trans h (mul_le_mul_of_nonneg_right hn ht)

theorem score_lower (a e cost : ℝ) (h1 : a ≤ cost + e) (h2 : 2*e ≤ a) :
    a/2 ≤ cost := by linarith

theorem integrated_second (a g v t : ℝ) (hg : 0 < g)
    (h : a^2*g^8*v ≤ g*t) : a^2*g^7*v ≤ t := by
  apply le_of_mul_le_mul_left _ hg
  linarith

theorem kl_swap (ratio average entropy affinity : ℝ)
    (h : entropy = average + ratio)
    (r : ratio ≤ 0) (j : -2*affinity ≤ entropy) :
    -2*affinity ≤ average := by linarith

end UnifiedTheory.Audit.WilsonWeakAffinity

