/-
  Elementary bounds in the all-depth transverse response estimate.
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
namespace UnifiedTheory.Audit.WilsonVelocitySymbolChecks
open Finset
open scoped RealInnerProductSpace

theorem omit_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    0 ≤ 1-(x+y)/2+x*y/3 ∧
    0 ≤ 1-(1-(x+y)/2+x*y/3) ∧
    1-(1-(x+y)/2+x*y/3) ≤ (x+y)/2 := by
  have hm := mul_nonneg hx hy
  have hxy := mul_le_mul_of_nonneg_left (show y ≤ 1 by linarith) hx
  constructor
  · linarith
  constructor <;> linarith

theorem transverse_pair (a b c d : ℝ) :
    -(a^2*d^2+b^2*c^2) ≤ 2*(a*c)*(b*d) := by
  nlinarith [sq_nonneg (a*d+b*c)]

theorem diagonal_loss (u v w : ℝ) (hv : 7/8 ≤ v)
    (hw : 2*(1+v)*w ≤ u) (hw0 : 0 ≤ w) :
    w ≤ 4*u/15 := by nlinarith [mul_le_mul_of_nonneg_right hv hw0]

theorem alias_positive (u : ℝ) (h0 : 0 ≤ u) (h : u ≤ 1/5) :
    19*u/15 + u^2/2 < 1/2 ∧
    19*u/15 + u^2/2 ≤ (19/15+1/10)*u := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h h0]

theorem principal_loss (u a : ℝ) (hu : 0 ≤ u) (hm : u ≤ 1/5)
    (ha : 1-19*u/15-u^2/2 ≤ a) :
    a*(1-a) ≤ 19*u/15 := by
  let z := 19*u/15+u^2/2
  have hz : z < 1/2 := (alias_positive u hu hm).1
  have hza : 1-z ≤ a := by unfold z; linarith
  have hna : z ≤ a := by linarith
  have hmon : a*(1-a) ≤ z*(1-z) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hza) (sub_nonneg.mpr hna)]
  have hzz : 19*u/15 ≤ z := by unfold z; nlinarith
  have hsq : (19*u/15)^2 ≤ z^2 := by nlinarith
  unfold z at *
  linarith [sq_nonneg u]

theorem product_identity (b : ℕ → ℝ) (n : ℕ) (hb : b 0 = 1) :
    b n*(1-b n) = ∑ i ∈ range n, b n*(b i-b (i+1)) := by
  rw [← mul_sum, sum_range_sub' b, hb]

theorem principal_product (A B a u t w : ℝ)
    (hB : 0 ≤ B) (ha : a ≤ 1) (hA : A ≤ B*a)
    (hl : a*(1-a) ≤ 19*u/15) (ht : 16*u ≤ t*w) :
    A*(B-B*a) ≤ 19*t/240*(w*B^2) := by
  have h : 0 ≤ B-B*a := by nlinarith
  calc
    _ ≤ B*a*(B-B*a) := mul_le_mul_of_nonneg_right hA h
    _ = B^2*(a*(1-a)) := by ring
    _ ≤ B^2*(19*(t*w/16)/15) :=
        mul_le_mul_of_nonneg_left (hl.trans (by linarith)) (sq_nonneg _)
    _ = _ := by ring

theorem principal_whole (s : ℝ) (hs : s ≤ 4/15) :
    1/2 < 1-(19/15+1/10)*s := by linarith

theorem principal_comparison (z A : ℝ) (ha : 1/2 ≤ A) (h : A ≤ z) :
    z*(1-z) ≤ A*(1-A) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+A-1 by linarith)]

theorem small_t (z t v s : ℝ) (ht : 0 ≤ t) (hs : 1 ≤ s)
    (hl : z*(1-z) ≤ 19*t/240*s) (hv : 10*t/121*s ≤ t*v) :
    t/300 ≤ t*v-z*(1-z) := by nlinarith [mul_le_mul_of_nonneg_left hs ht]

theorem large_t (z t v : ℝ) (ht : 16/5 ≤ t) (hv : 10/121 ≤ v) :
    t/300 ≤ t*v-z*(1-z) := by nlinarith [sq_nonneg (z-1/2)]

theorem surplus (z t v : ℝ) (hz : z ≤ 1) (ht : 0 ≤ t)
    (h : t/300 ≤ t*v-z*(1-z)) :
    z*(1+t/300) ≤ z^2+t*v := by nlinarith

theorem transverse_norm (z t v N x y : ℝ)
    (ht : 0 < t) (hn : 0 ≤ N) (hz : z ≤ 1)
    (h : t/300 ≤ t*v-z*(1-z)) (hx : x*t ≤ N*z)
    (hy : z^2+t*v ≤ y*t) :
    x ≤ (N/(1+t/300))*y := by
  have h' := (surplus z t v hz ht.le h).trans hy
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = x*t*(1+t/300) := by ring
    _ ≤ N*z*(1+t/300) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = N*(z*(1+t/300)) := by ring
    _ ≤ N*(y*t) := mul_le_mul_of_nonneg_left h' hn
    _ = _ := by ring

theorem margin (w : ℝ) (h : 0 ≤ w) (hm : w ≤ 16) :
    (1/(1+w/300))^2 ≤ 1-w/200 := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h2 : w^2 ≤ 16*w := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hm (sq_nonneg w)
  nlinarith

theorem damping_split (w l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hs : l+t = 1) (hw : 0 ≤ w) :
    (1-w/200)*t+(1-w/20)*l+w/2000*t+w/2000 ≤ 1-w/1000 := by
  nlinarith [mul_nonneg hw hl, mul_nonneg hw ht]

theorem rank_one_null (p q x y : ℝ) :
    (p*x)^2+2*(p*y)*(q*x)+(q*y)^2-((p*x)+(q*y))^2 = 0 := by ring

theorem lift_diag (a c d e : ℝ) (h : 0 < e)
    (hd : e ≤ a+d/2) (hc : a ≤ c) :
    e/2 ≤ a-(a-e/2) ∧ 3*e/2 ≤ a+d+(a-e/2) ∧ 0 ≤ c-(a-e/2) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem gram_cross (x y a e : ℝ) (he : 0 ≤ e) (ha : e ≤ a) :
    e/2*(x^2+y^2) ≤ a*(x^2+y^2)+2*(a-e/2)*x*y := by
  nlinarith [mul_nonneg (show 0 ≤ a-e/2 by linarith) (sq_nonneg (x+y))]

theorem dual_bridge (z : ℝ) (hz : 0 ≤ z) :
    (1+z)^2*(1-z) ≤ 1+z := by
  nlinarith [mul_nonneg hz (sq_nonneg z),sq_nonneg z]

theorem price_recovery (cost x y err : ℝ) (ha : 2*cost ≤ x+y)
    (hb : y ≤ cost+err) : cost ≤ x+err := by linarith

end UnifiedTheory.Audit.WilsonVelocitySymbolChecks
