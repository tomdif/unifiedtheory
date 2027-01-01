/-
  Marked band estimates, nodal cross terms and midpoint domination.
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
namespace UnifiedTheory.Audit.WilsonFiniteBandEstimates
open Finset
open scoped RealInnerProductSpace

theorem split_cross (q r s c α β : ℝ) (hq : q ≤ 1) (ha : 0 < α) (hb : 0 < β)
    (hp : α*(r-q) = β*c) (hn : β*(s-q) = α*c)
    (hr : r ≤ 1) (hs : s ≤ 1) :
    c ≤ 1-q := by
  by_cases hc : 0 ≤ c
  · rcases le_total α β with h|h
    · apply le_of_mul_le_mul_left _ ha
      nlinarith [mul_le_mul_of_nonneg_right h hc, mul_le_mul_of_nonneg_left hr ha.le]
    · apply le_of_mul_le_mul_left _ hb
      nlinarith [mul_le_mul_of_nonneg_right h hc, mul_le_mul_of_nonneg_left hs hb.le]
  · linarith

theorem tilted_square (z r k f g : ℝ) (hz : 0 < z) (hr : 0 < r) (hk : 0 < k) :
    (k^2/z) * (z*f*g/(r*k))^2 = z/r^2 * f^2*g^2 := by
  field_simp

theorem midpoint_cancel (u x y : ℝ) (hx : u ≤ x^2) (hy : u ≤ y^2)
    (px : 0 ≤ x) (py : 0 ≤ y) :
    u ≤ x*y := by
  rcases le_total x y with h|h
  · nlinarith
  · nlinarith

theorem reweight_image (c z l p m : ℝ) (hc : 0 < c) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hl : c ≤ l) (h : m ≤ z*p) :
    m ≤ z/c*(l*p) := by
  apply le_trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hz hp)]

theorem midpoint_energy (q c x y w : ℝ) (hc : c ≤ 1-q)
    (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hw : 0 ≤ w) (ho : x*y*w ≤ c) :
    w/4 ≤ 1-q := by
  nlinarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ x*y by nlinarith) hw]

theorem mean_pair (x y w : ℝ) (hw : 0 ≤ w) :
    w*x*y ≤ (w*x^2 + w*y^2)/2 := by
  nlinarith [mul_nonneg hw (sq_nonneg (x-y))]

theorem complementary_product (p q r s : ℝ)
    (hr : r ≤ q+(1-q)*p) (hs : s ≤ q+(1-q)*(1-p))
    (pr : 0 ≤ r) (ps : 0 ≤ s) :
    r*s ≤ ((1+q)/2)^2 := by
  have h : r+s ≤ 1+q := by linarith
  have h' := mul_self_le_mul_self (add_nonneg pr ps) h
  nlinarith [sq_nonneg (r-s)]

theorem tape_loss (r s : ℝ) (hr : r ≤ 1) (hs : s ≤ 1) :
    r+s-1 ≤ r*s := by nlinarith

theorem tape_average {ι : Type*} (I : Finset ι) (p r s : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hn : ∑ i ∈ I, p i = 1)
    (hr : ∀ i ∈ I, r i ≤ 1) (hs : ∀ i ∈ I, s i ≤ 1)
    (ha : 925/1000 < ∑ i ∈ I, p i*r i) (hb : 925/1000 < ∑ i ∈ I, p i*s i) :
    85/100 < ∑ i ∈ I, p i*(r i*s i) := by
  have h : ∑ i ∈ I, (p i*r i+p i*s i-p i) ≤ ∑ i ∈ I, p i*(r i*s i) := by
    apply sum_le_sum
    intro i hi
    nlinarith [mul_le_mul_of_nonneg_left (tape_loss _ _ (hr i hi) (hs i hi)) (hp i hi)]
  rw [sum_sub_distrib, sum_add_distrib, hn] at h
  linarith

theorem slow_margin (x : ℝ) (hx : x^2 ≥ (255/256)^2*(85/100)) (hp : 0 ≤ x) :
    915/1000 < x := by nlinarith

theorem fast_margin (x y : ℝ) (hx : x ≤ 8985/10000) (hy : y ≤ x*(101/100)) :
    y < 91/100 := by linarith

theorem read_margin (d : ℝ) (h : d ≤ 51/100) :
    d+7*(1/100) < 65/100 := by linarith

theorem slice_erosion (d : ℝ) (h : d ≤ 1/2) :
    d+32768*(1/1000000) < 60/100 := by linarith

theorem tilted_total {ι : Type*} (I : Finset ι) (f : ι → ℝ) (k : ι → ι → ℝ)
    (z r : ℝ) (hz : 0 < z) (hr : 0 < r) (hk : ∀ i j, 0 < k i j)
    (hu : ∑ i ∈ I, (f i)^2 = 1) :
    (∑ i ∈ I, ∑ j ∈ I, (k i j)^2/z * (z*f i*f j/(r*k i j))^2) = z/r^2 := by
  simp_rw [tilted_square z r _ _ _ hz hr (hk _ _)]
  simp_rw [← Finset.mul_sum, hu, mul_one]
  rw [← Finset.mul_sum, hu, mul_one]

theorem overlap_sum {ι : Type*} (I : Finset ι) (f g w : ι → ℝ)
    (c : ℝ) (hc : 0 < c) (hw : ∑ i ∈ I, w i = 1)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hg : ∀ i ∈ I, 0 ≤ g i)
    (ha : ∀ i ∈ I, w i ≤ c*(f i)^2)
    (hb : ∀ i ∈ I, w i ≤ c*(g i)^2) :
    1/c ≤ ∑ i ∈ I, f i*g i := by
  rw [div_le_iff₀ hc, mul_comm, Finset.mul_sum, ← hw]
  apply Finset.sum_le_sum
  intro i hi
  have h : w i / c ≤ f i * g i := by
    apply midpoint_cancel
    · rw [div_le_iff₀ hc, mul_comm]
      exact ha i hi
    · rw [div_le_iff₀ hc, mul_comm]
      exact hb i hi
    · exact hf i hi
    · exact hg i hi
  rw [div_le_iff₀ hc, mul_comm] at h
  exact h

theorem dyadic_density_step (f f' a z z' v : ℝ) (hv : 0 < v)
    (hf : f = a + z) (hf' : f' = 2*a + z') (hz' : 0 ≤ z') :
    f/v - f'/(2*v) ≤ z/v := by
  field_simp
  linarith

end UnifiedTheory.Audit.WilsonFiniteBandEstimates
