import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar summations in the stationary curvature and physical Green estimates. -/
open Finset
namespace UnifiedTheory.Audit.WilsonHolderGreens

theorem telescope (q : ℝ) (n : ℕ) :
    (1-q)*(∑ i ∈ range n, q^i)=1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem decay_sum (q : ℝ) (n : ℕ) (hq : 0 ≤ q) :
    (1-q)*(∑ i ∈ range n, q^i) ≤ 1 := by
  rw [telescope]
  exact sub_le_self _ (pow_nonneg hq n)

theorem nonlinear_bound (a b q : ℝ) (x : ℕ → ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hsmall : 4*b*a ≤ 1-q)
    (hx : ∀ m, 0 ≤ x m)
    (hstep : ∀ m, x m ≤ a+b*∑ i ∈ range m, q^i*(x i)^2) :
    ∀ m, x m ≤ 2*a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have maj : ∑ i ∈ range n, q^i*(x i)^2 ≤ (∑ i ∈ range n, q^i)*(2*a)^2 := by
      rw [sum_mul]
      refine sum_le_sum (fun i hi => ?_)
      have hi' := ih i (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i) hi' 2) (pow_nonneg hq i)
    have nn : 0 ≤ ∑ i ∈ range n, q^i := sum_nonneg (fun i _ => pow_nonneg hq i)
    have p := (mul_le_mul_of_nonneg_right hsmall nn).trans (decay_sum q n hq)
    calc
      x n ≤ a+b*∑ i ∈ range n, q^i*(x i)^2 := hstep n
      _ ≤ a+b*((∑ i ∈ range n, q^i)*(2*a)^2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left maj hb) a
      _ ≤ 2*a := by linarith [mul_le_mul_of_nonneg_left p ha]

theorem word_gain (p r : ℝ) (k : ℕ) (hp : 0 ≤ p) (h : 2*p ≤ 1)
    (hr : 0 ≤ r) (hb : r ≤ 1/4) : r*(2*p)^k ≤ 1/4 :=
  (mul_le_of_le_one_right hr
    (pow_le_one₀ (mul_nonneg (by norm_num) hp) h)).trans hb

theorem weighted_oscillation (z c a e : ℝ)
    (hz : 0 ≤ z) (ha : 4*c ≤ a) (he : 0 ≤ e) :
    c*z*e ≤ (a*z/4)*e := by
  apply mul_le_mul_of_nonneg_right _ he
  linarith [mul_le_mul_of_nonneg_right ha hz]

theorem exterior_prices (u v p q r : ℝ)
    (hout : v ≤ u-p+r/4) (hnear : r ≤ p) (hmiss : q ≤ v+r/4) :
    q+r/2 ≤ u := by linarith

theorem overlap_gain (x t : ℝ) :
    (x^2*t)*(x^2*t)=x^4*t^2 := by ring

theorem schur_scaling (b c x t : ℝ) (hb : b ≤ x^2*t)
    (hc : c*x^2 ≤ t) (hn : 0 ≤ c) (ht : 0 ≤ t) :
    b*c ≤ t^2 := by
  linarith [mul_le_mul_of_nonneg_right hb hn, mul_le_mul_of_nonneg_right hc ht]

theorem scalar_convolution {ι : Type*} (s : Finset ι) (w : ι → ι → ℝ)
    (x : ι → ℝ) (m : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ m)
    (hc : ∀ j ∈ s, ∑ i ∈ s, w i j ≤ m) :
    ∑ i ∈ s, ∑ j ∈ s, w i j*x i*x j ≤ m*∑ i ∈ s, (x i)^2 := by
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, w i j*(x i)^2 ≤ m*∑ i ∈ s, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, w i j*(x j)^2 ≤ m*∑ j ∈ s, (x j)^2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  have mid : 2*(∑ i ∈ s, ∑ j ∈ s, w i j*x i*x j) ≤
      (∑ i ∈ s, ∑ j ∈ s, w i j*(x i)^2)+(∑ i ∈ s, ∑ j ∈ s, w i j*(x j)^2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun j hj => ?_)
    linarith [mul_nonneg (hw i hi j hj) (sq_nonneg (x i-x j))]
  linarith

theorem normalized_link_sum (b a x : ℝ) : b*(a*x)^2=b*a^2*x^2 := by ring

theorem radius_half : (35:ℝ)/18 < 2 := by norm_num

end UnifiedTheory.Audit.WilsonHolderGreens

