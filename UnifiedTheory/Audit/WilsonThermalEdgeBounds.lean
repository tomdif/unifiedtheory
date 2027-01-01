/-
  Algebra in the finite-volume comparison and the spectral filters.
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
namespace UnifiedTheory.Audit.WilsonThermalEdgeBounds
open Finset
open scoped RealInnerProductSpace


theorem spatial_cost (V W f g u v c : ℝ)
    (hV : 0 < V) (hW : 0 < W) (hw : V ≤ W) (hv : 0 ≤ v)
    (hu : v ≤ u) (hf : f = c*V + u) (hg : g = c*W + v) :
    0 ≤ f/V - g/W ∧ f/V - g/W ≤ u/V := by
  have e : f/V - g/W = u/V - v/W := by
    rw [hf,hg]; field_simp; ring
  rw [e]
  constructor
  · apply sub_nonneg.mpr
    exact div_le_div₀ (by linarith) hu hV hw
  · exact sub_le_self _ (div_nonneg hv hW.le)

theorem vacuum_bound (f g x y a b t ε : ℝ)
    (hf : f = t*a + x) (hg : g = t*b + y)
    (h₁ : |f-g| ≤ ε) (h₂ : |x| ≤ ε) (h₃ : |y| ≤ ε) :
    |t * (a-b)| ≤ 3*ε := by
  rw [abs_le] at *
  constructor <;> linarith

theorem logarithm_cancellation (t a b x y f g ε η : ℝ)
    (hf : f = t*a + x) (hg : g = t*b + y)
    (h₁ : |f-g| ≤ ε) (h₂ : |t*(a-b)| ≤ η) :
    |x-y| ≤ ε + η := by
  rw [abs_le] at *
  constructor <;> linarith

theorem square_tail (u v η p q : ℝ) (h : |p-q| ≤ η)
    (hpu : p ≤ u) (hup : u - p ≤ u^2/2)
    (hqv : q ≤ v) (hvq : v - q ≤ v^2/2) :
    |u-v| ≤ η + (u^2 + v^2)/2 := by
  rw [abs_le] at *
  constructor <;> linarith [sq_nonneg u,sq_nonneg v]

theorem moment_lift (I : Finset ℕ) (c a b : ℕ → ℝ) (ε : ℝ)
    (h : ∀ j ∈ I, |a j - b j| ≤ ε) :
    |(∑ j ∈ I, c j * a j) - (∑ j ∈ I, c j * b j)| ≤
        (∑ j ∈ I, |c j|) * ε := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

theorem cheb_step (a b c R : ℝ) (ha : a ≤ R) (hb : b ≤ 15 * R)
    (hc : c ≤ 14 * b + a) (hR : 0 ≤ R) :
    c ≤ 15^2 * R := by linarith

theorem cheb_unit_step (a b c R : ℝ) (ha : a ≤ R) (hb : b ≤ 7 * R)
    (hc : c ≤ 6 * b + a) (hR : 0 ≤ R) :
    c ≤ 7^2 * R := by linarith

theorem separated_at_edge (V W left right top cap ε : ℝ)
    (hv : 0 < V) (hw : 0 < W) (hl : top ≤ left) (hr : right ≤ cap)
    (hb : |left/V - right/W| ≤ ε) :
    top ≤ V / W * cap + V*ε := by
  have e := (abs_le.mp hb).2
  have q := div_le_div_of_nonneg_right hr hw.le
  have g : left/V ≤ cap/W + ε := by linarith
  apply le_trans hl
  have p := (div_le_iff₀ hv).mp g
  calc
    left ≤ (cap/W + ε)*V := p
    _ = _ := by field_simp

theorem trace_square_lift (s x y : ℝ) (hs : 0 ≤ s) (hx : x ≤ s)
    (hx0 : 0 ≤ x) (hy : y ≤ x^2) : y ≤ s^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hs hx0)]

theorem doubling_decay (l b : ℝ)
    (hl : 4 ≤ l) (hb : b ≤ (l+1)^2/4) :
    b ≤ (25/64) * l^2 := by
  nlinarith [mul_nonneg (show 0 ≤ l-4 by linarith)
    (show 0 ≤ 9*l+4 by linarith)]

theorem tail_comparison (p q v : ℝ)
    (hq : q ≤ v) (hp : p ≤ 2*v/5) :
    p + q ≤ (7/5)*v := by linarith

theorem plaquette_projector (f a b c : ℝ)
    (hf : f ≤ 5/4) (ha : 0 ≤ a)
    (hb : b ≤ a*f) (hc : 2*c ≥ 5*a/4) :
    b ≤ 2*c := by nlinarith

theorem local_overlap (u w f : ℝ) (hu : 0 ≤ u)
    (hw : 1/4 ≤ w) (hf : u*w ≤ f) :
    u/4 ≤ f := by nlinarith

theorem stationary_rayleigh (m v a b r e : ℝ)
    (hm : 0 ≤ m)
    (ha : m/2 * ((e/4)^2*v) ≤ a)
    (hb : b ≤ r*v) (hr : 0 < r) (hb0 : 0 < b) :
    m * e^2 / (32*r) ≤ a/b := by
  rw [div_le_div_iff₀ (by positivity) hb0]
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ m * e^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ha hr.le
  linarith

theorem exponential_tail_sum (a b c d : ℝ)
    (h₁ : |a - b| ≤ d) (h₂ : |b - c| ≤ 2*d) :
    |a-c| ≤ 3*d := by
  rw [abs_le] at *
  constructor <;> linarith

theorem angle_cost (x u w : ℝ)
    (hx : 1 - x ≤ u^2/4) (hw : |u| ≤ 3*w) :
    2*(1-x) ≤ 9*w^2/2 := by
  rw [abs_le] at hw
  nlinarith [mul_nonneg (show 0 ≤ 3*w-u by linarith)
    (show 0 ≤ 3*w+u by linarith)]

theorem keep_one_level (a b c d v : ℝ)
    (ha : v/2 ≤ a) (hb : |a-b| ≤ d) (hc : b ≤ c + d)
    (hd : d ≤ v/8) : v/4 ≤ c := by
  rw [abs_le] at hb
  linarith

theorem positive_low_terms (a b c m : ℝ)
    (ha : m ≤ a) (hb : m ≤ b) (hc : c < 2*m) : c < a+b := by linarith

end UnifiedTheory.Audit.WilsonThermalEdgeBounds

