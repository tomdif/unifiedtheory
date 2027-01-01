/-
  Thermal pair weights, trace deficit, and earlier-clock inequalities.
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
namespace UnifiedTheory.Audit.WilsonThermalRateBounds
open Finset
open scoped RealInnerProductSpace


theorem adjacent_weight (r t : ℝ) : 1+r*t-(r+t)=(1-r)*(1-t) := by ring

theorem cosine_weight (r t : ℝ) :
    1+r^2-2*r*t = (1-r)^2+2*r*(1-t) := by ring

theorem reverse_covariance {ι : Type*} [Fintype ι] (p a b : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (h : ∀ i j, (a i - a j) * (b i - b j) ≤ 0) :
    ∑ i, p i * (a i * b i) ≤ (∑ i, p i*a i) * ∑ i, p i*b i := by
  have he : ∀ i j, p i * (a i * b i) * p j + p i * (p j * (a j * b j)) ≤
             (p i * a i) * (p j * b j) + (p i * b i) * (p j * a j) := by
    intro i j
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (hp j)) (h i j)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => he i j))
  simp only [sum_add_distrib, ← Finset.mul_sum, hn, mul_one, ← Finset.sum_mul, one_mul] at hs
  nlinarith only [hs]

theorem geometric_tail (r t x n d : ℝ) (ha : r ≤ 1)
    (hz : t ≤ 1) (hx : 0 ≤ x) (ht : 0 ≤ t) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (h : n*x*t ≤ r*(1-t)) :
    n*d*x*(1+r*t) ≤ n*d*x*(1-t)+(x^2+2*r*d)*(1-t) := by
  have h₁ : n*x*t*(1+r) ≤ 2*r*(1-t) := by
    nlinarith only [h, mul_nonneg (mul_nonneg (mul_nonneg hn hx) ht) (sub_nonneg.mpr ha)]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hd, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hz)]

theorem pair_stationary (x d y : ℝ) (h : y^2 = 2*d) :
    2*(y-d)*x ≤ x^2+2*(1-x)*d := by nlinarith [sq_nonneg (x-y)]

theorem pair_endpoint (x d : ℝ) (hx : x ≤ 1) (hd : 1 ≤ 2*d) :
    x ≤ x^2+2*(1-x)*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd)]

theorem adjacent_rayleigh (P Q A D S : ℝ)
    (hP : 0 < P) (hS : 0 < S) (hA : 0 < A)
    (hl : P ≤ S*Q) (hu : Q ≤ P*(A*D)) : 1/(A*S) ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hP
  nlinarith only [hl,mul_le_mul_of_nonneg_left hu hS.le]

theorem normalized_deficit (t a w : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    t*a*w*(1-w) ≤ t*a*(1-w) := by
  nlinarith only [mul_nonneg (mul_nonneg ht ha) (sq_nonneg (1-w))]

theorem loss_after_exceptions (y x e : ℝ) (he : 0 < e)
    (h : e*(x-y) ≤ y) : e/(1+e)*x ≤ y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem trace_drop (x y e : ℝ) (he : 0 < e)
    (h : e/(1+e)*(x-1) ≤ x-y) : (1+e)*(y-1) ≤ x-1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  linarith

theorem earlier_ratio (x y z t : ℝ) (hx : 0 < x) (ht : 0 ≤ t)
    (hl : t*x ≤ y) (hc : y*y ≤ z*x) : t^2*x ≤ z := by
  apply le_of_mul_le_mul_right _ hx
  nlinarith only [hc,mul_self_le_mul_self (mul_nonneg ht hx.le) hl]

theorem budget_difference (x u t : ℝ) :
    (1+t*x)^2*(1+u) - (1+t*u)^2*(1+x) =
    (x-u)*((2*t-1)+t^2*(x+u+x*u)) := by ring

theorem earlier_budget (x u y t : ℝ) (hu : 0 ≤ u) (ht : 1 ≤ t)
    (hl : t*x ≤ y) (hc : (1+y)^2*(1+u) ≤ (1+t*u)^2*(1+x)) :
    x ≤ u := by
  by_contra! h
  have hx : 0 < x := by linarith
  have ht' : 0 < t := by linarith
  have ha : 0 < 2*t-1 := by linarith
  have hb : 0 < (x-u)*((2*t-1)+t^2*(x+u+x*u)) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  rw [← budget_difference] at hb
  have hd := mul_self_le_mul_self (show 0 ≤ 1+t*x by positivity)
      (show 1+t*x ≤ 1+y by linarith)
  nlinarith only [hb, hc, mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+u by positivity)]

end UnifiedTheory.Audit.WilsonThermalRateBounds

