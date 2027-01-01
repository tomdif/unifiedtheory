/-
Finite inequalities from WILSON_ONE_BIT_PRESSURE.
The kernel representation, Gaussian integration and transfer applications
are separate analytic steps.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonOneBitPressure

theorem diagonal_variance {ι : Type*} (t : Finset ι) (w f : ι → ℝ) (m : ℝ)
    (hp : ∑ i ∈ t, w i = 1) (hm : ∑ i ∈ t, w i * f i = m) :
    ∑ i ∈ t, w i * (f i-m)^2 = (∑ i ∈ t, w i * f i^2) - m^2 := by
  calc
    _ = ∑ i ∈ t, (w i*f i^2 - w i*f i*(2*m) + w i*m^2) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp, hm]
      ring

theorem separate_vacuum (a b x v : ℝ) (ha : 0 ≤ a)
    (hs : a + b = 1) (h : (a*x)^2 ≤ b*(v-a*x^2)) :
    (a*x)^2 ≤ a*b*v := by
  have hu : a*x^2 ≤ b*v := by
    nlinarith [congrArg (fun t => a*x^2*t) hs]
  nlinarith [mul_le_mul_of_nonneg_left hu ha]

theorem square_chord_left (x t : ℝ) (hx : 0 ≤ x) (h : x ≤ t) (ht : 0 < t) :
    (x/t)^2*(t*(1-t)) ≤ x*(1-x) := by
  field_simp
  nlinarith

theorem square_chord_right (x t : ℝ) (hx : x ≤ 1) (h : t ≤ x) (ht : t < 1) :
    ((1-x)/(1-t))^2*(t*(1-t)) ≤ x*(1-x) := by
  have hh := sub_pos.mpr ht
  field_simp
  nlinarith

theorem chord_loss (a b z u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = 1) (hz : z^2 = a*b) (hz' : 0 < z) :
    z * (1-u/(2*a)-u/(2*b)) = z-u/(2*z) := by
  field_simp
  rw [hz]
  nlinarith [congrArg (fun t => a*b*u*t) hs]

theorem combine (s d q g x p r : ℝ)
    (hc : s*d - g/2 ≤ x) (ht : x ≤ p+s*q) (hg : p ≤ r/2) :
    2*s*(d-q) ≤ g+r := by linarith

theorem completed_square (u c p a : ℝ) (h : a = c + p^2*c^2/4) :
    a+u^2-c*(1+p*u) = (u-c*p/2)^2 := by rw [h]; ring

theorem increasing_product (x y : ℝ)
    (h : x ≤ y) (hy : y ≤ 1/3) :
    x*(1-x)^2 ≤ y*(1-y)^2 := by
  have h1 : 0 ≤ (1-y)*(1-3*y) := by
    exact mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (y-x)*(2-x-2*y) := by
    exact mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (y-x)*((1-y)*(1-3*y)+(y-x)*(2-x-2*y)) :=
    mul_nonneg (by linarith) (add_nonneg h1 h2)
  linarith

theorem small_constant :
    (22:ℝ)/7 < (2036/1000)^2 - 1 ∧
    (17:ℝ)/1000*(3036/1000)^2 < 16*(1/100)*(99/100)^2 := by norm_num

theorem large_constant (d x y : ℝ) (hd : 1/3 ≤ d)
    (hx : 0 ≤ x) (h : x ≤ 3*y) :
    17/1000*x^2 ≤ 4*d*y^2 := by
  have h' : x^2 ≤ (3*y)^2 := by nlinarith [mul_self_le_mul_self hx h]
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg y), sq_nonneg y]

theorem omitted_rank (a c k q : ℝ) (hk : 0 ≤ k) (h : q ≤ a*(c-k*a)) :
    4*k*q ≤ c^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hk, sq_nonneg (c-2*k*a)]

theorem omitted_cost (k c q : ℝ) (hk : 0 < k) (hc : 2500*c^2 ≤ k)
    (h : 4*k*q ≤ c^2) : q ≤ 1/10000 := by
  apply le_of_mul_le_mul_left _ hk
  linarith

theorem reduced_constant :
    (137:ℝ)/10000 < (9/10)^2*(17/1000) ∧ (1:ℝ)/99 < 102/10000 := by norm_num

theorem sign_det (a b c d : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    4*(a^2*d^2-b^2*c^2) = 4*(a*d-b*c)*(a*d+b*c) ∧
    a*d+b*c ≤ 1/2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (a-d), sq_nonneg (b-c)]

theorem sign_bound (p q : ℝ) (hp : 1/2 ≤ p) (h : p ≤ q) :
    q*(1-q) ≤ p*(1-p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ p+q-1 by linarith)]

end UnifiedTheory.Audit.WilsonOneBitPressure
