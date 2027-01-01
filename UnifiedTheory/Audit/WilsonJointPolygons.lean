/-
Finite scalar calculations for WILSON_BENT_PATHS and WILSON_JOINT_POLYGONS.
The conditional integrals and operator hypotheses are external inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonJointPolygons

theorem two_noise_product (s t d e l : ℝ) :
    (s+l+2*d)*(t+l+2*e) =
      s*t+l*(s+t)+l^2+2*(d*t+e*s)+2*l*(d+e)+4*d*e := by ring

theorem gaussian_chord (x m : ℝ) (hx : 0 ≤ x) (hm : x ≤ m) :
    0 ≤ (m-x)*x*(m^2+m*x+x^2) := by
  have h := sub_nonneg.mpr hm
  have : 0 ≤ m := le_trans hx hm
  positivity

theorem extrapolation (x y a w t : ℝ) :
    (1+a*w*x)*(1+a*w*y)+t*w*(x-a)*(y-a) =
      1+t*w*a^2+(1-t)*a*w*(x+y)+w*(t+a^2*w)*x*y := by ring

theorem split (x y t : ℝ) (ht : 0 < t) :
    (x+y)^2 ≤ (1+t)*x^2+(1+1/t)*y^2 := by
  field_simp
  nlinarith [sq_nonneg (t*x-y)]

theorem linear_cap (x y a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a*x+b*y)^2 ≤ a*(a+b*s)*x^2+b*(b+a/s)*y^2 := by
  field_simp
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s*x-y))]

theorem mix (u v : ℝ) (h : u ≤ 0.093702) (hh : v ≤ 0.195) :
    0.3*u/0.093702+0.7*v/0.195 ≤ 1 := by
  norm_num [div_eq_mul_inv] at *
  linarith

theorem price_order (a b c d i j m n : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : 0 ≤ i) (hj : i ≤ j) (hm : 0 ≤ m) (hn : m ≤ n) :
    (a+b*j)*(i*(c+d*m)) ≤ (a+b*i)*(j*(c+d*n)) := by
  have h0 := sub_nonneg.mpr hj
  have h1 := sub_nonneg.mpr hn
  have h2 : 0 ≤ j := le_trans hi hj
  have h3 : 0 ≤ a*(j-i)*(c+d*m) := by positivity
  have h4 : 0 ≤ (a+b*i)*j*d*(n-m) := by positivity
  linarith

theorem supporting_line {ι : Type*} (s : Finset ι) (g p x u : ι → ℝ) (r : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) :
    (∑ i ∈ s, g i*x i) ≤
       r*(∑ i ∈ s, p i*x i)+∑ i ∈ s, max 0 (g i-r*p i)*u i := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  have h1 := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (g i-r*p i)) (hx i hi)
  have h2 := mul_le_mul_of_nonneg_left (hu i hi) (le_max_left 0 (g i-r*p i))
  linarith

def Good (x p : ℝ) : Prop :=
    x^2 ≤ 0.003476*p ∧ (x+0.06010)^2+0.003476*(1-p) < 0.1014889^2

theorem vertex_zero : Good 0 0 := by norm_num [Good]
theorem vertex_one : Good 0.015962601 0.073315707 := by norm_num [Good]
theorem vertex_two : Good 0.021703197 0.139707268 := by norm_num [Good]
theorem vertex_three : Good 0.028898859 0.319213255 := by norm_num [Good]
theorem vertex_four : Good 0.035521501 0.667416430 := by norm_num [Good]
theorem vertex_last : Good 0.038532592 1 := by norm_num [Good]

theorem downward {x p y q : ℝ} (h : Good x p) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hpq : p ≤ q) : Good y q := by
  obtain ⟨ha,hb⟩ := h
  have hc := mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ x+y by linarith)
  constructor <;> nlinarith

theorem segment {x p y q : ℝ} (h : Good x p) (k : Good y q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Good ((1-t)*x+t*y) ((1-t)*p+t*q) := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨ka,kb⟩ := k
  have u := sub_nonneg.mpr hu
  have z := mul_nonneg (mul_nonneg ht u) (sq_nonneg (x-y))
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha u, mul_le_mul_of_nonneg_left ka ht]
  · rcases ht.eq_or_lt with he|he
    · subst t
      simpa using hb
    · linarith [mul_le_mul_of_nonneg_left hb.le u, mul_lt_mul_of_pos_left kb he]

theorem nonprincipal {ι : Type*} (s : Finset ι) (x p : ι → ℝ)
    (h : ∀ i ∈ s, Good (x i) (p i)) :
    (∑ i ∈ s, x i^2) ≤ 0.003476*∑ i ∈ s, p i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => (h i hi).1

theorem trace_reserve (b : ℝ) (h : b ≤ 0.0268) :
    0.03953478+0.004532+b/1.67219 < 0.06010 := by
  norm_num [div_eq_mul_inv] at *
  linarith

theorem contradiction (x p q r : ℝ) (h : Good x p) (hx : 0 ≤ x)
    (hq : p+q ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 0.06010) :
    x^2 + 0.003476*q + 2*x*r+r^2 < 0.1014889^2 := by
  have ha := h.2
  nlinarith [mul_le_mul_of_nonneg_left hr' hx]

end UnifiedTheory.Audit.WilsonJointPolygons

