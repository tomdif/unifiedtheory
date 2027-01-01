/-
Finite comparisons in WILSON_SEAM_BIPARTITE.md. The sphere variance
inequalities, differentiations, interval cover and conditional operators
are treated separately.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSeamBipartite

theorem bessel_square {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (h : p ≤ (6+t/8)/(24+3*t/2)) :
    t/(12+9*t/8) ≤ 1-16*p^2 := by
  have hs : p^2 ≤ ((6+t/8)/(24+3*t/2))^2 := pow_le_pow_left₀ hp h 2
  suffices t/(12+9*t/8) ≤ 1-16*((6+t/8)/(24+3*t/2))^2 by linarith
  field_simp
  nlinarith [sq_nonneg t]

theorem radial_average {x y r g H : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 2/3 ≤ x) (hy : -H/6 ≤ y) :
    r^2 + 2*g^2/3 - r*g*H/3 ≤ r^2 + g^2*x + 2*r*g*y := by
  linear_combination g^2*hx + 2*r*g*hy

theorem radial_slope {g z dz : ℝ} (hg : 0 ≤ g) (hs : g ≤ 3/4)
    (hz : z ≤ 8/9) (hd : g*dz ≤ 4*g^2/36) :
    0 < 4*(1-z)-g*dz := by nlinarith

theorem curvature_max {g r : ℝ} :
    r^2/(8+(r-g)^2) ≤ 1+g^2/8 := by
  have h : 0 < 8+(r-g)^2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (8+g^2-g*r)]

theorem reciprocal_chord {a b t : ℝ} (hb : 0 ≤ b) (ha : b < a)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    1/(a-b*t) ≤ (1-t)/a+t/(a-b) := by
  have h0 : 0 < a := lt_of_le_of_lt hb ha
  have h1 : 0 < a-b := by linarith
  have h2 : 0 < a-b*t := by nlinarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ t*(1-t) by nlinarith)]

theorem correction {p D : ℝ} (hp : 0 ≤ p) (hq : 4*p ≤ 1)
    (hl : 0 ≤ D) (hd : D ≤ 286/1000) :
    4*p/(1-(1-3*p)*D) ≤
      1 - (1-286/1000)*(1-4*p) + 2693/10000*D := by
  let t := 1-(1-3*p)*D
  have h₁ : 0 < t := by unfold t; nlinarith
  have h₂ : 0 < 1-D/4 := by linarith
  have h₃ : t ≤ 1 := by unfold t; nlinarith
  have hv : 0 ≤ 1-4*p := by linarith
  have ha : 0 ≤ 1-(1-286/1000)*(1-4*p) := by linarith
  have hw : (1-286/1000)*(1-4*p)*t ≤ (1-D)*(1-4*p) := by
    calc
      _ ≤ (1-286/1000)*(1-4*p) := mul_le_of_le_one_right (by positivity) h₃
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hv
  have hx : (4*p/t)*(1-D/4) ≤ 1-(1-286/1000)*(1-4*p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h₁]
    unfold t at *
    linarith
  have hy : 4*p/t ≤ (1-(1-286/1000)*(1-4*p))/(1-D/4) := (le_div_iff₀ h₂).mpr hx
  apply le_trans hy
  rw [div_le_iff₀ h₂]
  have hu : 1-(1-286/1000)*(1-4*p) ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hu hl]

theorem square_test {z u v w : ℝ}
    (h : (u*z)^2 ≤ (w-v)^2) (hp : v ≤ w) :
    u*z+v ≤ w := by
  nlinarith

theorem multiplicity {u d e a r l : ℝ} (ha : 0 ≤ a) (hd : d ≤ e)
    (hl : 1 ≤ l) (h : u+a*(d+5*e) ≤ r) :
    u+a*(l*d+(6-l)*e) ≤ r := by
  have hs : l*d+(6-l)*e ≤ d+5*e := by nlinarith
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hs ha) _) h

theorem charge_leaf {u d e a r l S : ℝ}
    (h : u+a*(l*d+(6-l)*e) ≤ r) :
    u + a*(l*d+S-l*e) ≤ r+a*S-6*a*e := by linarith

theorem charge_set {ι : Type*} (s : Finset ι) (u d e : ι → ℝ) (a r S : ℝ)
    (h : ∀ j ∈ s, u j + a*((s.card:ℝ)*d j+(6-s.card:ℝ)*e j) ≤ r) :
    (∑ j ∈ s, u j) + s.card*a*(S - (∑ j ∈ s, e j) + ∑ j ∈ s, d j)
      ≤ ∑ j ∈ s, (r + a*S - 6*a*e j) := by
  have step := sum_le_sum (s := s) (fun j hj => charge_leaf (S := S) (h j hj))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at step ⊢
  linarith

theorem charge_row {ι : Type*} (s : Finset ι) (m d : ι → ℝ) (a r : ℝ)
    (hs : (s.card:ℝ) ≤ 6) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hd : 0 ≤ ∑ i ∈ s, d i) (hm : ∀ i ∈ s, m i ≤ 5)
    (hp : ∀ i ∈ s, 0 ≤ r + a*(∑ j ∈ s, d j) - 6*a*d i) :
    (∑ i ∈ s, m i*(r + a*(∑ j ∈ s, d j) - 6*a*d i)) ≤ 30*r := by
  refine le_trans (sum_le_sum (s := s) (fun i hi =>
    mul_le_mul_of_nonneg_right (hm i hi) (hp i hi))) ?_
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hs (add_nonneg hr (mul_nonneg ha hd))]

theorem split_angle {t x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : t^2 ≤ a*b) :
    2*t*x*y ≤ a*x^2+b*y^2 := by
  have hw := mul_le_mul_of_nonneg_right h (sq_nonneg (x*y))
  have hz : (2*t*x*y)^2 ≤ (a*x^2+b*y^2)^2 := by
    nlinarith [sq_nonneg (a*x^2-b*y^2)]
  nlinarith [show 0 ≤ a*x^2+b*y^2 by positivity]

theorem lift {e t x y E : ℝ} (he : 0 < e) (ht : 0 < t)
    (hx : x ≤ E) (hy : e*t*y ≤ 6*E) :
    e*t/(6+e*t)*(x+y) ≤ E := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hx (mul_pos he ht).le]

theorem constants :
    (1:ℝ)-30*(73/100)^2*(100078/100000)/16 ≥ 3313/10^8 ∧
    (1:ℝ)-(6*(100078/100000)+24*(99775/100000))*(1461/2000)^2/16 ≥ 108819/10^8 ∧
    (1:ℝ)-(245/100)*(1461/2000)/4 ≥ 55256875/10^8 ∧
    (245/100:ℝ)^2 > 6 := by norm_num

theorem last_bound :
    let e : ℝ := 1-(6*(100078/100000)+24*(99775/100000))*(1461/2000)^2/16
    let t : ℝ := 1-(245/100)*(1461/2000)/4
    10020/10^8 ≤ e*t/(6+e*t) ∧ 30062/10^8 ≤ 3*e*t/(6+e*t) := by
  norm_num

end UnifiedTheory.Audit.WilsonSeamBipartite
