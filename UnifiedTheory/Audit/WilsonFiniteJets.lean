/-
Finite inequalities used in WILSON_FINITE_JETS.md.
This file does not assume any numerical Wilson cumulants are known.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFiniteJets

theorem spatial_credit :
    ((96:ℝ)/585)^8 < ((96:ℝ)/3500)^4 := by norm_num

theorem small_disk :
    (9595:ℝ)/100000+48/100 < 58/100 ∧
    (58:ℝ)/100 < 585/1000 ∧
    (96:ℝ)/1000/(48/100) = 1/5 := by norm_num

theorem smooth_range {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 1-3*x^2+2*x^3 ∧ 1-3*x^2+2*x^3 ≤ 1 := by
  constructor
  · have h : 0 ≤ (1-x)^2*(1+2*x) := by positivity
    linarith only [h]
  · have h : 0 ≤ x^2*(3-2*x) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [h]

theorem smooth_slope {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 6*x-6*x^2 ∧ 6*x-6*x^2 ≤ 3/2 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (x-1/2)]

theorem degree {p s t : ℝ} (hp : p ≤ 22/7) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (ht : 0 ≤ t) : 7*p/2*t*s ≤ 11*t := by
  have h : 7*p/2 ≤ 11 := by linarith
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ht) hs
  have hb := mul_le_mul_of_nonneg_left hs' ht
  linarith

theorem active {k a : ℝ} (h : 0 < k+1-a) (h' : k-a < 1) :
    a-1 < k ∧ k+1 < a+2 := by constructor <;> linarith

theorem cutoff_cancellation (c d a b t : ℝ) :
    c*b+t*a-d*b=(c-d)*b+t*a := by ring

theorem exponent_small {p r : ℝ} (hp : 314/100 ≤ p) (hr : 3 ≤ r) :
    0 ≤ (7*p/2)*r-1-21/2*r := by
  nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ r by linarith),hr]

theorem exponent_cover {q s h : ℝ} (hs : 0 ≤ s) (h0 : q ≤ s*h)
    (t : ℝ) (ht : 0 ≤ t) (p u : ℝ) (hu : h ≤ p/2*u) :
    7*t*q ≤ (7*p/2*t*s)*u := by
  have a := mul_le_mul_of_nonneg_left hu hs
  have b := mul_le_mul_of_nonneg_left (le_trans h0 a) ht
  linarith only [b]

theorem upper_band {u k a : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hk : a-1 ≤ k) :
    a*u-k*u ≤ 1 := by nlinarith

theorem small_band {u k a b : ℝ} (hu : 0 ≤ u)
    (hk : a-1 ≤ k) (hb : b ≤ a-1) : b*u-k*u ≤ 0 := by
  linarith [mul_le_mul_of_nonneg_right (le_trans hb hk) hu]

theorem cap (g h k r : ℝ) (hh : h ≤ r*g) (hk : k ≤ r*g) :
    (1-2*r)*g ≤ g-h-k := by linarith

theorem lower_rate {g x r : ℝ} (hx : 0 ≤ x) (hg : 2*x ≤ g)
    (hr : r ≤ 1/200) : 138/10*x ≤ 7*((1-2*r)*g) := by
  nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ g by linarith), hg,hx]

theorem horizontal_cancel {r a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    r+a+b ≤ r := by linarith

theorem vertical_cancel {r a b : ℝ} (ha : a = r) (hb : 0 ≤ b) :
    r-a-b ≤ 0 := by linarith

theorem inner_cancel {c g t m : ℝ} (ht : 0 ≤ t) (h : 7*g ≤ c) :
    7*t*g+(m-c*t) ≤ m := by nlinarith

theorem area_budget {c d n C D : ℝ} (hc : c ≤ C) (hd : d ≤ D)
    (hn : 0 ≤ n) : n*c+n*d ≤ n*(C+D) := by
  linarith only [mul_le_mul_of_nonneg_left hc hn,mul_le_mul_of_nonneg_left hd hn]

theorem jet_budget {u v a b : ℝ} (h : u+v ≤ a) (h' : b ≤ v) :
    u ≤ a-b := by linarith

theorem power_adjustment {p : ℝ} (hp : p ≠ 0) :
    (3*p^2/11)*(17/(11*p^2))=51/121 := by field_simp; ring

theorem compress_chart {x y b r : ℝ} (hx : x ≤ r)
    (hy : y ≤ r) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1-b)*x+b*y ≤ r := by
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_left hy hb]

theorem density_compose (h p q t : ℝ) :
    h*(2*t*p - t*q) = t*(2*h*p - h*q) := by ring

theorem sum_envelope {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ s, f i ≤ m) : (∑ i ∈ s, f i) ≤ s.card*m := by
  calc
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum h
    _ = _ := by simp

end UnifiedTheory.Audit.WilsonFiniteJets
