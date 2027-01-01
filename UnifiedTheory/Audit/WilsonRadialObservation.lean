/-
  Finite steps for WILSON_RADIAL_OBSERVATION.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRadialObservation
open Real Finset


theorem variance_order {a b c : ℝ} (hu : b ≤ a) (hl : c ≤ b) :
    0 ≤ a-b ∧ a-b ≤ a-c := by constructor <;> linarith

theorem nested_drop {a b c e : ℝ} (h : a-b ≤ e) (hc : c ≤ a) :
    c ≤ b+e := by linarith

theorem conditional_split {v g w u : ℝ} (h : v = g+w) (hp : u ≤ g) :
    w ≤ v-u := by linarith

theorem sphere_second {r : ℝ} :
    2-r+r^2/8 = (r-4)^2/8 := by ring

theorem matched_square {r w : ℝ} (h : r = 2+2*w) :
    (r-4)^2/8 = (1-w)^2/2 := by rw [h]; ring

theorem holder_exponent {t : ℝ} (ht : 0 < t) :
    -(1-t)+(1/t-1)*t^2 = -(1-t)^2 := by
  field_simp
  ring

theorem residual_ratio {a b c r : ℝ} (h : r*(a-b) = a-c) :
    c = (1-r)*a+r*b := by linarith

theorem endpoint_allowance {a b c r d : ℝ}
    (h : c = (1-r)*a+r*b) (hr : r ≤ 1) (hb : 0 ≤ b) (hd : b ≤ d) :
    c ≤ (1-r)*a+d := by linarith [mul_le_mul_of_nonneg_right hr hb]

theorem product_step {a b c p e t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : 0 ≤ e) (h : b ≤ a+e) (h' : c ≤ p*b+t) :
    c ≤ p*a+(e+t) := by
  linarith [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_right hp' he]

theorem weighted_posterior {p a b h : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hh : h^2 ≤ a*b) :
    p*(1-p)*h^2 ≤ p*(1-p)*(a*b) :=
  mul_le_mul_of_nonneg_left hh (mul_nonneg hp (sub_nonneg.mpr hp'))

theorem half_event {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hx : 0 ≤ x) :
    x*p/2 ≤ x*p*(1-p) := by
  linarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg hx hp)]

theorem split_loss {a b : ℝ} :
    (max a 0-max b 0)^2 + (max (-a) 0-max (-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.mpr ha),
      max_eq_left (neg_nonneg.mpr hb)]
    nlinarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.mpr ha),
      max_eq_right (neg_nonpos.mpr hb)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb]
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.mpr ha),
      max_eq_left (neg_nonneg.mpr hb)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.mpr ha),
      max_eq_right (neg_nonpos.mpr hb)]
    nlinarith

theorem coarea_loss {m x d r e : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (h : r*m ≤ d+e) (hd : d^2 ≤ 8*m*x) :
    (r*m)^2 ≤ 16*m*x+2*e^2 := by
  have h2 : (r*m)^2 ≤ (d+e)^2 := by nlinarith [mul_nonneg hr hm]
  nlinarith [sq_nonneg (d-e)]

theorem limit_loss {m d r : ℝ} (hm : 0 < m)
    (h : (r*m)^2 ≤ 8*m*d) : r^2*m/8 ≤ d := by
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem conditional_slope {a u r p : ℝ} (hp : 0 ≤ p)
    (h : a ≤ p*u) (hu : u ≤ r) : a ≤ p*r := by
  exact h.trans (mul_le_mul_of_nonneg_left hu hp)

theorem sharp_coarea {m d r q : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q)
    (he : q^2 = 1-r^2/4) (h : (r*m)^2 ≤ 2*d*(4*m-2*d)) :
    (1-q)*m ≤ d := by
  have hs : (m-d)^2 ≤ (q*m)^2 := by
    rw [mul_pow, he]
    nlinarith
  have hqm := mul_nonneg hq hm
  by_contra! hneg
  have hpos : 0 < (m-d-q*m)*(m-d+q*m) := by
    apply mul_pos <;> linarith
  nlinarith

theorem tilt_residual {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x^2 ≤ a) (hb : y^2 ≤ b) :
    min a b ≤ a+b-(x-y)^2 := by
  rcases le_total x y with h|h
  · apply le_trans (min_le_left a b)
    nlinarith [mul_le_mul_of_nonneg_left h hx]
  · apply le_trans (min_le_right a b)
    nlinarith [mul_le_mul_of_nonneg_right h hy]

theorem tilt_quarter {q x : ℝ} (h : q^2 = 1-x) :
    x/4 ≤ (1-q)/2 := by nlinarith [sq_nonneg (1-q)]

theorem tilt_continuity {x y p q : ℝ} (hq : 0 ≤ q) (hle : q ≤ p)
    (hx : p^2 = 1-x) (hy : q^2 = 1-y) :
    ((1-q)/2-(1-p)/2)^2 ≤ (y-x)/4 := by
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hle)]

theorem filtered_even {x z : ℝ} :
    (z+x*z)/2*(1-x)/2 = z*(1-x^2)/4 := by ring

theorem filtered_odd {x z : ℝ} :
    (z-x*z)/2*(1-x)/2 = z*(1-x)^2/4 := by ring

theorem two_cut_product (v c : ℕ → ℝ) (err : ℝ)
    (upper : ∀ j, c j ≤ 1) (lower : ∀ j, 0 ≤ c j)
    (init : v 0 ≤ 1) (herr : 0 ≤ err)
    (step : ∀ j, v (j+1) ≤ c j * v j + err) (n : ℕ) :
    v n ≤ (∏ j ∈ range n, c j) + n * err := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ]
    have hc : c n * (n * err) ≤ (n : ℝ) * err := by
      exact mul_le_of_le_one_left (by positivity) (upper n)
    linarith [step n, mul_le_mul_of_nonneg_left ih (lower n)]

end UnifiedTheory.Audit.WilsonRadialObservation
