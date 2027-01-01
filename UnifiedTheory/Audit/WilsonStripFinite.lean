/-
  Weak prediction, separate channels, alternating projection and cutoff arithmetic.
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
namespace UnifiedTheory.Audit.WilsonStripFinite
open Finset
open scoped RealInnerProductSpace


theorem two_copies (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    min p (1-p) ≤ 2*p*(1-p) ∧ 2*p*(1-p) ≤ 2 * min p (1-p) := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · rw [min_eq_right h]
    constructor <;> nlinarith [sq_nonneg (1-p)]

theorem event_loss {ι : Type*} [Fintype ι]
    (p w : ι → ℝ) (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * min (p i) (1-p i) ≤ ∑ i, w i * (2*p i*(1-p i)) := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (two_copies (p i) (h i).1 (h i).2).1 (hw i)

theorem with_cutoff (p e t a : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e)
    (ha : 0 ≤ a) (h : e ≤ p → t*p ≤ a) :
    t*(p-e) ≤ a := by
  by_cases hp : e ≤ p
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ he) ht).trans (h hp)
  · exact (mul_nonpos_of_nonneg_of_nonpos ht (by linarith)).trans ha

theorem positive_parts (x y : ℝ) :
    (max x 0-max y 0)^2 + (max (-x) 0-max (-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonneg.mpr hx),
        max_eq_left (neg_nonneg.mpr hy)]
    nlinarith
  · rw [max_eq_right hx,max_eq_left hy,max_eq_left (neg_nonneg.mpr hx),
        max_eq_right (neg_nonpos.mpr hy)]
    nlinarith
  · rw [max_eq_left hx,max_eq_right hy,max_eq_right (neg_nonpos.mpr hx),
        max_eq_left (neg_nonneg.mpr hy)]
    nlinarith
  · rw [max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonpos.mpr hx),
        max_eq_right (neg_nonpos.mpr hy)]
    nlinarith

theorem second_moment (t e x v : ℝ)
    (ht : 0 < t) (h : t*(x-4*e) ≤ t*x/2+4*v/t) :
    x ≤ 8*e + 8*v/t^2 := by
  field_simp at h ⊢
  linarith

theorem median_sides (v x y e a b d c : ℝ) (hc : 0 ≤ c)
    (hv : v ≤ x+y) (hx : x ≤ 8*e + c*a) (hy : y ≤ 8*e + c*b)
    (hd : a+b ≤ d) :
    v ≤ 16*e + c*d := by linarith [mul_le_mul_of_nonneg_left hd hc]

theorem channel_loss (v x z d r e c : ℝ)
    (hc : 1 ≤ c) (hr : 0 ≤ r) (hv : v = r+x)
    (hd : r+d ≤ z) (hx : x ≤ c*d+e) :
    v ≤ c*z+e := by
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ c by linarith)]

theorem label_loss (a c x y v w e : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : v ≤ a*x)
    (hx : x ≤ c*y+e) (hy : y ≤ a*w) :
    v ≤ a^2*c*w + a*e := by
  have h := mul_le_mul_of_nonneg_left
    (hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left hy hc) e)) ha
  linarith

theorem step_of_variance (v d z c e : ℝ)
    (hc : 0 < c) (h : v ≤ c*d+e) (h1 : z ≤ v-d) :
    z ≤ (1-1/c)*v+e/c := by
  field_simp
  nlinarith

theorem geometric_variance (V : ℕ → ℝ) (a e : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hv : V 0 ≤ 1)
    (h : ∀ j, V (j+1) ≤ a*V j+(1-a)*e) :
    V n ≤ a^n+e := by
  induction n with
  | zero => rw [pow_zero]; linarith
  | succ n ih =>
    rw [pow_succ]
    linarith [h n,mul_le_mul_of_nonneg_left ih ha]

theorem before_overlap (j q : ℕ) (hq : 16 ∣ q) (hq' : 0 < q)
    (hj : j = q/16-1) : 4*j < q/4 := by omega

theorem compressed_time (x t j : ℝ) (ht : 0 < t)
    (h : 8192*x/t^2-1 ≤ j) :
    256*x-t^2/32 ≤ j/(32/t^2) := by
  field_simp at h ⊢
  linarith

theorem variance_covariance (v w c b : ℝ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hc : c^2 ≤ v*w)
    (h1 : v ≤ b) (h2 : w ≤ b) : |c| ≤ b := by
  have hb := hv.trans h1
  have h := hc.trans (mul_le_mul h1 h2 hw hb)
  rw [abs_le]
  constructor <;> nlinarith

theorem sum_motion {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (e : ℝ) (hp : ∀ i, p i ≤ e) :
    ∑ i, p i ≤ Fintype.card ι * e := by
  have h := sum_le_sum (s:=univ) (fun i _ => hp i)
  simpa using h

theorem tv_cost (v d v' d' e r c : ℝ)
    (hc : 0 ≤ c) (hv : v ≤ v'+4*r)
    (hd : d' ≤ d+4*r) (h : v' ≤ c*d'+e) :
    v ≤ c*d + e + 4*(1+c)*r := by
  linarith [mul_le_mul_of_nonneg_left hd hc]

end UnifiedTheory.Audit.WilsonStripFinite
