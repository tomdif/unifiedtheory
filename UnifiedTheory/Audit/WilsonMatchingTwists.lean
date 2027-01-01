/-
Scalar implications and finite Fourier comparisons for WILSON_MATCHING_TWISTS.md.
The integral representation, spin estimates, and trace amplification use
separate arguments. The 64-class graph check is in wilson_matching_twists.py.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMatchingTwists

/-- Toggling a temporal bit under an arbitrary temporal background. -/
theorem toggle {ι : Type*} [Fintype ι] (p s a : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, s i ≤ 1)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) :
    -(∑ i, p i - ∑ i, p i*s i) ≤ (∑ i, p i*a i) - ∑ i, p i*a i*s i ∧
    (∑ i, p i*a i) - ∑ i, p i*a i*s i ≤ ∑ i, p i - ∑ i, p i*s i := by
  simp only [← sum_sub_distrib, ← sum_neg_distrib]
  constructor <;> refine sum_le_sum (fun i _ => ?_)
  · linarith [mul_nonneg (mul_nonneg (hp i) (show 0 ≤ 1+a i by linarith [(ha i).1]))
      (show 0 ≤ 1-s i by linarith [hs i])]
  · linarith [mul_nonneg (mul_nonneg (hp i) (show 0 ≤ 1-a i by linarith [(ha i).2]))
      (show 0 ≤ 1-s i by linarith [hs i])]

theorem row_interval (x a b c d : ℝ) (h : 8*x = a+b+c+d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : b ≤ a) (hv : c ≤ a) (hw : d ≤ a) :
    a/8 ≤ x ∧ x ≤ a/2 := by constructor <;> linarith

theorem two_toggles (a b c d : ℝ) (h : -d ≤ a-b ∧ a-b ≤ d)
    (k : -d ≤ b-c ∧ b-c ≤ d) :
    -2*d ≤ a-c ∧ a-c ≤ 2*d := by constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem purity_transfer (x y u v τ : ℝ)
    (hx : 0 < x) (hu : 0 < u) (hy : 0 ≤ y)
    (h : y ≤ v) (ht : 0 ≤ τ) (k : u ≤ (1+7*τ/2)*x) :
    y/x^2/(1+7*τ/2)^2 ≤ v/u^2 := by
  have w := pow_le_pow_left₀ hu.le k 2
  field_simp
  linarith [mul_le_mul_of_nonneg_left w hy,
    mul_le_mul_of_nonneg_right h (sq_nonneg ((1+7*τ/2)*x))]

theorem practical :
    (94:ℝ)/100 < (97/100)/(1+7*(4/1000)/2)^2 := by norm_num

theorem signs (p u v w a b c : ℝ)
    (ha : a=p+u-v-w) (hb : b=p-u-v+w) (hc : c=p-3*u+3*v-w) :
    (a+2*b+c)/4=p-u ∧ (b+c)/2=p-2*u+v ∧
    (a-c)/4=u-v ∧ (a-2*b+c)/4=v-w := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem two_times (u q u₂ q₂ e : ℝ) (he : 0 ≤ e) (hk : e ≤ 1/10)
    (hu : u₂ ≤ u^2) (hq : q₂ ≤ q^2)
    (hl : 1-e ≤ u+q) (hl' : 1-e ≤ u₂+q₂)
    (ht : u+q ≤ 1+2*e) :
    u ≤ 7*e ∨ q ≤ 7*e := by
  have a : 2*u*q ≤ 6*e := by
    have w := pow_le_pow_left₀ (show 0 ≤ u+q by linarith) ht 2
    nlinarith
  by_contra! h
  by_cases m : u ≤ q
  · linarith [mul_pos (show 0 < u-7*e by linarith [h.1]) (show 0 < q by linarith [h.2]),
       mul_le_mul_of_nonneg_left (show 3/7 ≤ q by linarith) he]
  · linarith [mul_pos (show 0 < q-7*e by linarith [h.2]) (show 0 < u by linarith [h.1]),
       mul_le_mul_of_nonneg_left (show 3/7 ≤ u by linarith) he]

theorem ordinary (p u v w e : ℝ)
    (hp : p ≤ 1+e/80) (hu : u ≤ 7*e) (hv : v ≤ u+e)
    (hw : w ≤ v+e) (he : 0 ≤ e) :
    p+3*u+3*v+w-1 ≤ 64*e := by linarith

theorem magnetic (p q q₂ q₃ u v b c e : ℝ)
    (hp : p ≤ 1+e/80) (hq : q ≤ 7*e) (h₁ : p-u ≤ q+e)
    (h₂ : q₂ ≤ p-2*u+v+e) (hv : v ≤ u+e)
    (h₃ : q₃ ≤ c+e) (h : (b+c)/2 ≤ q₂+e) (hb : c ≤ b)
    (he : 0 ≤ e) :
    p+3*q+3*q₂+q₃-1 ≤ 64*e := by linarith

theorem disjoint (p z w : ℝ) (hp : 1 ≤ p) (hz : z ≤ 11/10)
    (h : p+3*(2*p-z)/8 ≤ w) : 11/10 < w := by linarith

theorem rounding (l u m : ℝ) (hl : 32 ≤ l)
    (hu : 2*u ≤ l+1) (hm : 4*m ≤ 3*l+3) :
    2*l ≤ 5*(l-u) ∧ l+1 ≤ 5*(l-m) := by constructor <;> linarith

theorem comparison_numbers :
    (128:ℝ)*327680 ≤ 6500^2 ∧
    (125:ℝ)*6500/(6*10^10) < 1/100 := by norm_num

end UnifiedTheory.Audit.WilsonMatchingTwists
