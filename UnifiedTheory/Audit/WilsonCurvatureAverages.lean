/-
Finite deductions in WILSON_CURVATURE_AVERAGES.md and WILSON_LONG_WARD.md.
Analytic and lattice applications are proved separately in the notes.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCurvatureAverages

theorem holder_budget (p j s : ℝ)
    (hp : 4 ≤ p) (hj : j ≤ 4) (hs : s ≤ 6) :
    j*p/(6*(p-1))+s/60 ≤ 1 := by
  have h : j*p/(6*(p-1)) ≤ 8/9 := by
    rw [div_le_iff₀ (show 0 < 6*(p-1) by linarith)]
    nlinarith
  linarith

theorem odd_entry (x a : ℝ) (j : ℕ) (ha : 0 ≤ a) :
    x^(2*j+1)*a ≤ (max x 0)^(2*j+1)*a := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,zero_pow (Nat.succ_ne_zero (2*j)),zero_mul]
    rw [pow_succ,pow_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) _) h) ha
  · rw [max_eq_left h]

theorem odd_sum {ι : Type*} [Fintype ι] (x a : ι → ℝ) (j : ℕ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, x i^(2*j+1)*a i) ≤ ∑ i, (max (x i) 0)^(2*j+1)*a i :=
  sum_le_sum (fun i _ => odd_entry (x i) (a i) j (ha i))

theorem clock_power (M W E : ℝ) (p : ℕ)
    (hp : 0 < p) (hW : 0 < W) (hE : 0 ≤ E)
    (h : M^(6*p)*W^(p+1) ≤ E^p * W) :
    M^6 ≤ E/W := by
  rw [pow_mul, pow_succ W] at h
  apply (le_div_iff₀ hW).2
  by_contra! k
  have hk := pow_lt_pow_left₀ k hE hp.ne'
  rw [mul_pow] at hk
  linarith [mul_lt_mul_of_pos_right hk hW]

theorem sixth_absorb (m a : ℝ) (hm : 0 < m)
    (h : m^6 ≤ a*m^4) : m^2 ≤ a := by
  apply le_of_mul_le_mul_right _ (show 0 < m^4 by positivity)
  linarith

theorem positive_test (x : ℝ) : 1/2 ≤ 1+x+x^2/2 := by
  linarith [sq_nonneg (1+x)]

theorem outside (x : ℝ) (h : 1/2 ≤ x ∨ x ≤ -1/2) :
    x-6*x^2 ≤ -1 := by rcases h with h|h <;> nlinarith

theorem log_reduction (x p n a : ℝ) (hp : x-a ≤ p) (hn : -x-a ≤ n)
    (hu : 0 ≤ p) (hv : 0 ≤ n) : |x| ≤ a+p+n := by
  rw [abs_le]; constructor <;> linarith

theorem test_cost (t W c d e r : ℝ) (hc : 0 ≤ c) (hw : 0 < W)
    (hd : d^2 ≤ (c*r*W)^2) (he : e ≤ c*r^2*W) :
    W+2*(t*d)^2/W+t^2*e/2 ≤ W*(1+(2*c^2+c)*t^2*r^2) := by
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
  have k := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  have g : 0 ≤ c*r^2*W*t^2 := by positivity
  have j : 2*(t*d)^2/W ≤ 2*t^2*c^2*r^2*W := by
    rw [div_le_iff₀ hw]
    linarith
  linarith

theorem dyadic_load (R t : ℝ) (hr : 0 < R) (ht : 0 < t) :
    (R^3/t^2)*R^2*(t/R^4)^2 = 1/R^3 := by
  field_simp

theorem layer_cost (x B : ℝ) (hx : 0 < x) (hb : 0 < B) :
    x^2*(1/x^5+1/(B*x))^2=(1/x^4+1/B)^2 := by
  field_simp

theorem change_of_tree (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r^2*(t^2+r^2) ≤ (r*t+r^2)^2 := by
  linarith [mul_nonneg (pow_nonneg hr 3) ht]

theorem reroot_cost (r u : ℝ) (h : r^4 ≤ u) :
    r^3*r^3 ≤ r^2*u := by
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem three_substitutions (x a b c d u E : ℝ)
    (h : x ≤ E+u) (ha : a ≤ E+u*x) (hb : b ≤ E+u*a)
    (hc : c ≤ E+u*b) (hd : d ≤ c) (hl : 0 ≤ u) :
    d ≤ E*(1+u+u^2+u^3)+u^4 := by
  linarith [mul_le_mul_of_nonneg_left h (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_left ha (pow_nonneg hl 2),
    mul_le_mul_of_nonneg_left hb hl]

theorem partner (s B : ℝ) (hb : 0 < B)
    (hw : s^2 ≤ B) : s^2/B^3 ≤ 1/B^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg B)]

theorem strip_term (s R B η : ℝ) (hs : 0 < s) (hb : 0 < B) :
    (s*η+s^2/B)/(B*s^2)=η/(B*s)+1/B^2 ∧
    s*R/(B*s^2)=R/(B*s) := by
  constructor <;> field_simp

theorem bidegrees (a l : ℝ) (hl : 1 ≤ l) :
    a^4*(a*l)^4=a^8*l^4 ∧ a^5*(a*l)^3 ≤ a^8*l^4 ∧
    a^6*(a*l)^2 ≤ a^8*l^4 ∧ a^7*(a*l) ≤ a^8*l^4 := by
  have h1 : l ≤ l^2 := by nlinarith
  have h2 : l^2 ≤ l^3 := by nlinarith
  have h3 : l^3 ≤ l^4 := by nlinarith [pow_nonneg (show 0 ≤ l by linarith) 3]
  have k : 0 ≤ a^8 := by positivity
  constructor
  · ring
  constructor
  · linarith [mul_le_mul_of_nonneg_left h3 k]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (h2.trans h3) k]
  · linarith [mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) k]

end UnifiedTheory.Audit.WilsonCurvatureAverages
