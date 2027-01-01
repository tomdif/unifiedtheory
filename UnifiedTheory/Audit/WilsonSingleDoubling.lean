/-
Monotonicity and pressure arithmetic of WILSON_SINGLE_DOUBLING.md.
No facts about the analytic continuation of the Wilson pressure are assumed to be formalized.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSingleDoubling

theorem density {a b x y v : ℝ} (ha : a ≤ b) (hx : 0 < x) (hy : 0 < y)
    (hv : 0 < v) : a/(y*v) ≤ x/y*(b/(x*v)) := by
  field_simp
  linarith

theorem exterior_density {a b x y v : ℝ} (ha : a ≤ x/y*b)
    (_hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    a/(y*v) ≤ (x/y)^2*(b/(x*v)) := by
  field_simp at ha ⊢
  linarith

theorem step {a b c u q : ℝ} (h : b-c ≤ q*(a-c)) (hc : a ≤ u) (hq : 0 ≤ q) :
    (1-q)*(u-c) ≤ u-b := by
  linarith only [h, mul_le_mul_of_nonneg_left hc hq]

theorem iterated {n : ℕ} (u : ℝ) (f : ℕ → ℝ) (a : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hl : q ≤ 1)
    (ha : ∀ i, i < n → a i ≤ u)
    (h : ∀ i, i < n → f i - f (i+1) ≤ q*(a i-f (i+1))) :
    (1-q)^n*(u-f n) ≤ u-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hh := step (h n (Nat.lt_succ_self n)) (ha n (Nat.lt_succ_self n)) hq
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (sub_nonneg.mpr hl) _)) ht

theorem doubling (u : ℝ) (f a : ℕ → ℝ)
    (ha : ∀ i, i < 3 → a i ≤ u)
    (h : ∀ i, i < 3 → f i - f (i+1) ≤ (1/2)*(a i-f (i+1))) :
    u-f 3 ≤ 8*(u-f 0) ∧ f 0-f 3 ≤ 7*(u-f 0) := by
  have he := iterated u f a (1/2) (by norm_num) (by norm_num) ha h
  constructor <;> linarith

theorem physical (u : ℝ) (f a : ℕ → ℝ)
    (ha : ∀ i, i < 3 → a i ≤ u)
    (h : ∀ i, i < 3 → f i - f (i+1) ≤ (1/4)*(a i-f (i+1))) :
    u-f 3 ≤ (64/27)*(u-f 0) := by
  have he := iterated u f a (1/4) (by norm_num) (by norm_num) ha h
  linarith

theorem four_finite (u : ℝ) (f a : ℕ → ℝ)
    (ha : ∀ i, i < 4 → a i ≤ u)
    (h : ∀ i, i < 4 → f i - f (i+1) ≤ (1/2)*(a i-f (i+1))) :
    u-f 4 ≤ 16*(u-f 0) := by
  have he := iterated u f a (1/2) (by norm_num) (by norm_num) ha h
  linarith

theorem massless_example (x : ℝ) : x = (16/15)*(x-x/16) := by ring

theorem reading_cancellation (x y l s : ℝ) :
    2*(s*l+x)-(2*s*l+y)=2*x-y := by ring

theorem reading_density (x y s v : ℝ) :
    x/(s*v)-y/(2*s*v)=(2*x-y)/(2*s*v) := by
  rw [show 2*s*v=2*(s*v) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem order (s r : ℕ) (h : r ≤ 2*s) : 2*r ≤ 4*s := by omega

theorem propagation {u f d m q : ℝ}
    (hc : u-f ≤ 8*d) (hd : d ≤ m*q) :
    u-f ≤ 8*m*q := by linarith

end UnifiedTheory.Audit.WilsonSingleDoubling
