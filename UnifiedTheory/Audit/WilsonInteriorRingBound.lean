/-
  Finite steps for WILSON_INTERIOR_RING_BOUND.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonInteriorRingBound
open Real Finset


theorem clipped_power {x y r : ℝ} {a t : ℕ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : x ≤ r*y^a) (ht : t ≤ 2*a) :
    (x^2)^a ≤ r^t*(y^t)^a := by
  calc
    (x^2)^a = x^(2*a) := (pow_mul x 2 a).symm
    _ ≤ x^t := pow_le_pow_of_le_one hx hx' ht
    _ ≤ (r*y^a)^t := pow_le_pow_left₀ hx hb t
    _ = r^t*(y^t)^a := by rw [mul_pow, ← pow_mul, Nat.mul_comm a t, pow_mul]

theorem finite_clipping {n a t : ℕ} {x y : Fin n → ℝ} {r z : ℝ}
    (ha : 0 < a) (hz : 0 ≤ z) (ht : t ≤ 2*a)
    (he : z^a = r^t)
    (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, x i ≤ r*(y i)^a) :
    ∑ i, (x i)^2 ≤ z*∑ i, (y i)^t := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := clipped_power (hx i) (h1 i) (hb i) ht
  by_contra! hh
  have hp := pow_lt_pow_left₀ hh (mul_nonneg hz (pow_nonneg (hy i) t)) ha.ne'
  rw [mul_pow, he] at hp
  exact (not_lt_of_ge hi) hp

theorem normalized_contrast {z p : ℝ} {k : ℕ} (hz : 0 < z) (hp : 0 < p)
    (h : 1 ≤ p*z^k) (hk : 0 < k) :
    -log p/k ≤ log z := by
  have hw := Real.log_nonneg h
  rw [Real.log_mul hp.ne' (pow_ne_zero k hz.ne'), Real.log_pow] at hw
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k)]
  linarith

theorem symmetric_shift {x y h l : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hh : 0 < h) (hc : l^2 ≤ h*y) :
    log (x/h) ≤ log x+log y-2*log l := by
  have ht := Real.log_le_log (by positivity : 0 < l^2) hc
  rw [Real.log_pow, Real.log_mul hh.ne' hy.ne'] at ht
  rw [Real.log_div hx.ne' hh.ne']
  norm_num at ht
  linarith

theorem sphere_second_price {r g e : ℝ}
    (hr : -1 ≤ r) (hr' : r ≤ 1) (hg : 0 ≤ g)
    (he : g*(1-r) ≤ 3/2) (hp : 0 ≤ e) :
    g*(r^2*e+1-r^2) ≤ g*e+3 := by
  have hs : 0 ≤ 1-r^2 := by nlinarith
  have hq : g*(1-r^2) ≤ 3 := by nlinarith [mul_nonneg hg (sq_nonneg (1-r))]
  nlinarith only [hq, mul_nonneg (mul_nonneg hg hs) hp]

theorem scalar_tree_loss (s m b g : ℝ) :
    (2*(s-m)*b + (s-m)*g) -
      (3*s*b + s*g - (s-m)*b) = -3*m*b - m*g := by ring

theorem fixed_direction_loss (s m b : ℝ) :
    3*(s-m)*b-3*s*b = -3*m*b := by ring

theorem ordinary_optimization (v : ℝ) (hv : 0 < v) :
    v^12/v^3 + (v^12*v/v^4) = 2*v^9 := by
  field_simp
  ring

theorem cutoff_optimization (x : ℝ) (hx : 0 < x) :
    1/(1/x)^3 + x^4*(1/x) = 2*x^3 := by
  field_simp
  ring

theorem absolute_change {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ U) (hb' : b ≤ U) : |a-b| ≤ U := by
  rw [abs_le]
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonInteriorRingBound
