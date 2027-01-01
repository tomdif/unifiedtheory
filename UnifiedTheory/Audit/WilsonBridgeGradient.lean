/-
Algebra for the moving bridge and balanced spectral arguments.
The spectral lists, their analytic comparisons, conditioning, weighted
semigroup estimates, and passage to limits are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonBridgeGradient

theorem bridge_reversal (a b c : ℝ) : a-b = (a-c)-(b-c) := by ring

theorem sum_of_costs (x y M s : ℝ) (hx : x ≤ 32*M/s)
    (hy : y ≤ 32*M/s) : x+y ≤ 64*M/s := by
  rw [show 64*M/s = 32*M/s+32*M/s by ring]
  exact add_le_add hx hy

theorem antisymmetric_estimate (b v w d : ℝ) (hv : 0 ≤ v)
    (h : b^2 ≤ (2*v)*w/4) (hd : w ≤ d) : b^2 ≤ v*d/2 := by
  nlinarith [mul_le_mul_of_nonneg_left hd hv]

theorem split_increment (x y z : ℝ) :
    (x-z)^2 = (x-y)^2 + (y-z)^2 + 2*(x-y)*(y-z) := by ring

theorem average_increment (v n e : ℝ) (hn : 0 < n)
    (h : v ≤ 1+n*e) : v/n ≤ 1/n+e := by
  rw [div_le_iff₀ hn]
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith

theorem root_margin (x : ℝ) (h2 : x^2 ≤ 32*128) :
    x ≤ 64 := by nlinarith

theorem large_curvature (p q H : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |q-p| ≤ 2*H) : (q-p)^2 ≤ 2*H*(p+q) := by
  have hc : |q-p| ≤ p+q := abs_le.mpr (by constructor <;> linarith)
  calc
    (q-p)^2 = |q-p| * |q-p| := by rw [← sq, sq_abs]
    _ ≤ 2*H*(p+q) := mul_le_mul h hc (abs_nonneg _) (le_trans (abs_nonneg _) h)

theorem small_curvature (p q H a b c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |q-p| ≤ c) (hc : c ≤ a+b) (ha : a^2 ≤ p*H) (hb : b^2 ≤ p*H) :
    (q-p)^2 ≤ 4*H*(p+q) := by
  by_cases hv : p = 0
  · subst p
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    have hq0 : q = 0 := by
      have ht := le_trans (le_abs_self (q-0)) h
      linarith
    subst q
    simp
  have hH : 0 ≤ H := by
    by_contra! h'
    nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hp (Ne.symm hv)) h']
  have hsq : (q-p)^2 ≤ (a+b)^2 := by
    rw [← sq_abs (q-p)]
    nlinarith [abs_nonneg (q-p)]
  nlinarith [sq_nonneg (a-b),mul_nonneg hH hq]

theorem half_signs (v x y : ℝ)
    (h : 0 ≤ x*y) : v/2 ≤ |x-v/2|+|y+v/2| := by
  by_cases hx : x ≤ 0
  · linarith [neg_le_abs (x-v/2),abs_nonneg (y+v/2)]
  have hy : 0 ≤ y := by
    by_contra! h'
    nlinarith [mul_neg_of_pos_of_neg (lt_of_not_ge hx) h']
  linarith [le_abs_self (y+v/2),abs_nonneg (x-v/2)]

theorem tanh_products (t : ℝ) :
    (1+t)/2*t = t/2+t^2/2 ∧ (1-t)/2*t = t/2-t^2/2 := by
  constructor <;> ring

theorem multiplier_identity (a : ℝ) (h : 0 < a) :
    (1+(a-1)/(a+1))/2 = a*((1-(a-1)/(a+1))/2) := by
  have hp : 0 < a+1 := by linarith
  field_simp
  ring

theorem common_mass (v w u d : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w*v/2 ≤ 2*u) (hu : u^2 ≤ d*v) : w^2*v ≤ 16*d ∨ v = 0 := by
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  left
  have h1 : w*v ≤ 4*u := by linarith
  have h2 : (w*v)^2 ≤ (4*u)^2 := by nlinarith [mul_nonneg hw hv]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hv (Ne.symm hv0))
  nlinarith

theorem overlap (t m : ℝ) (h : t*m ≤ 1/512) :
    7/8 ≤ 1-64*t*m := by linarith

theorem balance_cost (v w d : ℝ) (hv : 0 ≤ v)
    (hw : 7/8 ≤ w) (hd : 0 ≤ d) (h : w^2*v ≤ 16*d ∨ v=0) :
    v ≤ 21*d := by
  rcases h with h|h
  · have h1 : (7/8:ℝ)^2 ≤ w^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hv]
  · linarith

theorem balance_clip (c v d : ℝ) (h : c ≤ 9*v)
    (hv : v ≤ 21*d) : c ≤ 189*d := by linarith

theorem center_range (m M r : ℝ) (h : m ≤ 8*M+r) (hr : r ≤ 1024*M) :
    m ≤ 1032*M := by linarith

theorem absolute_entropy (a b x u : ℝ) (ha : 0 ≤ a)
    (h : x ≤ a*b) (hu : b ≤ u) : x ≤ a*u := by
  exact h.trans (mul_le_mul_of_nonneg_left hu ha)

theorem step_exponent : (1/2:ℝ) + (1/2-2)/2 = -1/4 := by norm_num

end UnifiedTheory.Audit.WilsonBridgeGradient
