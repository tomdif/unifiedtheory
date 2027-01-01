/-
  Half-period translation bounds for the thermal trace.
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
namespace UnifiedTheory.Audit.WilsonHalfShiftBounds
open Finset
open scoped RealInnerProductSpace


theorem shifted_lower (c p u : ℝ) (hc : 1 ≤ c) (h : -u ≤ p) :
    -(c*(1+u)-1) ≤ c*(1+p)-1 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ p+u)]

theorem shifted_upper (c p u : ℝ) (hc : 1 ≤ c) (h : p ≤ u) :
    c*(1+p)-1 ≤ c*(1+u)-1 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ u-p)]

theorem drop_later_trace (u x y z : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (h : z * y = (1+u)*x) :
    z-1 ≤ (1+u)*x-1 := by
  have hz : 0 ≤ z := by
    by_contra! hn
    have : z*y < 0 := mul_neg_of_neg_of_pos hn (by linarith)
    rw [h] at this
    exact this.not_ge (by positivity)
  nlinarith [mul_nonneg hz (by linarith : 0 ≤ y-1)]

theorem two_distinct_labels (s k : ℤ) (hs : Even s) (hk : Odd k)
    : k ≠ 0 ∧ 2*k ≠ 2*s := by
  rcases hs with ⟨u, hu⟩
  rcases hk with ⟨v, hv⟩
  constructor <;> omega

theorem orbit_square (m k y : ℝ) (hm : k ≤ m) (h₀ : 0 ≤ m) :
    k * (m*y^2) ≤ (m*y)^2 := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) h₀) (sq_nonneg y)]

theorem join_squares (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 + y^2 ≤ (x+y)^2 := by
  nlinarith [mul_nonneg hx hy]

theorem fourier_positive (x : ℝ) (h : x = 1 ∨ x = -1) :
    0 < 1 + x/2 := by
  rcases h with h | h <;> linarith

theorem quadratic_replacement (a b v p k : ℝ)
    (ha : |a| ≤ v) (hb : |b| ≤ p) (hk : 0 ≤ k) :
    k*(a*b) ≤ k*(v*p) := by
  apply mul_le_mul_of_nonneg_left _ hk
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem fourier_value (n d v p : ℝ) :
    (v+(n-1)*p)^2+(d-1)*(v-p)^2 =
      d*v*v+2*(n-d)*v*p+(n*n-2*n+d)*p*p := by ring

theorem shift_sum_one (v p : ℝ) :
    (v+p)^2 + (v-p)^2/2 = (3*v^2+2*v*p+3*p^2)/2 := by ring

theorem shift_sum_two (v p : ℝ) :
    (v+3*p)^2 + (9/4-1)*(v-p)^2 =
      (9*v^2+14*v*p+41*p^2)/4 := by ring

theorem shift_sum_three (v p : ℝ) :
    (v+7*p)^2 + (27/8-1)*(v-p)^2 =
      (27*v^2+74*v*p+411*p^2)/8 := by ring

theorem scalar_first_bound (r d f x : ℝ) (hr : 1 < r)
    (hx : x ≤ d) (h : r*d ≤ 2*r*f+x) : d ≤ (2*r*f)/(r-1) := by
  apply (le_div_iff₀ (by linarith : 0 < r-1)).mpr
  nlinarith

theorem old_corner (p m w a : ℝ) (hp : 0 ≤ p)
    (hm : 1 ≤ m)
    (h : p*m ≤ (1+w)^2*a) : p ≤ (1+w)^2*a := by
  nlinarith [mul_nonneg hp (by linarith : 0 ≤ m-1)]

theorem interpolation (d ds dt z : ℝ) (hz : 0 ≤ z) (ht : z ≤ 1)
    (h : d ≤ z*dt+(1-z)*2*ds) :
    d ≤ max dt (2*ds) := by
  rcases le_total dt (2*ds) with h₀ | h₀
  · rw [max_eq_right h₀]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr h₀)]
  · rw [max_eq_left h₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₀)]

theorem variable_length (M s A F H B G : ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (h₂ : M ≤ 2*s) (hB : B ≤ H)
    (h : M*(F-H) ≤ (2*s-M)*(G-H)) :
    s*M*A*(F-H) ≤ (2*s-M)*s*A*(G-B) := by
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hB G)
    (sub_nonneg.mpr h₂)
  have j := mul_le_mul_of_nonneg_left (h.trans hh) (by positivity : 0 ≤ s*A)
  linarith

theorem corner_sequence (f g u s t : ℝ)
    (hu : f ≤ u) (hs : g ≤ s)
    (h : t ≤ max f (2*g)) : t ≤ max u (2*s) := by
  exact h.trans (max_le_max hu (by linarith))

theorem fourth_clock (x y d : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ 256*x) (hd : 65536*x ≤ d) :
    65536 * y^2 ≤ d^2 := by
  have : 256*y ≤ d := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr this)
    (by linarith : 0 ≤ d+256*y)]

theorem final_clock (a b c : ℝ) (h : a ≤ 65536*b) (h' : 65536*b ≤ c) :
    a ≤ c := h.trans h'

theorem merge_purity (p q : ℝ) (hq : 1/2 ≤ q) (h : p ≤ q)
    (hb : 1/2 ≤ p) : p^2+(1-p)^2 ≤ q^2+(1-q)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ p+q-1)]

theorem purity_test :
    1+(8698/100000:ℝ)^2 < (85277/100000:ℝ)*(1+8698/100000)^2 := by norm_num

theorem original_rate (m : ℝ) (h : 405454891/100000000 ≤ 6*m) :
    67575/100000 ≤ m := by linarith

theorem relaxed_rate (m : ℝ) (h : 7190191/100000000 ≤ 6*m) :
    1198/100000 ≤ m := by linarith

end UnifiedTheory.Audit.WilsonHalfShiftBounds

