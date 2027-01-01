/-
  Binary survival estimates, spectral plane bounds and margins.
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
namespace UnifiedTheory.Audit.WilsonInvariantPersistence
open Finset
open scoped RealInnerProductSpace


theorem nodal_rayleigh (q r x c : ℝ) (he : x-c = q*r) (hc : 0 ≤ c) :
    q*r ≤ x := by linarith

theorem opposite_cap (q p a b : ℝ)
    (ha : a ≤ q + (1-q)*p) (hb : b ≤ q + (1-q)*(1-p)) :
    min a b ≤ (1+q)/2 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem compressed_secant (u v w k a t : ℝ)
    (ht : 0 < t) (hu : u ≤ a) (hv : k ≤ v)
    (h : v-u ≤ t*(w-v)) :
    (k-a)/t ≤ w-v := by
  rw [div_le_iff₀ ht]
  linarith

theorem one_more (a b c d r : ℝ) (hb : 0 < b) (hd : 0 < d)
    (hc : 0 < c) (hr : 0 ≤ r) (ha : r*b ≤ a) (h : c ≤ d) :
    r ≤ (a/c)/(b/d) := by
  rw [le_div_iff₀ (by positivity : 0 < b/d), le_div_iff₀ hc]
  calc
    r * (b/d) * c ≤ r * (b/d) * d :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = r*b := by field_simp
    _ ≤ a := ha

theorem sample_bound (a δ : ℝ) (ha : a ≤ δ^2 / 1000000) :
    a ≤ (δ/100)^2 /100 := by linarith

theorem second_level (d p m : ℝ) (hd : d ≤ p) (hm : p ≤ m + d/100) :
    (99/100)*p ≤ m := by linarith

theorem fast_projection (h u v : ℝ) 
    (hb : u*(99/100*h) ≤ 1) (hv : v ≤ (2/100*h + h/100)*u) :
    v ≤ 3/99 := by
  linarith

theorem plane_cost (a b E : ℝ) (ha : a ≤ 1/16)
    (hb0 : 0 ≤ b) (hb : b ≤ 3/99) (he : E ≤ 9*a/8 + b^2) :
    E < 75/1000 := by nlinarith

theorem balanced_direction (x y : ℝ)
    (hx : x^2 = 1/2) (hx0 : 0 ≤ x) (hy : x - 1/20 ≤ y) :
    43/100 < y^2 := by
  have h : 707/1000 < x := by nlinarith
  nlinarith

theorem compression_threshold (z E : ℝ) (hz : 43/100 < z)
    (he : E ≤ 75/1000) :
    825/1000 < 1-E/z := by
  have hp : 0 < z := by linarith
  have : E/z < 175/1000 := by rw [div_lt_iff₀ hp]; linarith
  linarith

theorem low_ratio (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : u ≤ (101/100)*x) (hu0 : 0 < u) (hv : (99/100)*y*x ≤ v) :
    y/2 < v/u := by
  rw [lt_div_iff₀ hu0]
  nlinarith [mul_le_mul_of_nonneg_left hu hy.le, mul_pos hy hx]

theorem high_ratio (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hy' : y ≤ 1/4) (hu : (99/100)*x ≤ u)
    (hv : v ≤ (y^2 + y/100)*x) :
    v/u < y/2 := by
  rw [div_lt_iff₀ (by linarith : 0 < u)]
  have h : y^2 + y/100 ≤ (26/100)*y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h hx.le,
    mul_le_mul_of_nonneg_left hu hy.le, mul_pos hy hx]

end UnifiedTheory.Audit.WilsonInvariantPersistence
