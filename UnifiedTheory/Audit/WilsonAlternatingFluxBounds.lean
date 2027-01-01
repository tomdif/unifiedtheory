/-
  Scalar steps for the alternating flux calculation and spatial interpolation.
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
namespace UnifiedTheory.Audit.WilsonAlternatingFluxBounds
open Finset
open scoped RealInnerProductSpace


theorem initial_bit :
    (11384/1000000:ℝ)^2*(26754/1000000) < 35/10000000 := by norm_num

theorem bit_sector (x v : ℝ) (hx : 0 ≤ x) (h : x ≤ v) :
    x^3 ≤ v^2*x := by
  have hv := hx.trans h
  nlinarith [mul_nonneg (by nlinarith : 0 ≤ v^2-x^2) hx]

theorem twist_normalization (C u p d z : ℝ)
    (hp : p ≤ C) (hu : 0 ≤ u) (ht : (1-2*p)*(1+u) ≤ 1-d+z) :
    d ≤ 2*C - (1-2*C)*u+z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hu]

theorem retain_moment (p e y H : ℝ) (hH : 0 < H)
    (hp : 2*p ≤ 1) (h : e^2 ≤ H*y) :
    (1-2*p)*e^2/H ≤ (1-2*p)*y := by
  apply (div_le_iff₀ hH).mpr
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)]

theorem square_remainder (p v e : ℝ)
    (hp : 0 ≤ p) (h1 : p ≤ 1/1000) (hv' : v ≤ 8) :
    2*v*(p+e)^2+e^2/2 ≤ (32/1000)*p+33*e^2 := by
  have h : 2*v*(p+e)^2 ≤ 2*8*(p+e)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith [sq_nonneg (p-e),sq_nonneg e,
             mul_nonneg hp (sub_nonneg.mpr h1)]

theorem spectator_step (p v e x y : ℝ)
    (h₀ : 2*v*(p+e)^2+e^2/2 ≤ (32/1000)*p+33*e^2)
    (h : e^2 ≤ x/1000)
    (h' : y ≤ v*p + 2*v*(p+e)^2+e^2/2) :
    y ≤ (v+32/1000)*p + 33/1000*x := by linarith

theorem four_spectator (p q u w : ℝ) (h : p ≤ q) (hn : 0 ≤ q)
    (h₁ : u ≤ (4+32/1000)*p+33/1000*q)
    (h₂ : w ≤ (4+32/1000)*u+33/1000*q) : w ≤ 18*q := by linarith

theorem eight_spectator (p q u w : ℝ) (h : p ≤ q) (hn : 0 ≤ q)
    (h₁ : u ≤ (8+32/1000)*p+33/1000*q)
    (h₂ : w ≤ (8+32/1000)*u+33/1000*q) : w ≤ 70*q := by linarith

theorem flux_square (z p : ℝ) :
    ((z*p)^2*z)^2 = z^6*p^4 := by ring

theorem exponent_reserve (w a x : ℝ) (h : 4*w+6/10 ≤ 15) :
    4*(w-(a*x+5))+6/10 ≤ -(a*(4*x)+5) := by linarith

theorem long_reserve (v w a m k : ℝ) (hc : k+2/10 ≤ 5)
    (hv : 1 ≤ v) (hw : 1 ≤ w) :
    v*w*(k-a*m^2-5)+(v*w+w)/10 ≤ -a*m^2*(v*w) := by
  have hp : 0 ≤ v*w := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc hp,
             mul_nonneg (by linarith : 0 ≤ v-1) (by linarith : 0 ≤ w)]

theorem small_cube (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (h : 5*u ≤ s) : 5*(5*u^2) ≤ s^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s+5*u by positivity)]

theorem small_q3_sharp :
    (27*((21/10:ℝ)^3)^2+74*(21/10)^3*(33/1000)+411*(33/1000)^2)/512 < 5 := by
  norm_num

theorem interpolate_four (x : ℝ) :
    4*(1-x) = 4*(1-2*x)+2*(2*x) := by ring

theorem spatial_score (a e θ z : ℝ) (h : 0 ≤ θ)
    (h₁ : a ≤ z) : θ*a - e ≤ θ*z - e := by
  linarith [mul_le_mul_of_nonneg_left h₁ h]

theorem increasing_profile (a b f g t s : ℝ)
    (ha : a ≤ b) (hb : b ≤ f) (ht : t ≤ s) (hs : s ≤ 1)
    (hg : 0 ≤ g) :
    g*t+(1-t)*a+t*f ≤ g*s+(1-s)*b+s*f := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hg,
             mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha),
             mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ f-a)]

theorem small_area_margin :
    48^2*(100/1000:ℝ)+5 < 24094752131/100000000 := by norm_num

theorem first_rate :
    (1198/100000:ℝ)*6 < 7190191/100000000 := by norm_num

end UnifiedTheory.Audit.WilsonAlternatingFluxBounds

