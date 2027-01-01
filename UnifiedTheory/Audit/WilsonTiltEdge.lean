/-
Finite scalar checks for WILSON_TILT_EDGE.
No formalization of the graph counts, interlacing, or the interval computations.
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
namespace UnifiedTheory.Audit.WilsonTiltEdge

theorem supporting (g f x c k : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : g ≤ k*f ∨ x ≤ c) :
    g*x ≤ k*(f*x)+max (g-k*f) 0*c := by
  rcases h with h | h
  · have ha := mul_nonneg (le_max_right (g-k*f) 0) hc
    nlinarith only [ha, mul_le_mul_of_nonneg_right h hx]
  · have ha := mul_le_mul_of_nonneg_right (le_max_left (g-k*f) 0) hx
    have hb := mul_le_mul_of_nonneg_left h (le_max_right (g-k*f) 0)
    nlinarith only [ha, hb]

theorem spectrum_cut {ι : Type*} (s : Finset ι) (g f x d : ι → ℝ)
    (k z v : ℝ) (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h : ∀ i ∈ s, g i ≤ k*f i ∨ x i ≤ z*d i)
    (hv : ∑ i ∈ s, f i*x i ≤ v) :
    ∑ i ∈ s, g i*x i ≤ k*v+z*(∑ i ∈ s, max (g i-k*f i) 0*d i) := by
  calc
    _ ≤ ∑ i ∈ s, (k*(f i*x i) + z*(max (g i-k*f i) 0*d i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm z]
      exact supporting _ _ _ _ _ (hx i hi) (mul_nonneg hz (hd i hi)) (h i hi)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hv hk) (le_refl _)

theorem quadratic_cap (z c a H : ℝ)
    (hb : z^2 ≤ c+a*z) (hl : a ≤ 2*H) (hh : c+a*H < H^2) :
    z < H := by
  apply lt_of_not_ge
  intro h
  nlinarith only [hb, hh, mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ z+H-a from by linarith)]

theorem capped_original (z : ℝ)
    (h : z^2 ≤ 7163252826/10^11+7714157233/10^11*z) :
    z < 308980/10^6 := by
  exact quadratic_cap _ _ _ _ h (by norm_num) (by norm_num)

theorem capped_second (z : ℝ)
    (h : z^2 ≤ 6801852826/10^11+7701557233/10^11*z) :
    z < 302140/10^6 := by
  exact quadratic_cap _ _ _ _ h (by norm_num) (by norm_num)

theorem capped_third (z : ℝ)
    (h : z^2 ≤ 6754852826/10^11+7701557233/10^11*z) :
    z < 301248/10^6 := by
  exact quadratic_cap _ _ _ _ h (by norm_num) (by norm_num)

theorem secant (X z H : ℝ) :
    (H-z)*X^3 + (z-X)*H^3 - (H-X)*z^3 =
       (z-X)*(H-z)*(H-X)*(H+z+X) := by ring

theorem cubic_cap (X z H Y m : ℝ) (hx : 0 ≤ X) (hz : 0 ≤ z)
    (hh : z ≤ H) (hy : X^3 ≤ Y) (he : H^3 ≤ Y+m*(H-X)) :
    z^3 ≤ Y+m*max (z-X) 0 := by
  by_cases h : z ≤ X
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact (pow_le_pow_left₀ hz h 3).trans hy
  replace h : X < z := lt_of_not_ge h
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  have pos : 0 < H-X := sub_pos.mpr (h.trans_le hh)
  have pr := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le)
    (sub_nonneg.mpr hh)) pos.le) (show 0 ≤ H+z+X from by linarith)
  rw [← secant] at pr
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [pr, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.le)]

theorem fourth (z X Y m R : ℝ) (hz : 0 ≤ z) (hm : 0 ≤ m) (hr : 0 ≤ R)
    (hb : z^2 ≤ z*X+R) (hc : z^3 ≤ Y+m*max (z-X) 0) :
    z^4 ≤ z*Y+m*R := by
  have ha : z*max (z-X) 0 ≤ R := by
    by_cases h : z ≤ X
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact hr
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hc hz, mul_le_mul_of_nonneg_left ha hm]

theorem family (x d T U a m : ℝ) (h : x+d ≤ T) (hd : d ≤ U)
    (ha : 0 ≤ a) (hl : a ≤ m) : a*x + m*d ≤ a*T+(m-a)*U := by
  nlinarith only [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hl)]

theorem nonneutral (z d m : ℝ) (hd : 0 ≤ d) (hm : 2*z+d ≤ m) :
    (z+d)^2 ≤ z^2+m*d := by
  nlinarith [mul_le_mul_of_nonneg_right hm hd]

theorem conservative_rounding :
    (7967835985:ℝ) - 3562539967 = 4405296018 ∧
    (4405296018:ℝ) < 7968000000-3562703981 ∧
    (4405296018:ℝ) > 7968000000-3563000000 := by norm_num

theorem sums :
    (9524296434:ℝ)/10^12+181566662/10^12 < 970600/10^8 ∧
    (8703458887:ℝ)/10^12+181087326/10^12 < 888500/10^8 ∧
    (8606041722:ℝ)/10^12+180826278/10^12 < 878700/10^8 := by norm_num

theorem rates :
    min (10122113:ℝ) 10006543 > 10006000 ∧
    min (16393312:ℝ) 16235130 > 16235000 ∧
    min (17082182:ℝ) 16924004 > 16924000 := by norm_num

end UnifiedTheory.Audit.WilsonTiltEdge
