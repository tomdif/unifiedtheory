import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra in WILSON_MAGNETIC_INTERVAL.md. -/
namespace UnifiedTheory.Audit.WilsonMagneticInterval

theorem bracket_floor (a b c : ℝ) (ha : 239/1000 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 1/6) (hc : 123/1000 ≤ c) :
    3/100 ≤ a-b+b*(2*c-3*b) := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hb'), mul_le_mul_of_nonneg_left hc hb]

theorem bracket_slope (b c da db dc : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1/6) (hc : c ≤ 1/8)
    (ha : -1/40 ≤ da) (hu : db ≤ 0) (hv : -1/80 ≤ dc) :
    -3/100 ≤ da + (2*c-6*b-1)*db+2*b*dc := by
  have h : 0 ≤ (2*c-6*b-1)*db := mul_nonneg_of_nonpos_of_nonpos (by linarith) hu
  nlinarith [mul_le_mul_of_nonneg_left hv hb]

theorem first_increase (a d r : ℝ) (h : 3/100 ≤ a) (hd : -3/100 ≤ d)
    (hr : -1/10 ≤ r) : 0 < (3+2*r)*a+d := by nlinarith

theorem second_increase (j A D y : ℝ) (hj : 2 ≤ j)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hv : (j-1)*D ≤ (289/1000)*A)
    (hy : -(28/100)*A-j*D ≤ y) :
    0 ≤ A-D ∧ 0 ≤ (3/2)*(A-D)+y := by
  have h : D ≤ (289/1000)*A := by nlinarith
  constructor <;> linarith

theorem two_channels (a b c t s : ℝ) (h : b = (1+2*t*s)*a + 2*t*c) :
    b - a = 2*t*(s*a+c) := by rw [h]; ring

theorem derivative_difference (a b n u r t : ℝ)
    (h : b = (n-1+r-u)*a) :
    (1+2*u*t)*a+2*t*b = a*(1+2*t*(n-1+r)) := by rw [h]; ring

theorem angle_transfer (a b k p c : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (hb : k ≤ b) (hp : p ≤ c) :
    a*k*p ≤ a*b*c := by
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg ha hk) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) hc)

theorem repeated_charges (j n : ℝ) (hn : j ≤ n) (hm : n ≤ 2*j) :
    3*j/2 ≤ 36*j/10-11*n/1000-3*(2*j-n)/2-28*(2*n-2*j)/100 := by
  linarith

theorem occupancy_slack :
    (9/10:ℝ)*4-3/2-3/2-2/10 > 0 ∧
    (9/10:ℝ)*6-4*(28/100) > 3/2 ∧
    (9/10:ℝ)*4-56/100-106/10000 > 3 := by norm_num

theorem weighted_gram (a r y z d : ℝ)
    (hz : 0 ≤ z) (hd : 0 ≤ d)
    (h : a*r ≤ 1) (hy : y ≤ a*r*z*d) : y ≤ z*d := by
  nlinarith only [hy,mul_le_mul_of_nonneg_right h (mul_nonneg hz hd)]

theorem weighted_trace (a r y d : ℝ)
    (hd : 0 ≤ d) (h : a*r ≤ 1) (hy : y ≤ a*r*d) : y ≤ d := by
  nlinarith only [hy,mul_le_mul_of_nonneg_right h hd]

theorem rescaled (a x V K : ℝ) (h : a^2*V=K) (hv : K*x^6 ≤ V) (hk : 0 < K) :
    (a*x^3)^2 ≤ 1 := by
  apply le_of_mul_le_mul_right _ hk
  rw [one_mul]
  calc
    (a*x^3)^2*K = a^2*(K*x^6) := by ring
    _ ≤ a^2*V := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
    _ = K := h

theorem rescaled_root (a x s q : ℝ) (h : a*x^3 ≤ 1)
    (hs : s^2=a) (hq : q^2=x^3) : s*q ≤ 1 := by
  have h0 : (s*q)^2 ≤ 1 := by rw [mul_pow, hs, hq]; exact h
  nlinarith

theorem ledger :
    let p : ℝ := 7861354867/10^12
    let m : ℝ := 131970/10^6
    let x : ℝ := 1015/10^6
    let y : ℝ := 5565/10^6
    let a : ℝ := 1663/10^5
    let b : ℝ := 435/10^5
    let c : ℝ := 136/10^5
    let d : ℝ := 56/10^5
    p+m*a+6*x*b+2*y*b+3*b^2+3*c^2+d^2 < 102/10000 := by norm_num

end UnifiedTheory.Audit.WilsonMagneticInterval
