import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra and scalar inequalities for WILSON_ISOTROPIC_ALIASES. -/
namespace UnifiedTheory.Audit.WilsonIsotropicAliases

theorem connector_integral (x y : ℝ) :
    1 - x/2 - y/2 + x*y/3 = 1-(x+y)/2+x*y/3 := by ring

theorem polarization :
    (1:ℝ)/12 + 8/128/8 + 4/288/12 = 319/3456 ∧
    (1:ℝ)/12 + 4/32/4 = 396/3456 := by norm_num

theorem diag_avg (s t : ℝ) :
    3/8-s/48-t/48+(1/18-s/36)*(1/2-t/4) =
    (58 - 5*(s+t) + s*t)/144 := by ring

theorem offdiag_avg (s t : ℝ) :
    ((12-3*(s+t)+s*t)/48)/4 + (53/144-s/36+53/144-t/36)/8 =
    (178-22*(s+t)+6*s*t)/1152 := by ring

theorem offdiag_after_projection (a b c d : ℝ) :
    178-22*(c+d)+6*c*d - (178-22*(a+b+c+d)+6*(a*b+a*c+a*d+b*c+b*d+c*d)
    +(22*a-6*a*(b+c+d))+(22*b-6*b*(a+c+d))) = 6*a*b := by ring

theorem diag_after_projection (x s p : ℝ) :
    174-10*s+p-(178-22*(x+s)+6*(x*s+p)+2*(22*x-6*x*s)) =
    -4+12*s-5*p-22*x+6*x*s := by ring

theorem projected_loss (x s p : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 3) (hp : 0 ≤ p) :
    -4+12*s-5*p-22*x+12*x*s ≤ (50/3)*s := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hs'),
    mul_nonneg (sub_nonneg.mpr hx') hs]

theorem chord (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3) :
    7*s/96 ≤ (1-(1-s/6)^3)/4 := by
  have h := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) (show 0 ≤ 15-s by linarith)
  linarith

theorem net_loss : (7:ℝ)/96-4*(50/3)/1152=13/864 := by norm_num

theorem row_projection (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    x*y ≤ (x+y)/4 := by
  nlinarith [sq_nonneg (x-y), mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr h)]

theorem linear_omission (u z : ℝ) :
    -(2*z-u)/2=(u-2*z)/2 := by ring

theorem small_factor (r : ℝ) : (2*r-1)*(1-r) ≤ 1/8 := by
  nlinarith [sq_nonneg (4*r-3)]

theorem principal_remainder (r : ℝ) (hr : 1/2 ≤ r) :
    (2*r-1)*(1-r^2)/2 ≤ 1/8 := by
  have h := mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sq_nonneg (1-r))
  linarith [small_factor r]

theorem loss_expansion (u d t : ℝ) (hu : u ≤ 1) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1-(1-u-d)^2*(1-t) ≤ 2*u-u^2+(1-u)^2*t+2*(1-u)*d := by
  linarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr ht'),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hd) ht]

theorem spread_case (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 4/7) :
    (1-u)^2*(u/2+u^2/4)+2*(1-u)*(u^2/8) ≤ u/2 := by
  have h := mul_nonneg (sq_nonneg u) (show 0 ≤ 2+u-u^2 by nlinarith)
  linarith

theorem spread_pole (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 4/7) :
    4 ≤ (5-4*u)*(1+u) := by
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]

theorem concentrated_left :
    (3:ℝ)/2-(1-4/5)*(1-0)*(3-0)-(4/5)/(1-4/5*0) > 0 ∧
    (3:ℝ)/2+4/7-(1-4/5)*(1-4/7)*(3-4/7)-(4/5)/(1-4/5*(4/7)) > 0 := by
  norm_num

theorem concentrated_right (u : ℝ) :
    (3/2+u)*(1-u)-1=(1/2-u)*(1+u) := by ring

theorem pole_factor (u a : ℝ) :
    (1-a)*(7*u/2) = 7/32*(4*(4*u*(1-a))) := by ring

theorem lower_iteration : (1:ℝ)/12-7/32+1/4*(-13/72) = -13/72 := by norm_num

theorem upper_iteration : (1:ℝ)/12+1/4*(1/9)=1/9 := by norm_num

theorem inverse_change : (12:ℝ)^2*(13/72)=26 := by norm_num

theorem mask_sum : (1:ℝ)/12/(1-1/64)=16/189 := by norm_num

end UnifiedTheory.Audit.WilsonIsotropicAliases
