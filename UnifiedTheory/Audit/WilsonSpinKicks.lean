/-
Selected algebra in WILSON_SPIN_KICKS.md. The representation bounds, the
estimates on the time kernels and the infinite-dimensional proof are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSpinKicks

theorem different_rows {p q : ℝ} (h : q < p) :
    1 < p + (1-q) := by linarith

theorem periodic_peak {r x y : ℝ} (hr : r ≠ 12)
    (h : r*y = 12*x) : r/(r-12)*(x-y) = x := by
  have h0 : r-12 ≠ 0 := sub_ne_zero.mpr hr
  field_simp
  linarith

theorem periodic_max {r x y u : ℝ} (h : r*(x-y) = u)
    (h0 : u = 0) (hr : r ≠ 0) : x = y := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans h0)).resolve_left hr)

theorem periodic_path (p q r : ℝ) :
    (3/8*p+35/104*q*(18/(18+16/3))+1/16*r)/8 =
    (3/8*p+35/104*q+1/16*r-8/104*q)/8 := by ring

theorem envelope_disc (a b F : ℝ) :
    (3-F-a*F^2/6)^2-(9-6*F+(1-a)*F^2+b*F^3/3) =
    (a-b)*F^3/3 + a^2*F^4/36 := by ring

theorem envelope_map {a b F y s t : ℝ}
    (hy : y = a*F^2/6) (ht : t = s-F-y)
    (hd : (3-s)^2 = 9-6*F+(1-a)*F^2+b*F^3/3) :
    (2*(a-b)*F^3/6+2*F*t+(y+t)^2)/6=t := by
  rw [ht,hy]
  linarith

theorem sector_low {s F y : ℝ} (hy : y < 2*(3-s)+2*(1-161/208)*F) :
    (s-(1-161/208)*F)/3 < 1-y/6 := by linarith

theorem sector_high {s y : ℝ} (hy : y < 3*(3-s)) :
    s/3 < 1-y/9 := by linarith

theorem linear_cost {n : ℝ} (hn : 1 ≤ n) :
    2*(n*(n+2))/(n+1) ≤ 3*n ∧ 3*n ≤ n*(n+2) := by
  have h0 : 0 < n+1 := by linarith
  rw [div_le_iff₀ h0]
  constructor <;> nlinarith

theorem top_channel (n m : ℝ) :
    (n*(n+2)+m*(m+2)-(n+m)*(n+m+2))/2 = -n*m := by ring

theorem loss_six {n m l : ℝ} (h : l ≤ n+m-2) :
    3*l ≤ 3*n+3*m-6 := by linarith

theorem marginal_parts {p q r : ℝ} (h : p-q=0) (hb : p+q ≤ r) :
    p ≤ r/2 ∧ q ≤ r/2 := by constructor <;> linarith

theorem first_moment (J w : ℝ) :
    (J+w*(J-6))/2 = (1+w)/2*J-3*w := by ring

theorem pair_estimate (X Y w : ℝ) :
    ((1+w)/2*(X*Y+Y*X)-3*w*X^2)/12 =
    (1+w)/2*X*Y/6-w*X^2/4 := by ring

def weight (z : ℝ) := 1-2*(1-z)^2

theorem symmetric_ends (d : ℝ) :
    weight (1-d)=1-2*d^2 ∧ weight (1+d)=1-2*d^2 := by
  unfold weight
  constructor <;> ring

theorem radius_speed {z : ℝ} (hz : 0 < z) :
    -(1-z)/2 = 1/2-(1+weight z)/2*(3/z)/6 := by
  unfold weight
  field_simp
  ring

theorem critical_speed {z w : ℝ} (hz : 0 < z) :
    -3*(3*w/4)/z^2 = -w*(3/z)^2/4 := by
  field_simp

theorem cooling_speed {z w : ℝ} (hz : 0 < z) :
    -3*6*(z-(1/2+3*w/8))/z^2 = -6*(3/z)+(1+3*w/4)*(3/z)^2 := by
  field_simp
  ring

theorem cooling_upper {X Y w : ℝ} (h : 12*X ≤ Y)
    (hc : -1/2+(1+w)/2*X/6 ≤ 0) :
    (-1/2+(1+w)/2*X/6)*Y-w*X^2/4 ≤ -6*X+(1+3*w/4)*X^2 := by
  linarith only [mul_le_mul_of_nonpos_left h hc]

theorem reserve_sign {X Y w d a : ℝ} (hx : 0 ≤ X) (hd : 0 ≤ d)
    (h : 12*X ≤ Y) :
    (a-1/2+(1+(w-d))/2*X/6)*Y-(w-d)*X^2/4 ≤
    (a-1/2+(1+w)/2*X/6)*Y-w*X^2/4 := by
  have h3 : 3*X ≤ Y := by linarith
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hd hx)]

theorem kick_inclusion {u v w g : ℝ} (hw : 0 < w)
    (hg : g < w^2/8*(1/u-1/v)) :
    3/v + 24*g/w^2 < 3/u := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity : 0 < w^2)]
  simp only [div_eq_mul_inv, one_mul] at hg ⊢
  linarith

theorem slope_nonpositive {z r : ℝ} (hz : 0 < z) (hr : r ≤ z) :
    -1/2+r*(3/z)/6 ≤ 0 := by
  field_simp
  linarith

theorem clock_integrand {z r : ℝ} (hz : 0 < z) (hr : r < z) :
    0 < 6*(1-r/z) := by
  have h : r/z < 1 := (div_lt_one hz).2 hr
  linarith

theorem log_primitive {z l r : ℝ} (hz : 0 < z) (hl : 0 < l)
    : 6-r/l*(6-6*(z-l)/z)=6*(1-r/z) := by
  field_simp
  ring

end UnifiedTheory.Audit.WilsonSpinKicks

