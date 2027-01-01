/-
Finite deductions for WILSON_SQUARE_TANGENT.md.
The projection estimates, the chart dynamics and the directed barrier table
are independent parts of the argument.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSquareTangent

theorem haar_param {t : ℝ} (ht : 0 < t) :
    (1+4*t)^2/(16*t) - 1 = (4*t-1)^2/(16*t) := by
  field_simp
  ring

theorem haar_moment {t : ℝ} (ht : 0 < t) :
    2*((1+4*t)^2/(16*t))*(1-(4*t-1)/(4*t+1))-1 = 1/(4*t) := by
  have hh : 0 < 4*t+1 := by positivity
  field_simp
  ring

theorem four_slots {a t n x h i j k : ℝ} (ih : 4*t*h ≤ a*n-x)
    (ii : 4*t*i ≤ a*n-x) (ij : 4*t*j ≤ a*n-x) (ik : 4*t*k ≤ a*n-x) :
    x+t*(h+i+j+k) ≤ a*n := by linarith

theorem open_slots {x t n k p : ℝ} (ht : 0 ≤ t)
    (hx : 4*x = n) (hp : 16*p ≤ k*n) :
    x+t*p ≤ ((4+k*t)/16)*n := by
  linarith only [hx,mul_le_mul_of_nonneg_left hp ht]

theorem low_sum {x y z a b c m r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hc : 3*c/4 ≤ m) (h : 3*x+3*y+4*z ≤ 4*r) :
    (a*x+b*y+c*z)/2 ≤ 2*r*m/3 := by
  linarith only [mul_le_mul_of_nonneg_right h hm,
    mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right hb hy,
    mul_le_mul_of_nonneg_right hc hz]

theorem two_orientations {x y m s : ℝ} (hs : 0 ≤ s) (hx : x ≤ m) (hy : y ≤ m) :
    (x*s + y*s)/2 ≤ m*s := by
  linarith only [mul_le_mul_of_nonneg_right hx hs,mul_le_mul_of_nonneg_right hy hs]

theorem neighbor_count : 4*(4-1) = 12 ∧ 4*((4-1)*(4-1)) = 36 := by decide

theorem marked_right {a r f x y t h : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hf : f ≤ x) (hh : y/t ≤ h) :
    a*f+r*y/t ≤ a*x+r*h := by
  rw [mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hh hr)

theorem low_neighbor {u w c b : ℝ} :
    u+w+c*(1+b)^3/2-c/2 = u+w+c*((1+b)^3-1)/2 := by ring

theorem high_source {h r r₀ d speed w f : ℝ} (hr : r₀ ≤ r) (hh : r ≤ h)
    (h0 : 0 ≤ r₀) (hd : 4*d ≤ speed) (hs : 0 ≤ speed) (hw : speed ≤ w) :
    4*d*(h-r)-w*h+f ≤ f-speed*r₀ := by
  have ht : 0 ≤ h := h0.trans (hr.trans hh)
  linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right hw ht,mul_le_mul_of_nonneg_left hr hs]

theorem high_tangent {h d speed w f : ℝ} (hh : 0 ≤ h) (hd : 4*d ≤ speed)
    (hw : speed ≤ w) : (4*d-w)*h+f ≤ f := by
  linarith only [mul_le_mul_of_nonneg_right (hd.trans hw) hh]

theorem linear_speed {step t u hi w : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hh : u ≤ hi) (hw : 0 ≤ w) (h : hi*t*w ≤ step) :
    w ≤ step/(t*u) := by
  rw [le_div_iff₀ (mul_pos ht hu)]
  linarith only [h,mul_le_mul_of_nonneg_right hh (mul_nonneg ht.le hw)]

theorem sixth_power {v : ℝ} (hp : 0 ≤ v) (hu : v ≤ 1) {n : ℕ} (hn : 6 ≤ n) :
    v^n ≤ v^6 := pow_le_pow_of_le_one hp hu hn

theorem row_time : 96215856646602 > (96 : ℕ)*10^12 := by decide

theorem chart_returns :
    let k : ℝ := 1/40
    let u : ℝ := 104/59
    k*u < 1 ∧ k^4*(91198466314159/10^15) < 1/10^6 ∧
    (k*u)^6*(156259190342394/10^15) < 1/10^6 := by norm_num

theorem tangent_returns :
    let k : ℝ := 1/40
    let u : ℝ := 104/59
    1653254045542305/10^15 < (169:ℝ)/100 ∧
    100*k^2*u^6*(671858479264602/10^15) < 169/100 ∧ 169/100*k^4 < 1 := by norm_num

theorem bessel_bound :
    let r : ℝ := 96/1000
    let A := (1-r^2/8)/((1-r^2/12)*(1-r^2/4))
    r*A/4 < 1/40 ∧ 169/100*(7*A/8)^4 < 1 := by norm_num

theorem circle_image :
    let r : ℝ := 9595/10^5
    r+r^2/(2*(100-r^2)) < 96/1000 := by norm_num

theorem strip_gain :
    let a : ℕ := 3*31415^2*9595
    let b : ℕ := 22*10000^2*10^5
    3500^4*(3*a*b)^7 > 96^4*(3*b^2+a^2)^7 := by decide

end UnifiedTheory.Audit.WilsonSquareTangent
