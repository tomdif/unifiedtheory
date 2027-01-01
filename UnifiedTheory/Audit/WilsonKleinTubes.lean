/-
Finite estimates in WILSON_KLEIN_TUBES.md and WILSON_INVARIANT_TUBES.md.
Projection, the doubled-wall identity, analytic continuation, the Wilson
spectral hypotheses, and the passage to the continuum are outside this file.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonKleinTubes

open Real

theorem determinant_factor {z f g : ℂ} (hz : z = f*g) (hf : f = 0) : z = 0 := by
  simp [hz, hf]

theorem projected_root {α : Type*} (p q r : α → ℂ) (bound : α → Prop)
    (factor : ∀ z, p z = q z * r z) (full : ∀ z, p z = 0 → bound z)
    (z : α) (h : q z = 0) : bound z :=
  full z (determinant_factor (factor z) h)

theorem transport {b e d y h x Q : ℝ}
    (hd : 0 ≤ d) (ha : d ≤ 1) (hy : 0 ≤ y) (hx : y ≤ x)
    (he : e ≤ d*b + (1-d)*h) (hg : Q ≤ y-b) :
    d*Q - (1-d)*h ≤ x-e := by
  have hu := mul_le_mul_of_nonneg_left hg hd
  nlinarith [mul_le_of_le_one_left hy ha]

theorem adaptive_sample {x y a Q H d : ℝ}
    (hQ : 0 ≤ Q) (hH : H ≤ Q/8) (hx : a < x) (hy : x ≤ y)
    (hstep : y-a ≤ 2*(x-a)) (hd : d=(x-a)/(y-a)) :
    Q/4 ≤ d*Q - (1-d)*H := by
  have hp : 0 < y-a := by linarith
  have hl : 1/2 ≤ d := hd.symm ▸ (le_div_iff₀ hp).mpr (by linarith)
  have hu : d ≤ 1 := hd.symm ▸ (div_le_iff₀ hp).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ 1-d by linarith)]

theorem uniform_sample {x y P Q H d : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hstep : 8*(y-x)*(x*Q+P) ≤ x^2*Q)
    (hH : 2*x*H ≤ P) (hd : d=(x/2)/(y-x/2)) :
    Q/4 ≤ d*Q - (1-d)*H := by
  have hp : 0 < y-x/2 := by linarith
  have hi : d*Q - (1-d)*H = (x/2*Q-(y-x)*H)/(y-x/2) := by
    rw [hd]
    have hn : y-x/2 ≠ 0 := hp.ne'
    have hsub : 1-x/2/(y-x/2) = (y-x)/(y-x/2) := by
      conv_lhs => lhs; rw [← div_self hn]
      rw [← sub_div]
      ring
    rw [hsub]
    ring
  rw [hi, le_div_iff₀ hp]
  have hu := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hy)
  have hw := mul_nonneg (sub_nonneg.mpr hy) hP
  apply le_of_mul_le_mul_left _ hx
  have ht := mul_nonneg (sub_nonneg.mpr hy) (mul_pos hx hQ).le
  linarith only [hu, ht, hw, hstep, show 0 ≤ x^2*Q by positivity]

theorem modulus_overlap {a d Δ : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hp : 0 < Δ)
    (h : Δ*(1-a^2) ≤ d) : 2-2*a ≤ 2*d/Δ := by
  rw [le_div_iff₀ hp]
  nlinarith only [h, mul_nonneg hp.le (mul_nonneg ha (sub_nonneg.mpr hb))]

theorem product_step {x y z w : ℂ} (hx : ‖x‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖x*z - y*w‖^2 ≤ 2*‖z-w‖^2 + 2*‖x-y‖^2 := by
  have hi : x*z-y*w = x*(z-w)+(x-y)*w := by ring
  rw [hi]
  have hn := norm_add_le (x*(z-w)) ((x-y)*w)
  rw [norm_mul, norm_mul] at hn
  have hu := hn.trans (add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) hx)
    (mul_le_of_le_one_right (norm_nonneg _) hw))
  nlinarith [sq_nonneg (‖z-w‖-‖x-y‖), norm_nonneg (x*(z-w)+(x-y)*w)]

theorem product_clip {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    1-a*b ≤ (1-a)+(1-b) := by
  nlinarith

theorem line_contradiction {d Δ n e : ℝ} (hΔ : 0 < Δ) (hd : 0 ≤ d)
    (hs : d < Δ/100) (hn : 1-2*√(2*d/Δ) ≤ n)
    (he : e ≤ 4*d) (hL : Δ*n^2 ≤ e) : False := by
  have hm : 2*d/Δ < (1/5:ℝ)^2 := (div_lt_iff₀ hΔ).mpr (by linarith)
  have ht : √(2*d/Δ) < 1/5 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*d/Δ by positivity)]
  have hu : (3/5:ℝ)^2 ≤ n^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hu hΔ.le]

theorem pivot_to_half {Q H g : ℝ}
    (hp : 0 ≤ Q) (hh : H ≤ Q/100000)
    (hg : Q/100/3 - (2/3)*H ≤ g) : Q/500 ≤ g := by
  linarith

theorem first_remainder {D q B Q h : ℝ}
    (hb : 0 ≤ B) (hq : 0 ≤ Q) (he : Q/500 ≤ q)
    (hh : B*h ≤ Q*B/100000) (hd : D ≤ Q*B/100000) :
    D - (B/4)*(q-h) ≤ -(Q*B)/5000 := by
  nlinarith [mul_le_mul_of_nonneg_left he hb]

theorem folded_remainder {D q B Q h s : ℝ}
    (hb : 0 < B) (hq : 0 ≤ Q) (he : Q/500 ≤ q)
    (hh : B*h ≤ Q*B/100000) (hd : D ≤ Q*B/100000)
    (hs : B/2 ≤ s) :
    D - (s/2-B/8)*(q-h) ≤ -(Q*B)/5000 := by
  have hu : h ≤ Q/100000 := by apply le_of_mul_le_mul_left _ hb; linarith
  nlinarith [mul_nonneg (show 0 ≤ s/2 - B/4 by linarith)
    (show 0 ≤ q-h by linarith), mul_le_mul_of_nonneg_left he hb.le]

theorem combine_readings {K X Y a b : ℝ} (h1 : |K-X| ≤ a)
    (h2 : |K-Y| ≤ b) : |X-Y| ≤ a+b := by
  rw [abs_le] at *
  constructor <;> linarith

theorem endpoint_coefficient {A e x : ℝ}
    (h : |exp x-A*exp x| ≤ e) :
    |1-A| * exp x ≤ e := by
  rw [← abs_of_pos (exp_pos x) , ← abs_mul, sub_mul, one_mul]
  exact h

theorem exp_increment {x y : ℝ} (h : 0 ≤ y) (hc : y ≤ x) :
    x-y ≤ exp x-exp y := by
  have hy := Real.one_le_exp_iff.mpr h
  have ht := Real.add_one_le_exp (x-y)
  have hv := mul_le_mul_of_nonneg_right ht (exp_pos y).le
  rw [← Real.exp_add, sub_add_cancel] at hv
  nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hy)]

theorem pressure_from_fold {A e x y : ℝ} (hy : 0 ≤ y) (hx : 2*y ≤ x)
    (hpin : |exp (2*y)-A*exp (2*y)| ≤ e)
    (hcmp : |exp x-A*exp y| ≤ e) :
    x/2 ≤ 2*e := by
  have hu := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show y ≤ 2*y by linarith)) (abs_nonneg (1-A))).trans (endpoint_coefficient hpin)
  have h1 := neg_le_abs (1-A)
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos y).le
  have h3 := exp_increment (x := x) hy (by linarith)
  linarith [(abs_le.mp hcmp).2]

theorem long_pressure {B A e H h : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ h) (hm : h ≤ H)
    (hpin : |exp (B/2*h)-A*exp (B/2*h)| ≤ e)
    (hcmp : |exp (B/2*H)-A*exp (B/4*h)| ≤ e) :
    B*H ≤ 8*e := by
  have he : B/2*h = 2*(B/4*h) := by ring
  rw [he] at hpin
  linarith [pressure_from_fold (by positivity) (by nlinarith) hpin hcmp]

theorem cube_transport {B Q h : ℝ} (hb : 1 ≤ B) (hq : 0 ≤ Q)
    (hh : 400*B*h ≤ Q) :
    Q/(400*B) ≤ Q/(100*(2*B-1)) - h := by
  have hb' : 0 < B := by linarith
  have ht : 0 < 2*B-1 := by linarith
  have hu : Q/(200*B) ≤ Q/(100*(2*B-1)) :=
    div_le_div_of_nonneg_left hq (by positivity) (by linarith)
  have hv : h ≤ Q/(400*B) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [show Q/(200*B) = 2*(Q/(400*B)) by field_simp; ring]

theorem seed_clock {B P Q : ℝ} (hb : 1 ≤ B) (hp : 0 ≤ P) (hq : 0 < Q) :
    P - (160000*B*(1+P/Q)-1/8)*Q/(40000*B) ≤ -Q := by
  have : 0 < B := by linarith
  field_simp
  nlinarith

end UnifiedTheory.Audit.WilsonKleinTubes
