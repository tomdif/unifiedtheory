/-
  Finite algebra in WILSON_VARIATIONAL_SIGN_TEST.md.
  The transfer, decoding and continuum steps are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonVariationalSignTest
open Real

theorem sign_normalization {x y : ℝ} (h : 0 < x+y) :
    x/(x+y)+y/(x+y)=1 := by
  rw [← add_div, div_self (ne_of_gt h)]

theorem sign_payoff {x y : ℝ} (h : 0 < x+y) :
    x/(x+y)*((x+y)/2) = x/2 := by
  field_simp

theorem cost_lower {a t : ℝ} (ha : 0 < a) (h : t/2 ≤ 1-a) :
    t ≤ -2*log a := by
  linarith only [h,log_le_sub_one_of_pos ha]

theorem cost_upper {a t r : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    (hs : r ≤ 1/4)
    (h : 2*(1-r)*(1-a) ≤ t) (ht : t ≤ r) :
    -2*log a ≤ t/(1-3*r/2) := by
  have h1 : 1-3*r/2 ≤ (1-r)*a := by linarith
  have h2 : -log a*a ≤ 1-a := by
    have hl := log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [log_inv] at hl
    have hm := mul_le_mul_of_nonneg_right hl ha.le
    rw [sub_mul, inv_mul_cancel₀ ha.ne'] at hm
    linarith
  rw [le_div_iff₀ (by linarith : 0 < 1-3*r/2)]
  have hn : 0 ≤ -log a := by linarith only [Real.log_nonpos ha.le hb]
  have h3 := mul_le_mul_of_nonneg_left h1 hn
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-r by linarith)
  linarith only [h3,h4,h]

theorem payoff_linear {x : ℝ} : 1-exp (-x/2) ≤ x/2 := by
  linarith only [Real.add_one_le_exp (-x/2)]

theorem tail_target {loss p : ℝ} (h : loss ≤ p+(1-p)/130) (hp : p ≤ 1/30) :
    loss < 0.04082 := by linarith

theorem calibrated_threshold :
    (1-0.04082:ℝ)^2*(1+0.08698)>1 := by norm_num

theorem thermal_threshold {z y : ℝ} (hz : 0 < z) (hy : 1-0.04082 ≤ y)
    (h : y^2*z ≤ 1) : z-1 < 0.08698 := by
  have hk := calibrated_threshold
  have hn : (1-0.04082:ℝ)^2 ≤ y^2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hn hz.le
  linarith only [h,ht,hk]

theorem clocks {N h : ℝ} (hh : h ≤ N/32) :
    N/8 ≤ N/2-4*h-N/4 := by linarith

theorem strip_cost (Y S H G F A : ℝ) :
    (Y-S+F-H)+(S+G+F-2*A)=Y+(G-H)+2*(F-A) := by ring

theorem slope_bounds {g m d e y a b N L h : ℝ}
    (hg : g-m ≤ 4*h*d) (he : a-b ≤ N/2*e) (hh : 0 ≤ h)
    (hn : 0 ≤ N) (hd : d ≤ 8*y/N) (hf : e ≤ 2*y/L) :
    g-m+2*(a-b) ≤ (32*h/N+2*N/L)*y := by
  have hc := mul_le_mul_of_nonneg_left hd hh
  have hb := mul_le_mul_of_nonneg_left hf hn
  simp only [div_eq_mul_inv] at *
  linarith only [hg,he,hc,hb]

theorem root_cauchy {u a b z : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hp : 0 ≤ b) (h : u^2*z ≤ a*b) : u^2*z ≤ 1 := by
  linarith only [h,hb,mul_le_mul_of_nonneg_right ha hp]

theorem kl_identity (A B C : ℝ) :
    (A-B)+(A-C) = 2*(A-(B+C)/2) := by ring

theorem exponential_squeeze {x k : ℝ} (hk : 1 ≤ k) :
    exp (-x)-exp (-(k*x)) ≤ k-1 := by
  have hu := Real.add_one_le_exp (-(k-1)*x)
  have hv := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-x)).le
  rw [← exp_add, show -x+ -(k-1)*x= -(k*x) by ring] at hv
  have hx1 : x*exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith only [Real.add_one_le_exp x]
  have hw := mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hk)
  linarith only [hv,hw]

theorem orbit_likelihood {x y d e : ℝ} (hx : (x-1)^2 ≤ 4*d^4)
    (hy : (y-1)^2 ≤ 4*e^4) : (x-y)^2 ≤ 8*(d^4+e^4) := by
  linarith only [hx,hy,sq_nonneg (x+y-2)]

theorem erase_prefix {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hz : y ≤ 1) :
    0 ≤ (1-x*y)-(1-y) ∧ (1-x*y)-(1-y) ≤ 1-x := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hx) hy]
  · linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)]

theorem remaining_information {first last Y e c : ℝ}
    (h : Y-c ≤ first) (k : last ≤ Y+e) :
    last-first ≤ e+c := by linarith

theorem fixed_strength {t : ℝ} (h : t ≤ 1/104) :
    t/(1-3*((1:ℝ)/2)^2/2) ≤ 1/65 := by
  apply (div_le_iff₀ (by norm_num)).mpr
  linarith

theorem quarter_cost {x : ℝ} (h : x ≤ 1/16) :
    x/(1-((1:ℝ)/2)^2) ≤ 1/12 := by
  apply (div_le_iff₀ (by norm_num)).mpr
  linarith

end UnifiedTheory.Audit.WilsonVariationalSignTest
