import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite implications in the dilation comparison. -/

namespace UnifiedTheory.Audit.WilsonDilationInterval

theorem padded_gaussian (b s t y : ℝ) :
    t^2*(b*(2+2*y) + 2*(s-b))/2 - s = b*t^2*y+s*(t^2-1) := by ring

theorem three_or_four (a t r C : ℝ) (hat : a ≤ t) (hr : 0 ≤ r) :
    a*r + C ≤ t*r + C := by
  linarith [mul_le_mul_of_nonneg_right hat hr]

theorem pressure_increment (a p x : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hx : x ≤ 1) : a*x*p ≤ a*p := by
  nlinarith only [mul_nonneg (mul_nonneg ha hp) (sub_nonneg.mpr hx)]

theorem reassemble (n₁ n₂ n₃ n₄ s q₁ q₂ q₃ q₄ qT : ℝ)
    (h : n₁+2*n₂+3*n₃+4*n₄ = 4*s) :
    qT*s+2*(n₁*q₁+n₂*q₂+n₃*q₃+n₄*q₄) =
    s*(qT+8*q₁)+2*n₂*(q₂-2*q₁)+2*n₃*(q₃-3*q₁)+2*n₄*(q₄-4*q₁) := by
  linarith [congrArg (fun z => z*q₁) h]

theorem charge_trace (n r : ℝ) (hn : 0 ≤ n) (hr : 4*r ≤ n) :
    84*n/100 ≤ 9*n/10-r*(2/10+53/10000) := by linarith

theorem charge_mark (p q : ℝ) (h : q ≤ 4-p) :
    3 ≤ 4*9/10-2*(53/10000)-p/4*(56/100)-q/2*(28/100) := by linarith

theorem charge_schur (k m : ℝ) (hk : 6 ≤ k) (hm : m ≤ 4*k+8) :
    84*k/100 ≤ 9*k/10 - m*(53/10000) := by linarith

theorem high_h (j B A X : ℝ) (hj : 2 ≤ j) (ha : 0 ≤ A)
    (hB : (j-1)*B ≤ (289/1000)*A)
    (hx : -(28/100)*A-(j+1)*B ≤ X) :
    0 ≤ 3*(A-B)+X := by
  have h0 : B ≤ (289/1000)*A := by
    by_cases hp : B ≥ 0
    · nlinarith [mul_nonneg (show 0 ≤ j-2 by linarith) hp]
    · linarith
  linarith

theorem low_h (a b e y : ℝ) (ha : 86/100 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hm : e ≤ 4/10) (hy : -(204/100) ≤ y) :
    0 ≤ (3-28/100)*a+2*e*(3*b+y) := by
  nlinarith [mul_le_mul_of_nonneg_left hy he, mul_nonneg he hb]

theorem ratio_payment (v w p q : ℝ) (hv : 0 ≤ v) (hv' : v ≤ w)
    (hp : 0 ≤ p) (hq : p ≤ q) : v*p ≤ w*q :=
  mul_le_mul hv' hq hp (le_trans hv hv')

theorem history_coefficient (x t a b c : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1+a*(x*t)^2+b*(x*t)^4+c*(x*t)^6 ≤ 1+a*t^2+b*t^4+c*t^6 := by
  have hxt : x*t ≤ t := mul_le_of_le_one_left ht hx'
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hx ht) hxt 2) ha
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hx ht) hxt 4) hb
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hx ht) hxt 6) hc
  linarith

theorem history_payment (x p q r s : ℝ) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hs : 1 ≤ s)
    (hd : s-q ≤ (5/8)*(1-x)) (h : x ≤ 1) (hu : p ≤ r) :
    x*p*s ≤ r*q := by
  have h1 : x*s ≤ q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 := mul_le_mul_of_nonneg_left hu (mul_nonneg hx (show 0 ≤ s by linarith))
  linarith

theorem maximum_slope :
    let a : ℝ := 21/10
    2*a/8 + 4*a^2/192 + 6*a^3/9216 < 5/8 := by norm_num

theorem ratio_order (a b v w : ℝ)
    (ho : v*b ≤ w*a) :
    v*(4*b-3*w) ≤ w*(4*a-3*v) := by linarith

theorem common_margins :
    4*(9/10:ℝ)-53/10000-3 > 0 ∧
    6*(9/10:ℝ)-112/100-4*(53/10000) > 42/10 ∧
    6*(9/10:ℝ)-32*(53/10000) > 6*(84/100) := by norm_num

end UnifiedTheory.Audit.WilsonDilationInterval
