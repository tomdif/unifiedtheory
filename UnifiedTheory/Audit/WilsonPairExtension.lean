import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar steps from WILSON_PAIR_EXTENSION.md.
The elliptic maximum principle and the representation integrals are analytic inputs. -/
namespace UnifiedTheory.Audit.WilsonPairExtension

theorem drift_bound (u v h : ℝ) (hu : u ≤ 1) (hv : -h ≤ v)
    (hh : h ≤ 116/100) : (4-2*h)*2*u - 8 - 4*v ≤ 0 := by
  nlinarith [mul_nonneg (show 0 ≤ 4-2*h by linarith) (sub_nonneg.mpr hu)]

theorem signed_term (x d v V : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hd : 0 ≤ d) (hv : v ≤ V) (hV : 0 ≤ V) : d*x^3*v ≤ d*V := by
  have h3 : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx hx1 3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (show x^3*v ≤ V from (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ x^3)).trans
      (mul_le_of_le_one_left hV h3)) hd

theorem correction_budget (x L E K : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hl : 0 ≤ L) (he : 0 ≤ E) (hk : K ≤ L+2*E) :
    x^2*L + x^4*E + K*x^2*(1-x^2) ≤ L+E := by
  have h : 0 ≤ 1-x^2 := by nlinarith
  have hm : 0 ≤ (1-x^2)*((1-x^2)*(L+E) + x^2*(L+2*E-K)) :=
    mul_nonneg h (add_nonneg (mul_nonneg h (by linarith))
      (mul_nonneg (sq_nonneg _) (by linarith)))
  linarith

theorem split_budget (x L E K : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : 0 ≤ E) (hK : 0 ≤ K) (hk : 2*K ≤ L+E) :
    x*L + x^2*E + K*x*(1-x^2) ≤ L+E := by
  have hx2 : 0 ≤ 2-x-x^2 := by nlinarith
  have h : 0 ≤ (1-x)*((L+E-2*K)+x*E+K*(2-x-x^2)) :=
    mul_nonneg (by linarith) (add_nonneg
      (add_nonneg (by linarith) (mul_nonneg hx he)) (mul_nonneg hK hx2))
  linarith

theorem scaled_fields (x a n : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) :
    x^2*a + x*n ≤ x*(a+n) := by
  nlinarith [mul_nonneg ha (show 0 ≤ x - x^2 by nlinarith)]

theorem ordinary_caps (n r e : ℝ) (hn : 3 ≤ n) (hr : 0 ≤ r) (he : 0 ≤ e) :
    2*(n+n*(n-1)*r) ≤ n^2 + 2*n^2*(n-1)*r + e := by
  nlinarith [mul_nonneg (show 0 ≤ n*r by exact mul_nonneg (by linarith) hr)
    (sq_nonneg (n-1))]

theorem corner_caps (s t d e f l : ℝ) (hs : 0 ≤ s) (ht : 16 ≤ t) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hl : 4 ≤ l) :
    8*(s+l+2*d) ≤ t + 2*l*s + l^2 + 4*(e+l*d)+4*f := by
  nlinarith [sq_nonneg (l-4), mul_nonneg (show 0 ≤ l-4 by linarith) hs,
    mul_nonneg (show 0 ≤ l-4 by linarith) hd]

theorem moment_amgm (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem outer_polynomial (a l c d s t v : ℝ) (hc : 0 < c)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (hv : -(s*t) ≤ v)
    (hdisc : (d-2*l)^2 ≤ 4*a*c) :
    0 ≤ a+l*(s^2+t^2)+c*s^2*t^2+d*v := by
  have hp : 0 ≤ 4*c*(a + c*s^2*t^2 - (d-2*l)*s*t) := by
    nlinarith only [sq_nonneg (2*c*s*t-(d-2*l)), hdisc]
  have h : 0 ≤ a + c*s^2*t^2 - (d-2*l)*s*t :=
    nonneg_of_mul_nonneg_right hp (by positivity)
  nlinarith only [h, (mul_nonneg hl (sq_nonneg (s-t))),
    mul_le_mul_of_nonneg_left hv hd]

theorem middle_spread (j a e : ℝ) (hj : 2 ≤ j) (ha : 9*j/10 ≤ a)
    (he : -261/1000 ≤ e) : 0 ≤ a^2 - j + e := by
  nlinarith

theorem small_spread (z a m : ℝ) (ha : 239*z/1000 ≤ a)
    (hm : m ≤ z/6) (hb : z ≤ (102/100)^2) :
    -(28/100) ≤ 3*(a-m) - 2*a := by linarith

theorem ratio_spread (a b c : ℝ)
    (ha : 239/1000 ≤ a) (hb : b ≤ 1/6) (hc : 123/1000 ≤ c) :
    0 < a - 2*b + c := by linarith

theorem rung_extension (p A B C d u v : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ C) (hu : p*v ≤ u) (h0 : A ≤ d) (h1 : A+B-v*C ≤ d) :
    A+p*B-u*C ≤ d := by
  nlinarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp1),
    mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_right hu hc]

theorem vacuum_slope (m h t k : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 648)
    (hh : 0 ≤ h) (hh' : h ≤ 86/100000) (ht : t ≤ 6) (hk : 0 ≤ k) :
    m*(t*h*(1+h)-k) ≤ 7/2 := by
  have s : h*(1+h) ≤ (86/100000:ℝ)*(1+86/100000) := by nlinarith
  have q : t*h*(1+h)-k ≤ 6*(86/100000)*(1+86/100000) := by
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ h*(1+h) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left q hm]

theorem electric_slack :
    (9/10:ℝ)*4 > 56/100 + 2*(53/10000) ∧
    (9/10:ℝ)*6 > 112/100 + 2*(53/10000) ∧
    (9/10:ℝ)*8 > 112/100 + 3*(53/10000) := by norm_num

end UnifiedTheory.Audit.WilsonPairExtension
