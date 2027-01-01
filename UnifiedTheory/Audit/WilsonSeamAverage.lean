/-
Finite calculations for WILSON_SEAM_AVERAGE.md.
Integration by parts, conditional probabilities and projection theory
are not formalized in this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSeamAverage

def tiltK (r : ℝ) := (4*r^2/25)/(6+3*r/5+2*r^2/75)

theorem tiltK_eq (r : ℝ) (h : 0 ≤ r) :
    tiltK r*(6+3*r/5+2*r^2/75)=4*r^2/25 := by
  unfold tiltK
  exact div_mul_cancel₀ _ (by positivity)

theorem tiltK_price (r : ℝ) (h : 0 ≤ r) :
    tiltK r*(6+3*r/5+tiltK r) ≤ 4*r^2/25 := by
  have hp : 0 ≤ tiltK r := by unfold tiltK; positivity
  have e := tiltK_eq r h
  have b : tiltK r ≤ 2*r^2/75 := by
    linarith [mul_nonneg hp (show 0 ≤ 3*r/5+2*r^2/75 by positivity)]
  linarith [mul_le_mul_of_nonneg_left b hp]

theorem supersolution (r t c k : ℝ) :
    -(1-t^2)*(k+(-c*r+k*t)^2)+(5*t-r*(1-t^2))*(-c*r+k*t)+3+5*c*r*t =
    3+5*k*t^2+(1-t^2)*(c*(1-c)*r^2-k+(2*c-1)*r*k*t-k^2*t^2) := by ring

theorem potential (r t c k : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hl : -1 ≤ t) (hu : t ≤ 1) (hc : c=1/5 ∨ c=2/5)
    (hb : k*(6+3*r/5+k) ≤ 4*r^2/25) :
    3+5*k ≤ 3+5*k*t^2+(1-t^2)*(c*(1-c)*r^2-k+(2*c-1)*r*k*t-k^2*t^2) := by
  have hsq : 0 ≤ 1-t^2 := by nlinarith
  have a := mul_nonneg (sq_nonneg k) hsq
  have b := mul_nonneg (mul_nonneg hr hk) (show 0 ≤ 1-t by linarith)
  have e := mul_nonneg hr hk
  have g : 0 ≤ c*(1-c)*r^2-6*k+(2*c-1)*r*k*t-k^2*t^2 := by
    rcases hc with h | h <;> rw [h] <;> linarith [sq_nonneg r]
  linarith [mul_nonneg hsq g]

theorem quartic (x : ℝ) : 0 ≤ 11*x^4-90*x^3+1052*x^2-2655*x+2730 := by
  have a : 0 ≤ 11*x^2-90*x+200 := by nlinarith [sq_nonneg (11*x-45)]
  have b : 0 ≤ 852*x^2-2655*x+2730 := by nlinarith [sq_nonneg (1704*x-2655)]
  linarith [mul_nonneg (sq_nonneg x) a]

theorem response_identity (x : ℝ) (h : 0 ≤ x) :
    1-x^2/(61/5+11/10*x^2)-(1-x^2/(24+3*x^2/2))/(1+5*tiltK x/3) =
    4*x^2*(11*x^4-90*x^3+1052*x^2-2655*x+2730)/
        (3*(x^2+16)*(11*x^2+122)*(22*x^2+45*x+450)) := by
  unfold tiltK
  field_simp
  ring

theorem response_bound (x : ℝ) (h : 0 ≤ x) :
    (1-x^2/(24+3*x^2/2))/(1+5*tiltK x/3) ≤ 1-x^2/(61/5+11/10*x^2) := by
  have b := quartic x
  apply sub_nonneg.mp
  rw [response_identity x h]
  exact div_nonneg (mul_nonneg (by positivity) b) (by positivity)

theorem transverse_bound (p q s : ℝ) (hp : 0 ≤ q) (hq : q ≤ p)
    (h : 3*p+q=s) : p ≤ s/3 ∧ q ≤ s/4 := by constructor <;> linarith

theorem shifted_square (y m : ℝ) :
    (y-m)^2 = y^2-m^2-2*m*(y-m) := by ring

theorem pair_count (s t d : ℝ) (hd : 0 < d) (h : s^2 ≤ d*t) :
    s^2-t ≤ (1-1/d)*s^2 := by field_simp; linarith

theorem monotone_budget (x y a b u : ℝ) (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : 0 < a) (hb : 1 ≤ b) (hu : 0 ≤ u) :
    x*(1-x*u/(a+b*x*u)) ≤ y*(1-y*u/(a+b*y*u)) := by
  have h₁ : 0 ≤ y := hx.trans hy
  have h₂ : 0 ≤ b-1 := by linarith
  have h₃ : 0 ≤ b := by linarith
  field_simp
  have p := mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ a^2+(b-1)*u*(a*(x+y)+b*x*y*u) by positivity)
  linarith

theorem quadratic (x u v b : ℝ) (hu : 0 < u) (h : b^2 < u*v) :
    0 < u*x^2-2*b*x+v := by
  apply pos_of_mul_pos_left _ hu.le
  nlinarith [sq_nonneg (u*x-b)]

theorem shifted_coeff (s t a k b m r : ℝ) (hs : 0 < s) (ht : s ≤ t)
    (ha : 0 < a) (h : 0 < (k-r)*s-a-b*m^2) (hb : 0 ≤ b) :
    2*k-a/s-4*b/3 ≤ 2*k-a/t-4*b/3 ∧
    (k-r)*s-a-b*m^2 ≤ (k-r)*t-a-b*m^2 := by
  have hx : 0 < (k-r)*s := by linarith [mul_nonneg hb (sq_nonneg m)]
  have hy : 0 ≤ k-r := (pos_of_mul_pos_left hx hs.le).le
  constructor
  · linarith [div_le_div_of_nonneg_left ha.le hs ht]
  · linarith [mul_le_mul_of_nonneg_left ht hy]

theorem moment_expansion (s x a b k m r : ℝ) (hs : 0 < s) :
    (k*(s+x^2)^2-a*(s+x^2)-b*(s*(4*x^2/3+2*m*x+m^2)+r*s^2))/s =
    k/s*x^4+(2*k-a/s-4*b/3)*x^2-2*b*m*x+((k-b*r)*s-a-b*m^2) := by
  field_simp
  ring

theorem second_comparison (q r k w a b c : ℝ)
    (hw : w ≤ q) (hc : 0 < c) (hb : 0 ≤ b)
    (hk : k=1/c-b) (h : 0 ≤ k*r^2-a*r-b*(q-r^2)) :
    c*(a*r+b*w) ≤ r^2 := by
  rw [hk] at h
  field_simp at h
  linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hc.le hb)]

theorem projection_price (q b x y : ℝ) (h : 0 < q)
    (hw : b=q^2) (h₁ : x ≤ b*y) : x/q ≤ q*y := by
  rw [div_le_iff₀ h]
  rw [hw] at h₁
  linarith

theorem degree_scaling (l m d u x : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (ha : x ≤ u) (hb : x ≤ d) :
    x*(l+m*u) ≤ u*(l+m*d) := by
  have hu := hx.trans ha
  linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hm),mul_le_mul_of_nonneg_left ha hl]

theorem sum_projection (x y c : ℝ) (hc : 0 ≤ c) :
    x^2+y^2+2*c*x*y ≤ (1+c)*(x^2+y^2) := by
  linarith [mul_nonneg hc (sq_nonneg (x-y))]

theorem ceiling (x a g h k : ℝ) (ha : 0 < a)
    (hk : 0 < k) (hk' : k^2=12) (hh : h ≤ 1)
    (h₁ : g^2*x^2 ≤ 12*(1-h)^2*a^2) :
    g*x/(k*a) ≤ 1-h := by
  rw [div_le_iff₀ (mul_pos hk ha)]
  have hp := mul_nonneg (sub_nonneg.mpr hh) (mul_pos hk ha).le
  have hs : (g*x)^2 ≤ ((1-h)*(k*a))^2 := by
    simp only [mul_pow,hk']
    linarith
  nlinarith

end UnifiedTheory.Audit.WilsonSeamAverage
