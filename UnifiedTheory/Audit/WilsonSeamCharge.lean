/-
Identities for WILSON_SEAM_CHARGE.md. The Poisson integrals, Markov
semigroup and geometric transfer arguments are analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSeamCharge

theorem orthogonal_power (t d c : ℝ) :
    t*d^2 + t*d^2 + t^2/2*c^2 + t^2/2*c^2 + t^2*(-2*d)^2 +
    t^3/2*(2*d-c)^2 + t^3/2*(2*d-c)^2 + t^4/4*(-2*(2*d-c))^2 =
    2*t*d^2 + 4*t^2*d^2 + t^2*(c^2+(t+t^2)*(2*d-c)^2) := by
  ring

theorem difference_recursion (d c a b e : ℝ)
    (ha : a+d+d=0) (hb : b+c+a=0) (he : e+b+b=0) :
    a = -2*d ∧ b=2*d-c ∧ e= -2*(2*d-c) := by
  constructor
  · linarith
  constructor <;> linarith

theorem optimal_coefficient (t d c : ℝ) (ht : 0 < t) :
    4*d^2*(1-1/(1+t+t^2)) ≤ c^2+(t+t^2)*(2*d-c)^2 := by
  field_simp
  linarith only [sq_nonneg ((1+t+t^2)*c-2*d*(t+t^2))]

theorem fisher_inverse (t : ℝ) (ht : 0 < t) :
    2 < 2+1/(2*t)-1/(1+t+t^2) := by
  have h : 1/(1+t+t^2)<1/(2*t) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_nonneg (2*t-1)]
  linarith

theorem variance_lower {t d c v : ℝ} (ht : 0 < t)
    (hv : 2*t*d^2 + 4*t^2*d^2 + t^2*(c^2+(t+t^2)*(2*d-c)^2) ≤ v) :
    (2+1/(2*t)-1/(1+t+t^2))*(2*t*d)^2 ≤ v := by
  have k := mul_le_mul_of_nonneg_left (optimal_coefficient t d c ht) (sq_nonneg t)
  have h : (2+1/(2*t)-1/(1+t+t^2))*(2*t*d)^2 =
      2*t*d^2+4*t^2*d^2 + t^2*(4*d^2*(1-1/(1+t+t^2))) := by
    field_simp
    ring
  rw [h]
  linarith only [hv,k]

theorem fisher_upper {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : (2+1/(2*t)-1/(1+t+t^2))*u^2 ≤ u) :
    u ≤ 1/(2+1/(2*t)-1/(1+t+t^2)) ∧
    1/(2+1/(2*t)-1/(1+t+t^2)) < 1/2 := by
  have hp := fisher_inverse t ht
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < 2+1/(2*t)-1/(1+t+t^2))).mpr
    apply le_of_mul_le_mul_right _ hu
    linarith only [h]
  · exact one_div_lt_one_div_of_lt (by norm_num) hp

theorem fisher_lower {m u : ℝ} (hm : 0 < m)
    (h : m^2 ≤ u*(2*m^2+m)) : 1/(2+1/m) ≤ u := by
  field_simp
  nlinarith only [h,hm]

theorem score_projection {p a b : ℝ} (hp : 0 < p) (h : b=p*a) :
    b^2/p = p*a^2 := by
  rw [h]
  field_simp

theorem two_state {k p y : ℝ} (hp : p=1/(1+y)) (hy : 0 < y) :
    1-p+p*y^2=y ∧ k*p*y^2/y=k*(1-p) := by
  rw [hp]
  constructor <;> field_simp <;> ring

theorem conditional_drift (q r u : ℝ) :
    (q-r)^2+2*(q-r)*(r-u)+(r-u)^2=(q-u)^2 := by ring

theorem heat_step {b h y a z : ℝ} (hb : 0 ≤ b)
    (h₁ : a ≤ b*(h+y)) (h₂ : y ≤ z) : a ≤ b*h+b*z := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb]

theorem heat_bound {m e a r : ℝ} (ha : a < r)
    (h : r*m ≤ e+a*m) : m ≤ e/(r-a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha)]
  linarith

theorem charge_discard {x y z : ℝ}
    (h : x^2 ≤ y^2+z^2/4) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ≤ y+z/2 := by
  by_contra! q
  nlinarith [mul_nonneg hy hz]

theorem norm_square {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) :
    p^2 ≤ q^2 := pow_le_pow_left₀ hp hq 2

theorem purity_from_angle {cosA trace expH : ℝ}
    (h1 : 0 < expH) (h3 : expH ≤ cosA)
    (h4 : 0 < trace) (h5 : cosA^2 * trace ≤ 1) :
    trace ≤ 1/expH^2 := by
  rw [le_div_iff₀ (by positivity : 0 < expH^2)]
  linarith only [h5,mul_le_mul_of_nonneg_right (norm_square h1.le h3) h4.le]

end UnifiedTheory.Audit.WilsonSeamCharge
