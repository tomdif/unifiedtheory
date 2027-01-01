/-
Finite inequalities for WILSON_MOMENTUM_RETURN.md.
The logarithmic integration, marked spectrum and limiting hypotheses are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMomentumReturn

theorem radial_harmonic {x y s t j : ℝ} (hxy : 0 ≤ x*y) (hj : 1 ≤ j)
    (h : t^2 ≤ j^2*s^2) :
    (x-y)^2+x*y*t^2 ≤ j^2*((x-y)^2+x*y*s^2) := by
  have h1 : 1 ≤ j^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h hxy,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (x-y))]

theorem power_budget {e j u : ℝ} (he : 0 ≤ e)
    (hj : 0 ≤ j) (hu : j ≤ u) : j^2*e ≤ u^2*e :=
  mul_le_mul_of_nonneg_right (by nlinarith) he

theorem logarithmic_slope {L x y p s v : ℝ} (hh : s*v ≤ p*L/4)
    (h : (L-1)*(y+x) ≤ L*(s*v+x)) (hl : 1 < L) :
    (L-1)*y ≤ x+p*L^2/4 := by
  linarith only [h,mul_le_mul_of_nonneg_left hh (show 0 ≤ L by linarith)]

theorem log_budget {x y p L : ℝ} (hy : y+p*L^2/4 ≤ 3*(x+p*L^2/4)) :
    y ≤ 3*x+p*L^2/2 := by linarith

theorem final_comparison {E g p L x : ℝ} (hl : 1 ≤ L) (hg : 0 ≤ g)
    (hh : g ≤ p/2) (hb : L*E ≤ (2*L-1)*(L*g+x)) (hx : 0 ≤ x) :
    E ≤ L*p+2*x := by
  have hl' : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ hl'
  have h0 : 0 ≤ L*g+x := by positivity
  linarith only [h0,hb,mul_le_mul_of_nonneg_left hh (sq_nonneg L)]

theorem return_budget {E p L x y : ℝ} (hp : 0 ≤ p) (hl : 1 ≤ L)
    (he : E ≤ L*p+2*y) (hy : y ≤ 3*x+p*L^2/2) :
    E ≤ 6*x+2*p*L^2 := by
  have hh : L ≤ L^2 := by nlinarith
  linarith only [he,hy,mul_le_mul_of_nonneg_left hh hp]

theorem concentric_step {r a b g E F : ℝ} (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ E)
    (hf : F ≤ (2*r-1)*(a+E-b)) (hg : a ≤ g) :
    F ≤ 2*r*(E+g) := by
  linarith only [hf,ha,he,mul_nonneg (show 0 ≤ 2*r-1 by linarith) hb,
    mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*r by linarith)]

theorem three_steps {r K u v w z : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ K)
    (hu : v ≤ 2*r*(u+K*r^2)) (hv : w ≤ 2*r*(v+K*r^2))
    (hw : z ≤ 2*r*(w+K*r^2)) :
    z ≤ 8*r^3*u+14*K*r^5 := by
  have hr0 : 0 ≤ r := by linarith
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*r^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*r by positivity)
  have h3 := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ K*r^3*(6*r+2) by positivity)
  linarith only [h1,h2,h3,hw]

theorem return_reference {B p j d L r K x : ℝ}
    (hh : r^3*x ≤ r^2*(6*B*j^2*d+2*p*L^2)) :
    8*r^3*x+14*K*r^5 ≤ 48*r^2*B*j^2*d+16*r^2*p*L^2+14*K*r^5 := by
  linarith only [hh]

theorem growth_exponents (q : ℝ) :
    (q^2)^2*q^4*q^2 = q^10 ∧ (q^2)^5 = q^10 := by constructor <;> ring

theorem index_growth (q : ℝ) : q/2+2*(q/8)-q = -q/4 := by ring

theorem harmonic_ratio {p j : ℕ} (hp : 1 ≤ p) : j ≤ j*p := by
  simpa using Nat.mul_le_mul_left j hp

theorem reciprocal_slack {Q u k : ℝ} (hq : 0 < Q) (hk : 0 < k)
    (hu : k*Q/9 ≤ u) : k*Q/10 < u := by
  linarith only [hu,mul_pos hk hq]

theorem moment_test {E M c p r : ℝ} (hc : 0 < c) (he : E ≤ M)
    (ht : c*p ≤ E+r) : p ≤ (M+r)/c := by
  rw [le_div_iff₀ hc]
  linarith

end UnifiedTheory.Audit.WilsonMomentumReturn
