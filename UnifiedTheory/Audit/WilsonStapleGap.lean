/-
Deductions for WILSON_STAPLE_GAP.md. The geometry, per-face integer
witnesses and interval enclosures are separate computations.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonStapleGap

theorem matrix_separation {t z a : ℝ} (ht : t < 0) (ha : a ≤ 1)
    (hm : z+t*a < 0) : t+z < 0 := by
  nlinarith only [hm,mul_nonpos_of_nonpos_of_nonneg ht.le (sub_nonneg.mpr ha)]

theorem zero_separation {t z : ℝ} (ht : t < 0) (hz : z = 0) : t+z < 0 := by
  linarith

theorem three_smaller {x y z t : ℝ} (hx : x ≤ t) (hy : y ≤ t) (hz : z ≤ t) :
    x+y+z ≤ y+z+t ∧ x+y+z ≤ x+z+t ∧ x+y+z ≤ x+y+t := by
  constructor
  · linarith
  constructor <;> linarith

theorem pair_margin :
    2*(1-3*(173/1000:ℝ))/(1-173/1000) > 863/1000 := by norm_num

theorem row_penalty {x y : ℝ} :
    2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem radial_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 24) :
    3/4*(4+x/6)^2 ≤ 3*(4+x/6)+x := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem radial_covariance {r m : ℝ} (hr : 0 < r) (hr2 : r^2 ≤ 24)
    (hl : r/(4+r^2/6) ≤ m) : 1-3*m/r-m^2 ≤ 1/4 := by
  let d := 4+r^2/6
  have hd : 0 < d := by dsimp [d]; positivity
  have h1 : 0 ≤ r/d := by positivity
  have h2 : 3/4*d^2 ≤ 3*d+r^2 := radial_lower (sq_nonneg r) hr2
  have h3 : 1-3*(r/d)/r-(r/d)^2 ≤ 1/4 := by
    field_simp
    nlinarith
  have h4 : (r/d)^2 ≤ m^2 := pow_le_pow_left₀ h1 hl 2
  have h5 : 3*(r/d)/r ≤ 3*m/r :=
    div_le_div_of_nonneg_right (by linarith [show r/d ≤ m from hl]) hr.le
  linarith

theorem variance_five :
    4/125*(4*(452/1000:ℝ)+1/2) < 74/1000 := by norm_num

theorem variance_six :
    5/216*(5*(452/1000:ℝ)+1/2) < 64/1000 := by norm_num

theorem conditional_penalty {q t d v z : ℝ}
    (hm : q-t ≤ 2*z+d) (hz : z ≤ v) : q ≤ t+2*v+d := by linarith

theorem average_square_root {x y z : ℝ} (h : x^2 ≤ y*z) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b : ℝ} (ha : y ≤ a) (hb : z ≤ b) : x^2 ≤ a*b :=
  h.trans (mul_le_mul ha hb hz (hy.trans ha))

theorem round_cost {x y c r : ℝ}
    (hx : x^2 ≤ c*y^2) (hc : c ≤ r^2) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    x ≤ r*y := by
  have h1 : x^2 ≤ (r*y)^2 := by
    rw [mul_pow]
    exact hx.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg y))
  nlinarith only [h1,mul_nonneg hr hy]

/-- Bound of the four-level recursion with a rational envelope for the
three square-root terms and the initial five-link average. -/
theorem three_steps {q u₀ u₁ u₂ u₃ E X S : ℝ}
    (he : 0 ≤ E) (hx : 0 ≤ X) (hs : 0 ≤ S)
    (hu : u₃ ≤ 452/1000*E)
    (h₂ : u₂ ≤ 103/1000*E+44/100*(E/6+5/6*u₃+85/1000*X+S/36))
    (h₁ : u₁ ≤ 103/1000*E+44/100*(E/6+5/6*u₂+93/1000*X+S/30))
    (h₀ : u₀ ≤ 103/1000*E+44/100*(E/6+5/6*u₁+131/1000*X+S/15))
    (hq : q ≤ E/5+4/5*u₀+182/1000*X+S/9) :
    q ≤ 43/100*E+1/4*X+3/20*S := by linarith

theorem four_root_bounds :
    4*(74/1000:ℝ)/9 ≤ (182/1000:ℝ)^2 ∧
    4*(64/1000:ℝ)/15 ≤ (131/1000:ℝ)^2 ∧
    4*(64/1000:ℝ)/30 ≤ (93/1000:ℝ)^2 ∧
    4*(64/1000:ℝ)/36 ≤ (85/1000:ℝ)^2 := by norm_num

theorem full_space_gap {E X S Q A : ℝ} (he : 0 ≤ E) (hs : 0 ≤ S)
    (hx : X^2 ≤ E*S) (hq : Q ≤ 43/100*E+1/4*X+3/20*S)
    (ha : (6*(863/1000)-5)*E-36/100*Q+S ≤ A) :
    21/1000*E ≤ A := by
  have t : 9/100*X ≤ 22/10000*E+946/1000*S := by
    have z : (9/100*X)^2 ≤ (22/10000*E+946/1000*S)^2 := by
      nlinarith only [hx, sq_nonneg (22/10000*E - 946/1000*S), mul_nonneg he hs]
    nlinarith only [z, he, hs, show 0 ≤ 22/10000*E+946/1000*S by linarith]
  linarith

theorem optimized_margin :
    (178/1000:ℝ)-36/100*(43/100) - (9/100)^2/(4*(1-36/100*(3/20))) =
      99611/4730000 ∧ (21/1000:ℝ)<99611/4730000 := by norm_num

end UnifiedTheory.Audit.WilsonStapleGap
