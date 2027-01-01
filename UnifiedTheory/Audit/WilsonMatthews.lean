/-
Scalar estimates in WILSON_MATTHEWS_AUDIT.md.
The spin network decompositions and the operator domains are analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMatthews

/-- The tail completion of the square for real inputs.
    Apply this separately to real and imaginary parts. -/
theorem tail_step {p q x y : ℝ} (hp : 0 ≤ p) :
    (6*q-9-3*p)*x^2 - 3*p*y^2 ≤ (q*x - p*y)^2 := by
  nlinarith only [sq_nonneg (q*x - p*y - 3*x), mul_nonneg hp (sq_nonneg (x-y))]

theorem odd_increment {p q r : ℝ} (h₁ : p + 2 ≤ q) (h₂ : q + 2 ≤ r) :
    9 ≤ (6*r-9-3*p) - 3*q := by linarith

/-- For off-diagonal entries in a Schur test with positive weights. -/
theorem row_squares {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ b/a*x^2 + a/b*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x - a*y)]

theorem cost_monotone {t q m a : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2*m)^2*t/(a+q) ≤ (2*m)^2*t/(a+q*t) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

theorem uniform_reserve {a q t m : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : q*(a+q)^2 ≤ (2*m)^2*a) :
    q - (2*m)^2/(a+q) ≤ q*t - (2*m)^2*t/(a+q*t) := by
  have hc : q*(a+q)*(a+q*t) ≤ (2*m)^2*a := by
    have h := mul_le_mul_of_nonneg_left (show a+q*t ≤ a+q by nlinarith)
      (show 0 ≤ q*(a+q) by positivity)
    nlinarith only [hd,h]
  have h := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc)
  field_simp
  nlinarith only [h]

theorem endpoint_derivatives :
    (0.57 : ℝ)*(5.7998+0.57)^2 < (2*1.865)^2*5.7998 ∧
    (0.52 : ℝ)*(5.7998+0.52)^2 < (2*1.44)^2*5.7998 := by norm_num

theorem large_reserves :
    let D : ℝ := (2*1.865)^2 / (5.7998+0.57)
    0.57 < D ∧ 1.285 < 5.7998/2+0.57-D ∧ 4.185 < 5.7998+0.57-D := by
  norm_num

theorem small_reserves :
    let D : ℝ := (2*1.44)^2 / (5.7998+0.52)
    0.52 < D ∧ 2.1 < 5.7998/2+0.52-D ∧ 5 < 5.7998+0.52-D := by
  norm_num

/-- Remove the high odd block by completing a square. -/
theorem odd_block {s m a x y : ℝ} (ha : 0 < a) :
    0 ≤ a*x^2 - 2*s*(2*m)*x*y + (2*m)^2*s^2/a*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (a*x - s*(2*m)*y)]

theorem even_block {s b x r : ℝ} (hb : 0 < b) :
    0 ≤ b*x^2 - 2*s*x*r + s^2*(r^2/b) := by
  field_simp
  nlinarith only [sq_nonneg (b*x - s*r)]

theorem two_blocks {s x q b c y z r u : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hr : r^2/b + u^2/c ≤ q*x^2) :
    0 ≤ q*s^2*x^2 + b*y^2 + c*z^2 - 2*s*(y*r + z*u) := by
  have h := mul_le_mul_of_nonneg_left hr (sq_nonneg s)
  linarith only [h, even_block (s := s) (x := y) (r := r) hb,
    even_block (s := s) (x := z) (r := u) hc]

theorem two_weights {b c u r : ℝ} :
    (r^2+u^2)/c + (1/b-1/c)*r^2 = r^2/b + u^2/c := by
  simp only [div_eq_mul_inv]
  ring

/-- The two-dimensional ground state trial inequality. -/
theorem ground_trial {S a u t : ℝ} (ht : t ≤ 1)
    (hs : u*(a+u) < S) :
    u*(a+u*t) < S := by
  nlinarith only [hs, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ht)]

theorem trial_floors :
    (0.209 : ℝ)*(5.8+0.209) < 1.25969 ∧
    (0.178 : ℝ)*(5.8+0.178) < 1.07020 := by norm_num

theorem long_ladder {a t e₀ e₁ : ℝ} (ha : 5.7998 < a) (ht : t ≤ 1)
    (he : e₀ ≤ -0.209*t) (he' : a - 0.57*t ≤ e₁) :
    5.4388 < e₁ - e₀ := by linarith

theorem short_ladder {a t e₀ e₁ : ℝ} (ha : 5.7998 < a) (ht : t ≤ 1)
    (he : e₀ ≤ -0.178*t) (he' : a - 0.52*t ≤ e₁) :
    5.4578 < e₁ - e₀ := by linarith

/-- Use the nearest three legs and one more shell. The charge c has
    square equal to twice the selected derivative squared. -/
theorem charge_shell {z x y c w : ℝ} (hc : 0 ≤ c) (hz : c/2 ≤ z)
    (hs : c ≤ z+x+y) (hw : (z^2+x^2+y^2)/2 ≤ w) :
    (9/16)*c^2 ≤ z^2+x^2+y^2+w := by
  have h : 0 ≤ c*(2*z+x+y-3*c/2) :=
    mul_nonneg hc (by linarith)
  nlinarith only [h, hw, sq_nonneg (z-c/2), sq_nonneg (x-c/4), sq_nonneg (y-c/4)]

theorem maximum_gradient {m lam : ℝ} (hl : 0 ≤ lam)
    (hh : (9/8)*m^2 ≤ lam*m) : m ≤ 8*lam/9 := by
  by_contra! h
  nlinarith only [hh, mul_pos (show 0 < m by linarith) (sub_pos.mpr h)]

end UnifiedTheory.Audit.WilsonMatthews
