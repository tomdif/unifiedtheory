/-
Algebra from WILSON_SYM19_LOOP and WILSON_SYM19_ZONE.
The stencil and interval enclosures are separate inputs.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSym19Loop

section Residual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ

theorem harmonic_square (D : E →ₗ[ℝ] E)
    (hs : ∀ x y, ip (D x) y = ip x (D y)) (x y : E) :
    ip (D x) x = 2 * ip (D x) y - ip (D y) y + ip (D (x-y)) (x-y) := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs y x,
    real_inner_comm y (D x)]
  ring

theorem sylvester_residual (D : E →ₗ[ℝ] E)
    (hs : ∀ x y, ip (D x) y = ip x (D y)) (x y q r : E)
    (hx : D x = q) (hr : q - D y = r) :
    ip q x = ip (q+r) y + ip r (x-y) := by
  rw [← hr, ← hx, ← map_sub, inner_add_left]
  rw [harmonic_square D hs x y]
  simp only [map_sub,inner_sub_left]
  ring

theorem energy_bound (x r : E) (b : ℝ) (hb : 0 < b)
    (h : b * ‖x‖ ^ 2 ≤ ip r x) :
    0 ≤ ip r x ∧ ip r x ≤ ‖r‖ ^ 2 / b := by
  have u := real_inner_le_norm r x
  refine ⟨le_trans (by positivity) h, ?_⟩
  rw [le_div_iff₀ hb]
  linarith only [sq_nonneg (‖r‖-b*‖x‖), mul_le_mul_of_nonneg_left h hb.le,
    mul_le_mul_of_nonneg_left u hb.le]

theorem inverse_cost (x r : E) (k : ℝ) (hk : 0 < k)
    (h : 2/k^3 * ‖x‖^2 ≤ ip r x) :
    0 ≤ ip r x ∧ ip r x ≤ k^3 * ‖r‖^2 / 2 := by
  have w := energy_bound x r (2/k^3) (by positivity) h
  refine ⟨w.1,w.2.trans_eq ?_⟩
  field_simp

end Residual

theorem ward_cancellation (p q r t : ℝ) :
    2 * (p - 2*q/3) - (2*r - 4*q/3) + t = 2*p - 2*r + t := by ring

theorem skew_shift (x y z : ℝ) :
    (x+y)*z-z*(x-y) = 2*y*z := by ring

theorem chebyshev_bracket (z c d h p : ℝ) (hz : 0 < z)
    (hh : 0 ≤ h) (hc : h < c)
    (hd : -h ≤ d ∧ d ≤ h) (hp : p*z = c-d) :
    p/(c+h) ≤ 1/z ∧ 1/z ≤ p/(c-h) := by
  have hi : 0 < c+h := by linarith
  have lo : 0 < c-h := by linarith
  rw [div_le_div_iff₀ hi hz,div_le_div_iff₀ hz lo]
  constructor <;> linarith [hd.1,hd.2]

theorem tree_defect (a b l h : ℝ) (hl : 0 < l)
    (h₁ : 4*a-l^2*b ≥ l*h/10000) (h₂ : a ≤ 25*h) :
    l^2*b ≤ (4-l/250000)*a := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hl.le]

theorem alias_constant :
    (2:ℝ)/19 - 7/68 + 3*(1-14/17)^2/8 + 3*(1-16/17)^2/16 +
       (1-6/17)^2/24 = 8459/263568 := by norm_num

theorem angular_max (q : ℝ) (h : q ≤ 1/2) :
    -4*(8459:ℝ)/263568+q/4 ≤ -445/131784 := by linarith

theorem angular_sharp : -4*(8459:ℝ)/263568+(1/2)/4 = -445/131784 := by norm_num

open Real

theorem threshold :
    1.030047226 < 44*log 2/(3*π^2) ∧ 44*log 2/(3*π^2) < 1.030047229 := by
  have h : 0 < 3*π^2 := by positivity
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  have lo : (3.14159265358979323846:ℝ)^2 < π^2 := by
    nlinarith only [pi_gt_d20,sq_nonneg (π-3.14159265358979323846)]
  have hi : π^2 < (3.14159265358979323847:ℝ)^2 := by
    have w := mul_pos (sub_pos.mpr pi_lt_d20) (show 0 < 3.14159265358979323847+π by positivity)
    linarith only [w]
  constructor <;> linarith only [lo,hi,log_two_gt_d9,log_two_lt_d9]

theorem side_four (f t : ℝ) (hf : f ≤ 1.940292312751)
    (ht : 0.918455236376 ≤ t) :
    f-t+0.00821 < 44*log 2/(3*π^2) := by linarith [threshold.1]

theorem side_five (f t : ℝ) (hf : 1.939436277002 ≤ f)
    (ht : t ≤ 0.906366860497) :
    44*log 2/(3*π^2)+0.00302218 < f-t := by linarith [threshold.2]

theorem side_six (f t : ℝ) (hf : 1.939442484037 ≤ f)
    (ht : t ≤ 0.903450197421) :
    44*log 2/(3*π^2)+0.00594505 < f-t := by linarith [threshold.2]

end UnifiedTheory.Audit.WilsonSym19Loop
