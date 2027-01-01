/-
  Products of conditional projections in the Hilbert model.
  Coarea inputs and the finite number of scalar recursions are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonDecisionChecks
open scoped RealInnerProductSpace

section Projections
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem projection_origin (P : V →ₗ[ℝ] V)
    (hs : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hi : ∀ u, P (P u) = P u) (u : V) :
    ⟪u,P u⟫ = ‖P u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, hs u (P u), hi]

theorem projection_error (P : V →ₗ[ℝ] V)
    (hs : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hi : ∀ u, P (P u) = P u) (u : V) :
    ‖u-P u‖^2 = ‖u‖^2 - ‖P u‖^2 := by
  rw [norm_sub_sq_real, projection_origin P hs hi u]
  ring

theorem round_one (P Q : V →ₗ[ℝ] V)
    (ps : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (qs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (qi : ∀ u, Q (Q u) = Q u)
    (u : V) (h : P u = u) :
    ⟪u,u-P (Q u)⟫ = ‖u-Q u‖^2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← ps u (Q u),
    h, projection_origin Q qs qi u, projection_error Q qs qi u]

theorem round_two (P Q : V →ₗ[ℝ] V)
    (ps : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (pi : ∀ u, P (P u) = P u)
    (qs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (qi : ∀ u, Q (Q u) = Q u)
    (u : V) (h : P u = u) :
    ⟪u,P (Q u)-P (Q (P (Q u)))⟫ = ‖Q u-P (Q u)‖^2 := by
  rw [inner_sub_right, ← ps u (Q u), ← ps u (Q (P (Q u))), h,
    projection_origin Q qs qi u, ← qs u (P (Q u)),
    projection_origin P ps pi (Q u), projection_error P ps pi (Q u)]

theorem two_lags (P Q : V →ₗ[ℝ] V)
    (ps : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (pi : ∀ u, P (P u) = P u)
    (qs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (qi : ∀ u, Q (Q u) = Q u)
    (u : V) (h : P u = u) (d e : ℝ)
    (test : 2*⟪u,u-P (Q (P (Q u)))⟫ ≤ (1+d)*2*⟪u,u-P (Q u)⟫+2*e) :
    ‖Q u-P (Q u)‖^2 ≤ d*‖u-Q u‖^2+e := by
  rw [← round_one P Q ps qs qi u h, ← round_two P Q ps pi qs qi u h]
  simp only [inner_sub_right] at test ⊢
  linarith

end Projections

theorem interval_mean (a b : ℝ) :
    (a+b)/2-(a^2+a*b+b^2)/3 =
      (a*(1-a)+b*(1-b))/2+(a-b)^2/6 := by ring

theorem coarea_bound (x y t d : ℝ) (hy : 0 ≤ y)
    (h : y ≤ x) (hx : x ≤ d*t) (ht : 0 ≤ t) :
    y*(t+x+y/3) ≤ d*t^2*(1+4*d/3) := by
  calc
    _ ≤ d*t*(t+d*t+d*t/3) :=
      mul_le_mul (h.trans hx) (by linarith) (by linarith) (by linarith)
    _ = _ := by ring

theorem propagate_sum (m D d c a : ℝ) (hc : c < 1)
    (ha : a = 2*d/(1-c)) (h : m ≤ 2*d*D+a*c*D) : m ≤ a*D := by
  have he := (eq_div_iff (by linarith : 1-c ≠ 0)).mp ha
  linarith [congrArg (fun v : ℝ => v*D) he]

theorem absorb_bit (u D a N : ℝ) (ha : 0 ≤ a) (h : u ≤ a*D)
    (h' : u+D ≤ N) : u ≤ a/(1+a)*N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h' ha]

theorem next_bound (u N d r : ℝ) (hd : 0 < d) (hr : r < 1)
    (h : (1-r)*u ≤ d*(N-u)) : u ≤ d/(1-r+d)*N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

theorem signed_layers (x y a b : ℝ)
    (hx : x^2 ≤ a) (hy : y^2 ≤ b) : (x+y)^2 ≤ 2*(a+b) := by
  nlinarith [sq_nonneg (x-y)]

theorem last_fraction :
    (239784/1000000:ℝ) < (49/100)^2 ∧
    (239545/1000000:ℝ) < (49/100)^2 ∧ (49/100:ℝ) < 1/2 := by norm_num

theorem ratio_slope (t : ℝ) (ht : t ≠ 0) :
    t*(1+t^2)⁻¹ = 1/(1/t+t) := by
  have he : 1/t+t = (1+t^2)/t := by field_simp
  rw [he]
  field_simp

end UnifiedTheory.Audit.WilsonDecisionChecks
