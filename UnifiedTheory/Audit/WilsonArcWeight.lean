/-
Part of the WILSON_ARC_WEIGHT.md weighted inverse argument. We assume
the local four-link bounds, block decomposition and cosh series tail.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonArcWeight

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ

theorem conjugate_form (W R C : E →ₗ[ℝ] E) (x y : E) (u v : ℝ)
    (hw : ∀ a b, ip a (W b) = ip (W a) b)
    (hx : W x = u • x) (hy : R y = v • y) :
    ip x (W (C (R y))) = (u*v) * ip x (C y) := by
  rw [hw,hx,hy,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem weighted_inverse (W R A C : E →ₗ[ℝ] E)
    (hw : ∀ a, W (R a) = a) (hr : ∀ a, R (W a) = a)
    (hc : ∀ a, A (C a) = a) (hp : ∀ x, 0 ≤ ip (W (A (R x))) x)
    (y : E) : 0 ≤ ip y (W (C (R y))) := by
  have h := hp (W (C (R y)))
  rwa [hr, hc, hw] at h

theorem paired_form (B : E →ₗ[ℝ] E)
    (h : ∀ z, 0 ≤ ip z (B z))
    (x y : E) (c b t : ℝ)
    (hc : ip x (B y) + ip y (B x) = 2*c*b) :
    0 ≤ ip x (B x) - 2*t*(c*b) + t^2*ip y (B y) := by
  have u := h (x - t • y)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at u
  linarith only [u,congrArg (fun a : ℝ => t*a) hc]

theorem normalized_pair (B : E →ₗ[ℝ] E)
    (h : ∀ z, 0 ≤ ip z (B z)) (x y : E) (c b : ℝ)
    (hx : ip x (B x) = 1) (hy : ip y (B y) = 1)
    (hc : ip x (B y) + ip y (B x) = 2*c*b) :
    (c*b)^2 ≤ 1 := by
  have u := paired_form B h x y c b (c*b) hc
  rw [hx,hy] at u
  linarith only [u]

theorem determinant (B : E →ₗ[ℝ] E)
    (h : ∀ z, 0 ≤ ip z (B z)) (x y : E) (c b : ℝ)
    (hy : 0 < ip y (B y))
    (hc : ip x (B y) + ip y (B x) = 2*c*b) :
    (c*b)^2 ≤ ip x (B x) * ip y (B y) := by
  have u := paired_form B h x y c b (c*b/ip y (B y)) hc
  field_simp at u
  linarith only [u]

theorem row_cost (a b : E) (l d : ℝ) (hl : 0 ≤ l)
    (hc : ip a b ≤ d * (‖a‖ * ‖b‖)) (hd : 0 ≤ d) :
    2*l*ip a b ≤ l*d*(‖a‖^2+‖b‖^2) := by
  have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*l by positivity)
  linarith only [hu,mul_nonneg (mul_nonneg hl hd) (sq_nonneg (‖a‖-‖b‖))]

end Hilbert

theorem hyperbolic_factor (p q x : ℝ) :
    p*x + q*x = 2*((p+q)/2)*x := by ring

theorem crossing (x c : ℝ) (h : (c*x)^2 ≤ 1) (hc : 2 < c) :
    -1/2 < x ∧ x < 1/2 := by
  have u : -1 ≤ c*x ∧ c*x ≤ 1 := by constructor <;> nlinarith [sq_nonneg (c*x-1),sq_nonneg (c*x+1)]
  constructor <;> nlinarith [u.1,u.2]

theorem gamma_value :
    (6:ℝ)*0.880-5-0.684*0.391653721 = 0.012108854836 := by norm_num

def seriesBound (x : ℝ) : ℝ := x^2/2+x^4/24+x^6/720+x^8/40320+
    x^10/3628800+2*x^12/479001600

theorem half_cost :
    (0.185:ℝ)*12*seriesBound (0.2086/2) < 0.012108008 := by norm_num [seriesBound]

theorem mixed_cost :
    (0.185:ℝ)*(4*seriesBound (0.2086/2)+2*seriesBound 0.2086) < 0.012108008 := by
  norm_num [seriesBound]

theorem budget (p q : ℝ) (hp : p ≤ seriesBound (0.2086/2))
    (hq : q ≤ seriesBound 0.2086) :
    0.185 * max (12*p) (4*p+2*q) < 0.012108854836 := by
  rcases max_choice (12*p) (4*p+2*q) with h | h
  · rw [h]
    linarith only [hp,half_cost]
  · rw [h]
    linarith only [hp,hq,mixed_cost]

theorem seven :
    (2:ℝ) < 1 + (7*0.2086)^2/2 := by norm_num

end UnifiedTheory.Audit.WilsonArcWeight
