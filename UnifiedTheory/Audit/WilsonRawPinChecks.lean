/-
  Orthogonal projections, monotone collars and local heat algebra.
  The analytic and probabilistic Wilson inputs are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRawPinChecks
open scoped RealInnerProductSpace

section Projections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem nested_identity (P Q : H →ₗ[ℝ] H)
    (s : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (hq : ∀ x, Q (P x) = P x)
    (sp : ∀ x y, ⟪P x, y⟫ = ⟪x,P y⟫)
    (hp : ∀ x, P (P x) = P x) (x : H) :
    ‖Q x-P x‖^2 = ‖Q x‖^2 - ‖P x‖^2 := by
  have e : ⟪Q x, P x⟫ = ‖P x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, s, hq, sp x (P x), hp]
  rw [norm_sub_sq_real, e]
  ring

theorem nested_orthogonal (P Q R S : H →ₗ[ℝ] H) (x : H)
    (hs : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫)
    (hr : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫)
    (sp : S (P x) = P x) (sq : S (Q x) = Q x)
    (rp : R (P x) = P x) (rq : R (Q x) = Q x) :
    ⟪S x-R x, Q x-P x⟫ = 0 := by
  rw [inner_sub_left, hs, hr, map_sub, map_sub, sp, sq, rp, rq, sub_self]

theorem predictor_loss (p q v : H) (h : ⟪v-p, p-q⟫ = 0) :
    ‖p-q‖^2 = ‖v-q‖^2-‖v-p‖^2 := by
  have e : v-q = (v-p)+(p-q) := by rw [sub_add_sub_cancel]
  rw [e, norm_add_sq_real, h]
  ring

theorem poisson_tangent (u v : H) (a : ℝ) :
    2*a*⟪u,v⟫ - a^2*‖v‖^2 ≤ ‖u‖^2 := by
  have h := sq_nonneg ‖u-a • v‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

theorem augmentation (x y : H) (h : 0 ≤ ⟪x,y⟫) :
    ⟪x,x+y⟫ ≤ ‖x+y‖^2 := by
  rw [inner_add_right, norm_add_sq_real, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖y‖]

end Projections

theorem collar_charge (a b p q e : ℝ)
    (hl : b-4*e ≤ p) (hu : q ≤ a+4*e) :
    q-p ≤ (a-b)+8*e := by linarith

theorem disjoint_collars (h : ℝ) (hh : 0 ≤ h) :
    3/4 - 1/(16*(h+1)) + 2/(1000*(h+1)^2) <
      3/4 - 1/(16*(h+2)) - 2/(1000*(h+2)^2) := by
  field_simp
  nlinarith [sq_nonneg h]

theorem lower_radius (h : ℝ) (hh : 0 ≤ h) :
    2/3 < 3/4 - 1/(16*(h+1)) - 2/(1000*(h+1)^2) := by
  field_simp
  nlinarith [sq_nonneg h]

theorem upper_radius (h : ℝ) (hh : 0 ≤ h) :
    3/4 - 1/(16*(h+1)) + 2/(1000*(h+1)^2) < 3/4 := by
  field_simp
  nlinarith [sq_nonneg h]

theorem heat_norm (x : ℝ) (h : 0 ≤ x) (hh : x ≤ 1) :
    (1-x)^2 ≤ 1-x^2 := by nlinarith [mul_nonneg h (sub_nonneg.mpr hh)]

theorem correction (D x p q z u : ℝ) :
    ((D*z+q+p)^2-(D*u+q+p)^2)/2 =
    ((D*z+q+x)^2-(D*u+q+x)^2)/2 + (p-x)*D*(z-u) := by ring


end UnifiedTheory.Audit.WilsonRawPinChecks
