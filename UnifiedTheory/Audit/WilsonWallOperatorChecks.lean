/-
  Algebra for the wall reductions and the covered sweep.
  The finite probability disintegrations and Wilson hypotheses are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonWallOperatorChecks
open scoped RealInnerProductSpace

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem one_lower (x y : H) (h : ‖x‖^2 ≤ ⟪x,y⟫) :
    ⟪x,y⟫ ≤ ‖y‖^2 := by
  have he := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at he
  linarith

theorem off_wall (x y : H) (g : ℝ) (hg : g ≤ 1) (h : ‖x‖^2 ≤ ⟪x,y⟫) :
    g*⟪x,y⟫ - ‖y‖^2 ≤ 0 := by
  have hh : 0 ≤ ⟪x,y⟫ := le_trans (sq_nonneg _) h
  linarith [one_lower x y h,mul_le_mul_of_nonneg_right hg hh]

theorem remove_part (u v a b : H) (g : ℝ)
    (h : ‖v‖^2 ≤ ⟪v,b⟫) (hg : g ≤ 1)
    (ha : ⟪u,b⟫ = 0) (hb : ⟪v,a⟫ = 0) (hc : ⟪a,b⟫ = 0) :
    g*⟪u+v,a+b⟫ - ‖a+b‖^2 ≤ g*⟪u,a⟫ - ‖a‖^2 := by
  rw [inner_add_left,inner_add_right,inner_add_right,norm_add_sq_real,ha,hb,hc]
  linarith [off_wall v b g hg h]

theorem killed_sector (G P : H →ₗ[ℝ] H) (e : ∀ u, P (G u) = P u)
    (x : H) (hx : G x = 0) : x - P x = x := by
  have he := e x
  rw [hx,map_zero] at he
  rw [← he,sub_zero]

end Hilbert

theorem gap_difference (A B m d : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < m) (h : A+B ≤ 2*m)
    (hd : 0 < d) (hv : d ≤ A^2-B^2) : d/(2*m) ≤ A-B := by
  have hh : 0 ≤ A-B := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hh]

theorem cover_lower (A B x y a d e : ℝ)
    (hv : 2*d ≤ A-B) (ha : 0 ≤ a) (he : 2*e ≤ a*d)
    (hx : a*A-e ≤ x) (hy : y ≤ a*B+e) : a*d ≤ x-y := by
  linarith [mul_le_mul_of_nonneg_left hv ha]

theorem return_deficit (x y w : ℝ) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (h : w ≤ x-y) : w^2 ≤ x^2-y^2 := by
  nlinarith [mul_nonneg hy (show 0 ≤ x-y by linarith)]

theorem projection_compare (x y z e : ℝ)
    (h : x ≤ y+z) (hy : y ≤ e) (hz : z ≤ e) : x ≤ 2*e := by linarith

theorem sign_consistency (e : ℝ) (h : e < 1/4) :
    2-2*e > 5*e := by linarith

theorem lag_cutoff :
    (1:ℝ) / (1 + 3/2 + (3/2)^2/2 + (3/2)^3/6) < (49/100)^2 := by norm_num

theorem first_lag :
    2*1963*(99/100:ℝ) < 3*6^4 ∧ 3*6^4 ≤ 2*1964*(99/100:ℝ) := by norm_num

end UnifiedTheory.Audit.WilsonWallOperatorChecks
