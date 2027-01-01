/-
  Four-terminal weighted cuts, common diagonal witnesses and scalar
  consequences for the reflected moment test. See PHYSICS_CORRESPONDENCE.md
  and WILSON_SPARSE_DELAY_RIGIDITY.md for the analytic arguments.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonInformationReconstruction

-- Singleton weights a,b,c,d and split weights u = AB|CD, v = AD|BC, w = AC|BD.
theorem rectangle_family {a b c d u v w : ℝ}
    (hab : a+b+v+w = 3) (hbc : b+c+u+w = 4)
    (hcd : c+d+v+w = 3) (hda : d+a+u+w = 4)
    (hac : a+c+u+v = 5) (hbd : b+d+u+v = 5) :
    b = a ∧ c = a ∧ d = a ∧ u = 3-a ∧ v = 2-a ∧ w = 1-a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rectangle_price {a b c d u v w : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hab : a+b+v+w = 3) (hbc : b+c+u+w = 4)
    (hcd : c+d+v+w = 3) (hda : d+a+u+w = 4)
    (hac : a+c+u+v = 5) (hbd : b+d+u+v = 5) :
    6 ≤ a+b+c+d+u+v+w ∧ a+b+c+d+u+v+w ≤ 7 ∧
    a+b+c+d+u+v+w = 7-w := by
  obtain ⟨hb, hc, hd, hu, hv, hw'⟩ := rectangle_family hab hbc hcd hda hac hbd
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hw, hb, hc, hd, hu, hv, hw']

theorem triple_price (a : ℝ) :
    3*a + (3-a) + (2-a) + (1-a) = 6 := by ring

theorem every_price {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 ≤ 3-a ∧ 0 ≤ 2-a ∧ 0 ≤ 1-a ∧
    6 ≤ 4*a + (3-a) + (2-a) + (1-a) ∧
    4*a + (3-a) + (2-a) + (1-a) = 6+a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

-- At the fifth point, each alternating cut pays twice on one diagonal.
-- s counts the extra singleton cuts separating the fifth point from the triple.
theorem diagonal_witness {a b c d u v w s ao bo co do' : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hac : a+c+u+v = 5) (hbd : b+d+u+v = 5)
    (hper : 2*(a+b+c+d)+2*(u+v)+4*w = 14)
    (ho : ao+bo+co+do' = a+b+c+d+2*s+2*(u+v+w)) :
    0 ≤ 7-(a+b+c+d+u+v+w) ∧
    2*(7-(a+b+c+d+u+v+w)) ≤ ao+bo+co+do'-10 := by
  constructor <;> linarith

theorem approximate_center {price ao bo co do' e : ℝ}
    (h : 2*(7-price) ≤ ao+bo+co+do'-10)
    (ha : ao ≤ 5/2+e) (hb : bo ≤ 5/2+e)
    (hc : co ≤ 5/2+e) (hd : do' ≤ 5/2+e) :
    7-2*e ≤ price := by linarith

theorem sharp_radius (t : ℝ) :
    t+((3-t)+(2-t)+(1-t))/2 = 5/2+(1-t)/2 := by ring

theorem character_change {K : Type*} [Field K] (x : K) :
    x^3-x = x^2*(x-x⁻¹) := by
  by_cases h : x = 0
  · simp [h]
  · have hh := mul_inv_cancel₀ h
    linear_combination x * hh

theorem discriminant_change {K : Type*} [Field K] (x z : K) :
    (2*x-z)^2 - (z^2+4) = 4*(x^2-z*x-1) := by ring

theorem isogeny_equation {K : Type*} [Field K] {x y : K} (h : x ≠ 0)
    (he : y^2 = x^3-x) :
    (y*(1+1/x^2))^2 = (x-1/x)^3 + 4*(x-1/x) := by
  rw [mul_pow, he]
  field_simp
  ring

theorem one_mode_score (x q : ℝ) :
    (x-x^2)-q*(1-x) = (1-x)*(x-q) := by ring

theorem one_mode_rank (x w : ℝ) :
    w*(w*x^2)-(w*x)^2 = 0 := by ring

theorem two_mode_rank (x y a b : ℝ) :
    (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 = a*b*(x-y)^2 := by ring

theorem two_mode_positive {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hxy : x ≠ y) :
    0 < (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 := by
  rw [two_mode_rank]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))

theorem real_component_count {m n r : ℕ} (h : 2*r ≤ m+n+1) :
    r ≤ m ∨ r ≤ n := by omega

end UnifiedTheory.Audit.WilsonInformationReconstruction
