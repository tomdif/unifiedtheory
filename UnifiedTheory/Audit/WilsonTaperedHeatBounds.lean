/-
  Identities and order bounds in the comparison of local heat evolutions.
  The semigroup estimates, geometry and limits are in WILSON_TAPERED_HEAT.md.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonTaperedHeatBounds

theorem gradient_identity (a b x y c : ℝ) :
    -(x*y)*(a^2+b^2)*c = -2*x*y*a*b*c-x*y*(a-b)^2*c := by ring

theorem pair_budget (u v c t : ℝ) (ht : 0 ≤ t) (h : -2*c ≤ u+v) :
    -t*c ≤ t/2*(u+v) := by
  linarith [mul_le_mul_of_nonneg_left h ht]

theorem ordered_edge_budget (a b w c x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hc : -2*c ≤ x+y)
    (h₁ : a*w ≤ 1) (h₂ : b*w ≤ 1) :
    -(a*b*w)*c ≤ (a*x+b*y)/2 := by
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ a*b*w by positivity),
            mul_le_mul_of_nonneg_left h₁ (mul_nonneg hb hy),
            mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha hx)]

theorem source_integral (a b m e : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h : a+2*b ≤ 18*m*e) (he : e ≤ 8) : b ≤ 72*m := by
  linarith [mul_le_mul_of_nonneg_left he hm]

theorem row_limits : (2:ℝ)+4*(1/2)^2 = 3 ∧ 12*(1/2:ℝ)^2 = 3 := by norm_num

theorem one_way_optimum (r t z : ℝ) (ht : 0 < t) :
    -r*z+3*t*z^2/2 = -r^2/(6*t)+(3*t*z-r)^2/(6*t) := by
  field_simp
  ring

theorem two_way_optimum (r t z : ℝ) (ht : 0 < t) :
    -2*r*z+3*t*z^2/2 = -2*r^2/(3*t)+(3*t*z-2*r)^2/(6*t) := by
  field_simp
  ring

theorem interpolation_order (v u : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    v ≤ v+u*(1-v) ∧ u ≤ v+u*(1-v) ∧ v+u*(1-v) ≤ 1 := by
  constructor
  · linarith [mul_nonneg hu (sub_nonneg.mpr hv')]
  constructor
  · linarith [mul_nonneg hv (sub_nonneg.mpr hu')]
  · linarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')]

theorem relative_rate (v u : ℝ) (h : 0 < v+u*(1-v)) :
    (v+u*(1-v))*(1-u*(1-v)/(v+u*(1-v))) = v := by
  field_simp
  ring

theorem relative_difference (v w u : ℝ)
    (hv : 0 < v+u*(1-v)) (hw : 0 < w+u*(1-w)) :
    u*(1-v)/(v+u*(1-v))-u*(1-w)/(w+u*(1-w)) =
          u*(w-v)/((v+u*(1-v))*(w+u*(1-w))) := by
  field_simp
  ring

theorem quartic_slope (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    y^4-x^4 ≤ 4*y^3*(y-x) := by
  have h₁ : y^4-x^4 + (y-x)^2*(3*y^2+2*x*y+x^2) = 4*y^3*(y-x) := by ring
  have hy : 0 ≤ y := le_trans hx h
  linarith [mul_nonneg (sq_nonneg (y-x))
    (show 0 ≤ 3*y^2+2*x*y+x^2 by positivity)]

theorem endpoint_scale (s z a : ℝ) (h₁ : s^4 ≤ a) (h₂ : z^4 ≤ a) :
    (s^4*z^3)^2 ≤ s^2*a^3 := by
  have hp : s^2*z^2 ≤ a := by
    linarith [sq_nonneg (s^2-z^2)]
  have hq := pow_le_pow_left₀ (show 0 ≤ s^2*z^2 by positivity) hp 3
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg s)]

theorem split_integral (x y a : ℝ) : -a*x-a*(y-x) = -a*y := by ring

theorem wave_distances (r c : ℝ) (hc : c^2 = 2/3) :
    (r*c)^2/4 = r^2/6 ∧ (2*r*c)^2/4 = 2*r^2/3 := by
  constructor <;> linarith [congrArg (fun z : ℝ => z*r^2) hc]

theorem logarithmic_balance (c t r : ℝ) (ht : 0 < t) (h : r = c*t) :
    2*r^2/(3*t) = 2*c^2*t/3 := by
  rw [h]
  field_simp

end UnifiedTheory.Audit.WilsonTaperedHeatBounds
