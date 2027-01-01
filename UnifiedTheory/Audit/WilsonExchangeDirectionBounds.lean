/-
  Exchange direction costs, two signs, differences, and contour constants.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonExchangeDirectionBounds
open Finset
open scoped RealInnerProductSpace


theorem polarized_link (x y : ℝ) :
    ((x+y)/2)^2+((x-y)/2)^2=(x^2+y^2)/2 := by ring

theorem axis_average (t : ℝ) :
    ((1-t)/2+(1+t)/2)/2*(1-1/3)=(1:ℝ)/3 := by ring

theorem phase_cost (a b c d : ℝ) :
    6*((a-c)/4+(b-d)/4)/3=(a+b-c-d)/2 := by ring

theorem midpoint_projection (a b x y : ℝ)
    (h : 6*b=a-(x^2+y^2)/2) : 6*b ≤ a := by
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem exchange_energy (v a d k e : ℝ)
    (hk : 0 < k) (h : v ≤ d/k+e) (hd : 6*d ≤ a) :
    v ≤ a/(6*k)+e := by
  apply h.trans
  apply add_le_add_left
  rw [div_le_div_iff₀ hk (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hd hk.le]

theorem three_copy (u v w : ℝ) : (u-v)+(v-w)+(w-u)=0 := by ring

theorem squared_residual (a b c : ℝ) :
    (a+b+c)^2=a^2+b^2+c^2+2*(a*b+b*c+c*a) := by ring

theorem sign_floor (a b c : ℝ)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    1 ≤ (a+b+c)^2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> norm_num

theorem sorted_sign (a b c : ℝ)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    -(a*b+b*c+c*a) ≤ 1 := by
  have h1 : a^2=1 := by rcases ha with rfl|rfl <;> norm_num
  have h2 : b^2=1 := by rcases hb with rfl|rfl <;> norm_num
  have h3 : c^2=1 := by rcases hc with rfl|rfl <;> norm_num
  nlinarith only [h1,h2,h3,sign_floor a b c ha hb hc]

theorem magnitude_variance (v q w : ℝ) (hv : 0 ≤ v)
    (hq : q^2 ≤ 2*v*w) (hw : 3*w ≤ 1) : v/3 ≤ v-q^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hw hv]

theorem disclosure (v w a p d e t : ℝ) (ht : 0 < t)
    (hw : v/3 ≤ w+a) (ha : a ≤ (1/3-t)*v+e)
    (hp : w ≤ t*p+d) : v ≤ p+(d+e)/t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith

theorem ordered_pair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u^2-v^2| = |u-v| *(u+v) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hu hv), mul_comm]

theorem endpoints (u v : ℝ) (h : v ≤ u) :
    (u+v+|u-v|)/2=u ∧ (u+v-|u-v|)/2=v := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  constructor <;> ring

theorem linear_diagonal (x y u v : ℝ) :
    (x+y)/2*((u-v)/2)+(x-y)/2*((u+v)/2)=(x*u-y*v)/2 := by ring

theorem common_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (e : ℝ) (he : 0 < e) (h : e ≤ ‖v‖) (hw : ‖v‖ = ‖w‖)
    (hd : ‖v-w‖ < e/4) :
    19/20*‖v‖^2 < ⟪v,w⟫ := by
  have hp : ‖v-w‖^2 < (e/4)^2 :=
    pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num)
  rw [norm_sub_sq_real, ← hw] at hp
  nlinarith [pow_le_pow_left₀ he.le h 2]

theorem overlap_sign (a b : ℝ) (h : 9/10 ≤ a)
    (hb : 19/20*a-(1-a) ≤ b) : 3/4 < b := by linarith

theorem contour_series :
    let x := (18 : ℝ)/10000
    4*x*(1+x)/(1-x)^3 < 1/100 := by norm_num

theorem rare_event (m a p : ℝ) (hm : 0 < m) (hp : m ≤ a)
    (h : a*p ≤ 1) (hq : 0 ≤ p) : p ≤ 1/m := by
  rw [le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right hp hq]

theorem spatial_spin (x : ℝ) :
    2*((1/2:ℝ)^2+3/4*x) = 1/2+3/2*x := by ring

theorem plane_variance (a b v : ℝ) (h : 0 ≤ v) :
    (a*b)^2*v/6 ≥ 0 := by positivity

end UnifiedTheory.Audit.WilsonExchangeDirectionBounds
