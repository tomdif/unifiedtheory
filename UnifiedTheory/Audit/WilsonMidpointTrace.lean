/-
  Finite steps for WILSON_MIDPOINT_TRACE.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMidpointTrace
open Real Finset


theorem half_channel {D R Z : ℝ} (h : D * R = R - Z) :
    (1 - D) * R = Z := by linarith

theorem initial_defect {a b R : ℝ} (h : a ≤ 1) (hb : b*R = R-a) :
    R-1 ≤ b*R := by linarith

theorem mass_order {R Z z : ℝ} (h : R ≤ Z) (h' : z ≤ R) :
    z-1 ≤ Z-1 := by linarith

theorem variance_gain {a b R u : ℝ}
    (h : R-1 ≤ a*R) (h' : b*R = R-(1+u)) :
    u ≤ R*(a-b) := by linarith

theorem comparison_branch {a b r R u : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : R-1 ≤ a*R)
    (h' : b*R = R-(1+u)) (hb : r*a ≤ b) :
    u ≤ (1-r)*(R-1) := by
  linarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_right hb hR]

theorem small_branch {a t r R u : ℝ}
    (h : R-1 ≤ a*R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hc : r*a ≤ t) (ht : t ≤ r) (hu : 1+u ≤ R) :
    (r-t)*u ≤ t := by
  linarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_right hc hR,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht)]

theorem thermal_step {x A B y : ℝ} (hx : 0 < x)
    (h : x ≤ y*A) (h' : A^2 ≤ B*x) : x ≤ y^2*B := by
  have h₁ : x^2 ≤ (y*A)^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h' (sq_nonneg y)
  nlinarith

theorem quantile_comparison {a c x d t : ℝ}
    (ht : 0 < t) (hd : t ≤ d) (hx : 0 ≤ x)
    (h : c ≤ a*d+x) : c*t ≤ d*(a*t+x) := by
  linarith [mul_le_mul_of_nonneg_right h ht.le, mul_le_mul_of_nonneg_right hd hx]

theorem weighted_loss {r s R a b B u : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : R-1 ≤ a*R)
    (h' : b*R = R-(1+u)) (hb : r*a ≤ b+B) (hs : s = R*B) :
    u ≤ (1-r)*(R-1)+s := by
  linarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_right hb hR]

theorem trace_tail {x y k : ℝ} (hy : 0 ≤ y)
    (h : x ≤ y*k) (hk : k ≤ 1/2) : 2*x ≤ y := by
  linarith [mul_le_mul_of_nonneg_left hk hy]

theorem unit_sum {a b c : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : 0 ≤ c) : a+b-2*c ≤ 2 := by linarith

theorem variance_width {x y m v : ℝ}
    (h : v ≤ (x-m)*(m-y)) : 4*v ≤ (x-y)^2 := by
  nlinarith [sq_nonneg (x+y-2*m)]

theorem ratio_bound {m u t r : ℝ} (ht : t < r) (hm : t ≤ (r-t)*m)
    (hu : (r-t)*u ≤ t) : u ≤ m := by
  exact le_of_mul_le_mul_left (hu.trans hm) (sub_pos.mpr ht)

theorem thresholds :
    (1-(0.68795:ℝ))^2 < 0.097382 ∧
    (0.06:ℝ) < (0.68795-0.06)*0.097382 ∧
    (1-(0.6838:ℝ))^2 < 0.10000 ∧
    (0.06:ℝ) < (0.6838-0.06)*0.10000 := by norm_num

theorem gram_hilbert_square {m m₂ j d v : ℝ}
    (hd : d = 1-m) (hv : v = j-2*m₂+m^2)
    (hh : j ≤ m) (ha : m^2 ≤ m₂) : v ≤ d*(1-d) := by
  rw [hd]
  linarith

theorem average_defect {d d₂ e : ℝ} (h : d^2 ≤ d₂)
    (he : e = d-d₂) : e ≤ d*(1-d) := by
  linarith

theorem gain_square {g v w d : ℝ} (hw : 0 ≤ w)
    (h : g^2 ≤ v*w) (hv : v ≤ d*(1-d)) :
    g^2 ≤ d*(1-d)*w := h.trans (mul_le_mul_of_nonneg_right hv hw)

theorem low_quantile {a c x d t : ℝ}
    (ha : 0 ≤ a) (hd : d ≤ t) (h : c ≤ a*d+x) : c ≤ a*t+x := by
  linarith [mul_le_mul_of_nonneg_left hd ha]

theorem nested_cost {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ z) :
    x*(1+y) ≤ x*(1+z) := by
  linarith [mul_le_mul_of_nonneg_left hy hx]

theorem lower_fraction {r : ℝ} (hl : 0.312 ≤ r) (hu : r ≤ 0.317) :
    0.163*(1+r) < r*(1-r) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem contact_weight {u r v : ℝ} (h : r ≤ 1-u)
    (hu : 1 ≤ v*u) (hv : 0 ≤ v) : v*r ≤ v-1 := by
  linarith [mul_le_mul_of_nonneg_left h hv]

theorem boundary_cancellation {y x a k : ℝ}
    (ha : a*(1+y) = y) (hk : k*(1+y) = y-x) :
    (a-k)*(1+y) = x := by linarith

end UnifiedTheory.Audit.WilsonMidpointTrace
