/-
  Algebra used in LOCAL_QUANTUM_GEOMETRY.md and WILSON_DELAY_VOLUMES.md.
  The short time expansions and reconstruction assumptions are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLocalProbeBounds

theorem edge_cost {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    a * (1 / (a / (a+y)) - 1) = y := by
  have h : 0 < a+y := by positivity
  field_simp
  ring

theorem normalize_first_order {u v : ℝ} (h : 1+v ≠ 0) :
    (1+u)/(1+v) = 1+(u-v)-v*(u-v)/(1+v) := by
  field_simp
  ring

theorem reciprocal_remainder {a y e : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (he : 1+e ≠ 0) :
    a*(1 / ((a/(a+y))*(1+e))-1) =
       y - (a+y)*e + (a+y)*e^2/(1+e) := by
  have h : 0 < a+y := by positivity
  field_simp
  ring

theorem leading_cancellation (a y b l c f : ℝ) :
    (a+y)*(c*l+b) - a*(c*l+b) - c*f/2 = y*(c*l+b) - c*f/2 := by ring

theorem three_delays (z h a b v f g j : ℝ) :
    (z-h*((a+2+z)*b+v*j/4)) - 2*(z-h*((a+1+z)*b+v*g/4))
      + (z-h*((a+z)*b+v*f/4)) = -h*v/4*(j-2*g+f) := by ring

theorem recover_coefficient {z h a b v f g j : ℝ}
    (hh : h ≠ 0) (hd : j-2*g+f ≠ 0) :
    (-4)*((z-h*((a+2+z)*b+v*j/4)) - 2*(z-h*((a+1+z)*b+v*g/4))
        + (z-h*((a+z)*b+v*f/4))) / (h*(j-2*g+f)) = v := by
  rw [three_delays]
  field_simp

theorem three_error_budget {x y z u : ℝ}
    (hx : |x| ≤ u) (hy : |y| ≤ u) (hz : |z| ≤ u) : |z-2*y+x| ≤ 4*u := by
  rw [abs_le] at *
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  rcases hz with ⟨hz, hz'⟩
  constructor <;> linarith

theorem curvature_floor {z l : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/2)
    (hl : 2*z ≤ (2+z)*l) : 1/28 ≤ 2*l-z := by
  have h₁ : 1/8 ≤ z*(2-z) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hu)]
  have h₂ : (2+z)/28 ≤ z*(2-z) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2+z by linarith)
  linarith

theorem two_delay_elimination (z b h c d : ℝ) :
    (z-h*(b+d))- (z-h*(b+c)) = h*(c-d) := by ring

theorem two_delay_recovery {z b h c : ℝ} (hh : h ≠ 0) (hz : z ≠ 0) :
    2*((z-h*(b-3*z*c/2))-(z-h*(b-z*c)))/(h*z) = c := by
  field_simp
  ring

theorem loop_error (u v d e : ℝ) (hu : |u| ≤ d) (hv : |v| ≤ e) :
    |u+v| ≤ d+e := (abs_add_le u v).trans (add_le_add hu hv)

theorem quaternion_dot (a b x y z u v w : ℝ) :
    a*b - (a*b-x*u-y*v-z*w) = x*u+y*v+z*w := by ring

theorem quaternion_volume (a b c x y z u v w p q r : ℝ) :
    (a*b-x*u-y*v-z*w)*c -
      ((a*u+b*x+y*w-z*v)*p+(a*v+b*y+z*u-x*w)*q+(a*w+b*z+x*v-y*u)*r)
    = a*b*c-c*(x*u+y*v+z*w)-a*(u*p+v*q+w*r)-b*(x*p+y*q+z*r)
        - ((y*w-z*v)*p+(z*u-x*w)*q+(x*v-y*u)*r) := by ring

theorem half_trace_product (a b x y z u v w : ℝ) :
    a*b = ((a*b-x*u-y*v-z*w)+(a*b+x*u+y*v+z*w))/2 := by ring

theorem anchored_minor {a b c : ℝ} (hac : b^2 ≤ a*c)
    (ha : a ≤ 1) (hd : 0 ≤ a-2*b+c) :
    a-2*b+c ≤ (1+a)*(1+c)-(1+b)^2 ∧
      (1+a)*(1+c)-(1+b)^2 ≤ 2*(a-2*b+c) := by
  constructor
  · linarith
  · linarith [mul_nonneg (sub_nonneg.mpr ha) hd, sq_nonneg (a-b)]

theorem vandermonde_pair (a b x y : ℝ) :
    (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 = a*b*(x-y)^2 := by ring

theorem consecutive_product (x y : ℝ) (i j : ℕ) :
    x^(i+j)*y^(i+j) = (x*y)^i*(x*y)^j := by rw [← pow_add, mul_pow]

theorem translate_band {m r k t : ℝ} (ht : 0 < t)
    (hr : 0 < r) (h : m*r*t ≤ k*r*t) : m ≤ k := by
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h ht) hr

end UnifiedTheory.Audit.WilsonLocalProbeBounds
